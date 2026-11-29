import OMAStatements.S_oeis_a297557
import Mathlib

/-!
# Proof of OEIS A297557

We prove that for all n >= 12, a(n) = a(n - 3), where a(n) is the number of maximum
independent vertex sets in the n-triangular grid graph V(n).

Proof outline:
1. Using the 3-coloring `(i + 2*j) % 3` and the 3-fold rotational automorphism
   `rot n (i, j) = (j, n - i - j)` of `V n`, we show that `alpha n >= alphaFormula n`,
   where `alphaFormula n = ((n + 1) * (n + 2) / 2 + 2) / 3`.
2. Peeling the bottom 3-row strip `j <= 2` (covered by `n` unit triangles for odd `n`,
   and by a 3-vertex path plus `n - 1` unit triangles for even `n`) yields the inductive
   bound `alpha n <= n + alpha (n - 3)` whenever `n` is odd or
   `alpha (n - 4) + 1 < alpha (n - 3)`. Moreover, for any maximum independent set `S`,
   its restrictions to the three shifted copies of `V (n - 3)` inside `V n` are all
   maximum independent sets of `V (n - 3)`.
3. A verified lockstep `BoolTrie` diagonal dynamic program establishes `alpha n` and
   all optimal solutions for `n = 6, 7, 8`, hence `alpha n = alphaFormula n` for all
   `n >= 6`.
4. Combining the three `V (n - 3)` sub-restrictions classifies all maximum independent
   sets for `n = 9, 10, 11` (counts 1, 27, 27) and inductively for all `n >= 12`
   (count 1 when `3 ∣ n`, and count 27 when `¬ 3 ∣ n`), proving `a n = a (n - 3)`.
-/

namespace OMA.A297557Proof

open OMA.S_oeis_a297557

/-! ## Section 1: Basic graph lemmas, 3-coloring, and 3-fold rotation -/

lemma mem_V {n : ℕ} {p : ℕ × ℕ} : p ∈ V n ↔ p.1 + p.2 ≤ n := by
  simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma mem_indepSets {n : ℕ} {S : Finset (ℕ × ℕ)} :
    S ∈ indepSets n ↔ S ⊆ V n ∧ ∀ p ∈ S, ∀ q ∈ S, ¬ Adj p q := by
  simp only [indepSets, Finset.mem_filter, Finset.mem_powerset]

lemma adj_symm {p q : ℕ × ℕ} : Adj p q ↔ Adj q p := by
  unfold Adj
  tauto

lemma adj_irrefl (p : ℕ × ℕ) : ¬ Adj p p := by
  unfold Adj
  omega

def color (p : ℕ × ℕ) : ℕ := (p.1 + 2 * p.2) % 3

lemma adj_color_ne {p q : ℕ × ℕ} (h : Adj p q) : color p ≠ color q := by
  unfold Adj at h
  unfold color
  omega

def colorSet (n c : ℕ) : Finset (ℕ × ℕ) :=
  (V n).filter (fun p => color p = c)

lemma mem_colorSet {n c : ℕ} {p : ℕ × ℕ} : p ∈ colorSet n c ↔ p ∈ V n ∧ color p = c :=
  Finset.mem_filter

lemma colorSet_mem_indepSets (n c : ℕ) : colorSet n c ∈ indepSets n := by
  rw [mem_indepSets]
  refine ⟨Finset.filter_subset _ _, fun p hp q hq hadj => ?_⟩
  rw [mem_colorSet] at hp hq
  exact adj_color_ne hadj (hp.2.trans hq.2.symm)

def alphaFormula (n : ℕ) : ℕ := ((n + 1) * (n + 2) / 2 + 2) / 3

lemma alphaFormula_step (n : ℕ) :
    alphaFormula (n + 1) = alphaFormula n + if (n + 1) % 3 = 1 then (n + 1) / 3 else (n + 1) / 3 + 1 := by
  unfold alphaFormula
  have hcase : (∃ k, n = 3 * k) ∨ (∃ k, n = 3 * k + 1) ∨ (∃ k, n = 3 * k + 2) := by
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h
    · exact Or.inl ⟨n / 3, by omega⟩
    · exact Or.inr (Or.inl ⟨n / 3, by omega⟩)
    · exact Or.inr (Or.inr ⟨n / 3, by omega⟩)
  rcases hcase with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : 2 ∣ k * (3 * k + 3) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (3 * (m + m) + 3), by ring⟩
      · exact ⟨(2 * m + 1) * (3 * m + 3), by ring⟩
    obtain ⟨q, hq⟩ := h2
    have ha : (3 * k + 1) * (3 * k + 2) = 2 * (3 * q + 1) := by linear_combination 3 * hq
    have hb : (3 * k + 1 + 1) * (3 * k + 1 + 2) = 2 * (3 * q + 3 * k + 3) := by linear_combination 3 * hq
    split_ifs <;> omega
  · have h2 : 2 ∣ (3 * k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(3 * m + 1) * (m + m + 1), by ring⟩
      · exact ⟨(3 * (2 * m + 1) + 2) * (m + 1), by ring⟩
    obtain ⟨q, hq⟩ := h2
    have ha : (3 * k + 1 + 1) * (3 * k + 1 + 2) = 2 * (3 * q) := by linear_combination 3 * hq
    have hb : (3 * k + 1 + 1 + 1) * (3 * k + 1 + 1 + 2) = 2 * (3 * q + 3 * k + 3) := by linear_combination 3 * hq
    split_ifs <;> omega
  · have h2 : 2 ∣ (k + 1) * (3 * k + 4) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + m + 1) * (3 * m + 2), by ring⟩
      · exact ⟨(m + 1) * (3 * (2 * m + 1) + 4), by ring⟩
    obtain ⟨q, hq⟩ := h2
    have ha : (3 * k + 2 + 1) * (3 * k + 2 + 2) = 2 * (3 * q) := by linear_combination 3 * hq
    have hb : (3 * k + 2 + 1 + 1) * (3 * k + 2 + 1 + 2) = 2 * (3 * q + 3 * k + 4) := by linear_combination 3 * hq
    split_ifs <;> omega

lemma card_diag_color0 (m : ℕ) :
    ((Finset.range (m + 1)).filter (fun i => (i + 2 * (m - i)) % 3 = 0)).card =
      if m % 3 = 1 then m / 3 else m / 3 + 1 := by
  have hbi : ((Finset.range (m + 1)).filter (fun i => (i + 2 * (m - i)) % 3 = 0)) =
      (Finset.range (if m % 3 = 1 then m / 3 else m / 3 + 1)).image
        (fun k => 3 * k + (2 * m) % 3) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro ⟨hi, hmod⟩
      refine ⟨i / 3, ?_, ?_⟩
      · split_ifs <;> omega
      · omega
    · rintro ⟨k, hk, rfl⟩
      split_ifs at hk <;> omega
  rw [hbi, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    dsimp only at hab
    omega

lemma card_colorSet_zero (n : ℕ) : (colorSet n 0).card = alphaFormula n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hsplit : colorSet (n + 1) 0 =
        colorSet n 0 ∪ ((Finset.range (n + 2)).filter (fun i => (i + 2 * (n + 1 - i)) % 3 = 0)).image
          (fun i => (i, n + 1 - i)) := by
      ext p
      simp only [mem_colorSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range, mem_V, color]
      constructor
      · intro ⟨hp, hc⟩
        by_cases hle : p.1 + p.2 ≤ n
        · exact Or.inl ⟨hle, hc⟩
        · refine Or.inr ⟨p.1, ⟨by omega, ?_⟩, ?_⟩
          · have : p.2 = n + 1 - p.1 := by omega
            rw [← this]; exact hc
          · ext <;> simp <;> omega
      · rintro (⟨hle, hc⟩ | ⟨i, ⟨hi, hc⟩, rfl⟩)
        · exact ⟨by omega, hc⟩
        · exact ⟨by omega, hc⟩
    have hdisj : Disjoint (colorSet n 0)
        (((Finset.range (n + 2)).filter (fun i => (i + 2 * (n + 1 - i)) % 3 = 0)).image
          (fun i => (i, n + 1 - i))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [colorSet, Finset.mem_filter, mem_V] at hp1
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp2
      rcases hp2 with ⟨i, ⟨hi, _⟩, rfl⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injective]
    · rw [card_diag_color0 (n + 1), alphaFormula_step n]
    · intro a b hab
      exact congrArg Prod.fst hab

def alpha (n : ℕ) : ℕ := (indepSets n).sup Finset.card

lemma card_le_alpha {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) : S.card ≤ alpha n :=
  Finset.le_sup (f := Finset.card) hS

lemma alpha_le_of_forall {n k : ℕ} (h : ∀ S ∈ indepSets n, S.card ≤ k) : alpha n ≤ k :=
  Finset.sup_le h

lemma alphaFormula_le_alpha (n : ℕ) : alphaFormula n ≤ alpha n := by
  rw [← card_colorSet_zero n]
  exact card_le_alpha (colorSet_mem_indepSets n 0)

lemma alphaFormula_sub_three {n : ℕ} (hn : 3 ≤ n) :
    alphaFormula n = n + alphaFormula (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [Nat.add_sub_cancel, alphaFormula]
  have h1 : (m + 3 + 1) * (m + 3 + 2) / 2 = (m + 1) * (m + 2) / 2 + 3 * (m + 3) := by
    have : (m + 3 + 1) * (m + 3 + 2) = (m + 1) * (m + 2) + 2 * (3 * (m + 3)) := by ring
    omega
  omega

lemma alphaFormula_strict_inc_gap {n : ℕ} (hn : 10 ≤ n) :
    alphaFormula (n - 4) + 1 < alphaFormula (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hm : 6 ≤ m := by omega
  have h1 : m + 4 - 4 = m := by omega
  have h2 : m + 4 - 3 = m + 1 := by omega
  rw [h1, h2, alphaFormula_step m]
  split_ifs <;> omega

def rot (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.2, n - p.1 - p.2)

lemma rot_mem_V {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ V n) : rot n p ∈ V n := by
  rw [mem_V] at hp ⊢
  simp only [rot]
  omega

lemma rot_iter_mem_V {n : ℕ} {p : ℕ × ℕ} (k : ℕ) (hp : p ∈ V n) : (rot n)^[k] p ∈ V n := by
  induction k with
  | zero => exact hp
  | succ k ih => rw [Function.iterate_succ_apply']; exact rot_mem_V ih

lemma rot_rot_rot {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ V n) :
    rot n (rot n (rot n p)) = p := by
  rw [mem_V] at hp
  ext <;> simp [rot] <;> omega

lemma rot_iter_three {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ V n) :
    (rot n)^[3] p = p :=
  rot_rot_rot hp

lemma rot_iter_mod3 {n : ℕ} {p : ℕ × ℕ} (k : ℕ) (hp : p ∈ V n) :
    (rot n)^[k] p = (rot n)^[k % 3] p := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 3
    · rw [Nat.mod_eq_of_lt h]
    · have hk : k = (k - 3) + 3 := by omega
      rw [hk, Function.iterate_add_apply, rot_iter_three hp, ih (k - 3) (by omega)]
      congr 1; omega

lemma rot_adj {n : ℕ} {p q : ℕ × ℕ} (hp : p ∈ V n) (hq : q ∈ V n) :
    Adj (rot n p) (rot n q) ↔ Adj p q := by
  rw [mem_V] at hp hq
  unfold Adj rot
  simp only
  omega

lemma rot_iter_adj {n : ℕ} {p q : ℕ × ℕ} (k : ℕ) (hp : p ∈ V n) (hq : q ∈ V n) :
    Adj ((rot n)^[k] p) ((rot n)^[k] q) ↔ Adj p q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      rot_adj (rot_iter_mem_V k hp) (rot_iter_mem_V k hq), ih]

lemma rot_color {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ V n) :
    color (rot n p) = (color p + 2 * n) % 3 := by
  rw [mem_V] at hp
  unfold color rot
  simp only
  omega

lemma rot_iter_color {n : ℕ} {p : ℕ × ℕ} (k : ℕ) (hp : p ∈ V n) :
    color ((rot n)^[k] p) = (color p + 2 * k * n) % 3 := by
  induction k with
  | zero =>
    simp [color]
  | succ k ih =>
    rw [Function.iterate_succ_apply', rot_color (rot_iter_mem_V k hp), ih]
    have : color p + 2 * (k + 1) * n = color p + 2 * k * n + 2 * n := by ring
    omega

lemma rot_injOn (n : ℕ) : Set.InjOn (rot n) (V n) := by
  intro p hp q hq h
  have hp' : p ∈ V n := hp
  have hq' : q ∈ V n := hq
  have := congrArg (rot n ∘ rot n) h
  simpa only [Function.comp_apply, rot_rot_rot hp', rot_rot_rot hq'] using this

lemma rot_image_indepSets {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) :
    S.image (rot n) ∈ indepSets n := by
  rw [mem_indepSets] at hS ⊢
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact rot_mem_V (hS.1 hp)
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    rw [rot_adj (hS.1 hp) (hS.1 hq)]
    exact hS.2 p hp q hq

lemma rot_iter_image_indepSets {n : ℕ} (k : ℕ) {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) :
    S.image (rot n)^[k] ∈ indepSets n := by
  induction k with
  | zero => simpa using hS
  | succ k ih =>
    have hEq : S.image (rot n)^[k + 1] = (S.image (rot n)^[k]).image (rot n) := by
      ext x
      simp only [Finset.mem_image, Function.iterate_succ_apply']
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨(rot n)^[k] p, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    rw [hEq]
    exact rot_image_indepSets ih

lemma card_rot_image {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ V n) :
    (S.image (rot n)).card = S.card :=
  Finset.card_image_of_injOn (fun _ hp _ hq h => rot_injOn n (hS hp) (hS hq) h)

lemma card_rot_iter_image {n : ℕ} (k : ℕ) {S : Finset (ℕ × ℕ)} (hS : S ⊆ V n) :
    (S.image (rot n)^[k]).card = S.card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hEq : S.image (rot n)^[k + 1] = (S.image (rot n)^[k]).image (rot n) := by
      ext x
      simp only [Finset.mem_image, Function.iterate_succ_apply']
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨(rot n)^[k] p, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    rw [hEq, card_rot_image]
    · exact ih
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact rot_iter_mem_V k (hS hp)

def subA (n : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.filter (fun p => p.1 + p.2 ≤ n - 3)

def subB (_n : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (S.filter (fun p => 3 ≤ p.1)).image (fun p => (p.1 - 3, p.2))

def subC (_n : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (S.filter (fun p => 3 ≤ p.2)).image (fun p => (p.1, p.2 - 3))

lemma subA_mem_indepSets {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) :
    subA n S ∈ indepSets (n - 3) := by
  rw [mem_indepSets] at hS ⊢
  refine ⟨fun p hp => ?_, fun p hp q hq => hS.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1⟩
  simp only [subA, Finset.mem_filter] at hp
  rw [mem_V]; exact hp.2

lemma subB_mem_indepSets {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) :
    subB n S ∈ indepSets (n - 3) := by
  rw [mem_indepSets] at hS ⊢
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [Finset.mem_filter] at hp
    have hv := mem_V.mp (hS.1 hp.1)
    rw [mem_V]; simp only; omega
  · intro x hx y hy hadj
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    simp only [Finset.mem_filter] at hp hq
    apply hS.2 p hp.1 q hq.1
    unfold Adj at hadj ⊢
    simp only at hadj
    omega

lemma subC_mem_indepSets {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) :
    subC n S ∈ indepSets (n - 3) := by
  rw [mem_indepSets] at hS ⊢
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [Finset.mem_filter] at hp
    have hv := mem_V.mp (hS.1 hp.1)
    rw [mem_V]; simp only; omega
  · intro x hx y hy hadj
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    simp only [Finset.mem_filter] at hp hq
    apply hS.2 p hp.1 q hq.1
    unfold Adj at hadj ⊢
    simp only at hadj
    omega

lemma mem_subA {n : ℕ} {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ subA n S ↔ p ∈ S ∧ p.1 + p.2 ≤ n - 3 := by
  simp [subA]

lemma mem_subB {n : ℕ} {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ subB n S ↔ (p.1 + 3, p.2) ∈ S := by
  simp only [subB, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hqS, hq3⟩, hEq⟩
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp only at h1 h2
    have : q = (p.1 + 3, p.2) := by ext <;> omega
    rw [← this]; exact hqS
  · intro h
    refine ⟨(p.1 + 3, p.2), ⟨h, by omega⟩, ?_⟩
    ext <;> simp

lemma mem_subC {n : ℕ} {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ subC n S ↔ (p.1, p.2 + 3) ∈ S := by
  simp only [subC, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hqS, hq3⟩, hEq⟩
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp only at h1 h2
    have : q = (p.1, p.2 + 3) := by ext <;> omega
    rw [← this]; exact hqS
  · intro h
    refine ⟨(p.1, p.2 + 3), ⟨h, by omega⟩, ?_⟩
    ext <;> simp

lemma card_subB {n : ℕ} {S : Finset (ℕ × ℕ)} :
    (subB n S).card = (S.filter (fun p => 3 ≤ p.1)).card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq h
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  ext <;> omega

lemma card_subC {n : ℕ} {S : Finset (ℕ × ℕ)} :
    (subC n S).card = (S.filter (fun p => 3 ≤ p.2)).card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq h
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  ext <;> omega

lemma card_subB_eq_card_subC_rot {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ V n) :
    (subB n S).card = (subC n (S.image (rot n) |>.image (rot n))).card := by
  rw [card_subB, card_subC]
  have hEq : ((S.image (rot n)).image (rot n)).filter (fun p => 3 ≤ p.2) =
      (S.filter (fun p => 3 ≤ p.1)).image (rot n ∘ rot n) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨⟨r, ⟨p, hp, rfl⟩, rfl⟩, hq⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      have hv := mem_V.mp (hS hp)
      simp only [rot] at hq
      omega
    · rintro ⟨p, ⟨hp, h3⟩, rfl⟩
      refine ⟨⟨rot n p, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
      have hv := mem_V.mp (hS hp)
      simp only [rot]
      omega
  rw [hEq, Finset.card_image_of_injOn]
  intro p hp q hq h
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  have hpV := hS hp.1
  have hqV := hS hq.1
  have := congrArg (rot n) h
  simpa only [Function.comp_apply, rot_rot_rot hpV, rot_rot_rot hqV] using this

lemma card_subA_eq_card_subC_rot {n : ℕ} {S : Finset (ℕ × ℕ)} (hn : 3 ≤ n) (hS : S ⊆ V n) :
    (subA n S).card = (subC n (S.image (rot n))).card := by
  rw [card_subC]
  have hEq : (S.image (rot n)).filter (fun p => 3 ≤ p.2) =
      (subA n S).image (rot n) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, subA]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      have hv := mem_V.mp (hS hp)
      simp only [rot] at hq
      omega
    · rintro ⟨p, ⟨hp, hle⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      have hv := mem_V.mp (hS hp)
      simp only [rot]
      omega
  rw [hEq, Finset.card_image_of_injOn]
  intro p hp q hq h
  simp only [Finset.mem_coe, subA, Finset.mem_filter] at hp hq
  exact rot_injOn n (hS hp.1) (hS hq.1) h

/-! ## Section 2: The strip_3 peeling lemmas (odd and even n) -/

def strip3 (n : ℕ) : Finset (ℕ × ℕ) :=
  (V n).filter (fun p => p.2 ≤ 2)

lemma card_inter_tri_le_one {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n)
    {p1 p2 p3 : ℕ × ℕ} (h12 : Adj p1 p2) (h13 : Adj p1 p3) (h23 : Adj p2 p3) :
    (S ∩ {p1, p2, p3}).card ≤ 1 := by
  rw [mem_indepSets] at hS
  by_contra h
  have hlt : 1 < (S ∩ {p1, p2, p3}).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl
  · exact hxy rfl
  · exact hS.2 _ hx.1 _ hy.1 h12
  · exact hS.2 _ hx.1 _ hy.1 h13
  · exact hS.2 _ hx.1 _ hy.1 (adj_symm.mpr h12)
  · exact hxy rfl
  · exact hS.2 _ hx.1 _ hy.1 h23
  · exact hS.2 _ hx.1 _ hy.1 (adj_symm.mpr h13)
  · exact hS.2 _ hx.1 _ hy.1 (adj_symm.mpr h23)
  · exact hxy rfl

lemma card_inter_upTri_le_one {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) (i j : ℕ) :
    (S ∩ {(i, j), (i + 1, j), (i, j + 1)}).card ≤ 1 :=
  card_inter_tri_le_one hS
    (by unfold Adj; omega) (by unfold Adj; omega) (by unfold Adj; omega)

lemma card_inter_dnTri_le_one {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) (i j : ℕ) :
    (S ∩ {(i + 1, j), (i, j + 1), (i + 1, j + 1)}).card ≤ 1 :=
  card_inter_tri_le_one hS
    (by unfold Adj; omega) (by unfold Adj; omega) (by unfold Adj; omega)

lemma card_inter_leftPath_le_two {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) :
    (S ∩ {(0, 0), (0, 1), (0, 2)}).card ≤ 2 := by
  rw [mem_indepSets] at hS
  have hsub : S ∩ {(0, 0), (0, 1), (0, 2)} ⊆
      (S ∩ {(0, 0), (0, 1)}) ∪ (S ∩ {(0, 2)}) := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx.2 with rfl | rfl | rfl
    · exact Or.inl ⟨hx.1, Or.inl rfl⟩
    · exact Or.inl ⟨hx.1, Or.inr rfl⟩
    · exact Or.inr ⟨hx.1, rfl⟩
  have h1 : (S ∩ {(0, 0), (0, 1)}).card ≤ 1 := by
    by_contra h
    have hlt : 1 < (S ∩ {(0, 0), (0, 1)}).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
    · exact hxy rfl
    · exact hS.2 _ hx.1 _ hy.1 (by unfold Adj; omega)
    · exact hS.2 _ hx.1 _ hy.1 (by unfold Adj; omega)
    · exact hxy rfl
  have h2 : (S ∩ {(0, 2)}).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  calc (S ∩ {(0, 0), (0, 1), (0, 2)}).card
      ≤ ((S ∩ {(0, 0), (0, 1)}) ∪ (S ∩ {(0, 2)})).card := Finset.card_le_card hsub
    _ ≤ (S ∩ {(0, 0), (0, 1)}).card + (S ∩ {(0, 2)}).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add h1 h2

lemma card_inter_leftPath_eq_two {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n)
    (hcard : (S ∩ {(0, 0), (0, 1), (0, 2)}).card = 2) :
    (0, 0) ∈ S ∧ (0, 2) ∈ S := by
  rw [mem_indepSets] at hS
  have h01 : (0, 1) ∉ S := by
    intro h01
    have h00 : (0, 0) ∉ S := fun h => hS.2 _ h _ h01 (by unfold Adj; omega)
    have h02 : (0, 2) ∉ S := fun h => hS.2 _ h _ h01 (by unfold Adj; omega)
    have hsub : S ∩ {(0, 0), (0, 1), (0, 2)} ⊆ {(0, 1)} := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl
      · exact absurd hx.1 h00
      · rfl
      · exact absurd hx.1 h02
    have := (Finset.card_le_card hsub).trans (by simp : ({(0, 1)} : Finset (ℕ × ℕ)).card ≤ 1)
    omega
  have hsub : S ∩ {(0, 0), (0, 1), (0, 2)} ⊆ {(0, 0), (0, 2)} := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx.2 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx.1 h01
    · exact Or.inr rfl
  have hEq : S ∩ {(0, 0), (0, 1), (0, 2)} = {(0, 0), (0, 2)} := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard]; decide
  have h1 : (0, 0) ∈ S ∩ {(0, 0), (0, 1), (0, 2)} := by rw [hEq]; simp
  have h2 : (0, 2) ∈ S ∩ {(0, 0), (0, 1), (0, 2)} := by rw [hEq]; simp
  exact ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩

lemma card_strip3_odd {m : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets (2 * m + 1)) :
    (S ∩ strip3 (2 * m + 1)).card ≤ 2 * m + 1 := by
  let T1 : ℕ → Finset (ℕ × ℕ) := fun t => {(2 * t, 0), (2 * t + 1, 0), (2 * t, 1)}
  let T2 : ℕ → Finset (ℕ × ℕ) := fun t => {(2 * t + 1, 1), (2 * t, 2), (2 * t + 1, 2)}
  let Tend : Finset (ℕ × ℕ) := {(2 * m, 0), (2 * m + 1, 0), (2 * m, 1)}
  have hcov : S ∩ strip3 (2 * m + 1) ⊆
      ((Finset.range m).biUnion (fun t => S ∩ T1 t)) ∪
      ((Finset.range m).biUnion (fun t => S ∩ T2 t)) ∪
      (S ∩ Tend) := by
    intro p hp
    simp only [Finset.mem_inter, strip3, Finset.mem_filter, mem_V] at hp
    rcases hp with ⟨hpS, hsum, hj⟩
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter]
    by_cases hjm : p.1 < 2 * m
    · have ht : p.1 / 2 < m := by omega
      have hpar : p.1 = 2 * (p.1 / 2) ∨ p.1 = 2 * (p.1 / 2) + 1 := by omega
      have hjv : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
      rcases hpar with hx | hx <;> rcases hjv with hy | hy | hy
      · exact Or.inl (Or.inl ⟨p.1 / 2, ht, hpS, by simp only [T1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩)
      · exact Or.inl (Or.inl ⟨p.1 / 2, ht, hpS, by simp only [T1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩)
      · exact Or.inl (Or.inr ⟨p.1 / 2, ht, hpS, by simp only [T2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩)
      · exact Or.inl (Or.inl ⟨p.1 / 2, ht, hpS, by simp only [T1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩)
      · exact Or.inl (Or.inr ⟨p.1 / 2, ht, hpS, by simp only [T2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩)
      · exact Or.inl (Or.inr ⟨p.1 / 2, ht, hpS, by simp only [T2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩)
    · refine Or.inr ⟨hpS, ?_⟩
      simp only [Tend, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      omega
  calc (S ∩ strip3 (2 * m + 1)).card
      ≤ (((Finset.range m).biUnion (fun t => S ∩ T1 t)) ∪
          ((Finset.range m).biUnion (fun t => S ∩ T2 t)) ∪ (S ∩ Tend)).card :=
        Finset.card_le_card hcov
    _ ≤ ((Finset.range m).biUnion (fun t => S ∩ T1 t)).card +
        ((Finset.range m).biUnion (fun t => S ∩ T2 t)).card + (S ∩ Tend).card := by
        have h1 := Finset.card_union_le
          (((Finset.range m).biUnion (fun t => S ∩ T1 t)) ∪
            ((Finset.range m).biUnion (fun t => S ∩ T2 t))) (S ∩ Tend)
        have h2 := Finset.card_union_le
          ((Finset.range m).biUnion (fun t => S ∩ T1 t))
          ((Finset.range m).biUnion (fun t => S ∩ T2 t))
        omega
    _ ≤ (∑ t ∈ Finset.range m, (S ∩ T1 t).card) +
        (∑ t ∈ Finset.range m, (S ∩ T2 t).card) + (S ∩ Tend).card := by
        have h1 := Finset.card_biUnion_le (s := Finset.range m) (t := fun t => S ∩ T1 t)
        have h2 := Finset.card_biUnion_le (s := Finset.range m) (t := fun t => S ∩ T2 t)
        omega
    _ ≤ (∑ _t ∈ Finset.range m, 1) + (∑ _t ∈ Finset.range m, 1) + 1 := by
        have h1 : ∑ t ∈ Finset.range m, (S ∩ T1 t).card ≤ ∑ _t ∈ Finset.range m, 1 :=
          Finset.sum_le_sum (fun t _ => card_inter_upTri_le_one hS (2 * t) 0)
        have h2 : ∑ t ∈ Finset.range m, (S ∩ T2 t).card ≤ ∑ _t ∈ Finset.range m, 1 :=
          Finset.sum_le_sum (fun t _ => card_inter_dnTri_le_one hS (2 * t) 1)
        have h3 : (S ∩ Tend).card ≤ 1 := card_inter_upTri_le_one hS (2 * m) 0
        omega
    _ = 2 * m + 1 := by simp; omega

lemma card_strip3_even {m : ℕ} (hm : 2 ≤ m) {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets (2 * m)) :
    (S ∩ strip3 (2 * m)).card ≤ 2 * m + 1 ∧
    ((S ∩ strip3 (2 * m)).card = 2 * m + 1 → ∀ t ≤ m - 1, (2 * t, 0) ∈ S ∧ (2 * t, 2) ∈ S) := by
  let L : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2)}
  let T1 : ℕ → Finset (ℕ × ℕ) := fun t => {(2 * t + 1, 0), (2 * t + 2, 0), (2 * t + 1, 1)}
  let T2 : ℕ → Finset (ℕ × ℕ) := fun t => {(2 * t + 2, 1), (2 * t + 1, 2), (2 * t + 2, 2)}
  let Tend : Finset (ℕ × ℕ) := {(2 * m - 1, 0), (2 * m, 0), (2 * m - 1, 1)}
  have hcov : S ∩ strip3 (2 * m) ⊆
      (S ∩ L) ∪
      ((Finset.range (m - 1)).biUnion (fun t => S ∩ T1 t)) ∪
      ((Finset.range (m - 1)).biUnion (fun t => S ∩ T2 t)) ∪
      (S ∩ Tend) := by
    intro p hp
    simp only [Finset.mem_inter, strip3, Finset.mem_filter, mem_V] at hp
    rcases hp with ⟨hpS, hsum, hj⟩
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter]
    by_cases hx0 : p.1 = 0
    · refine Or.inl (Or.inl (Or.inl ⟨hpS, ?_⟩))
      simp only [L, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      omega
    · by_cases hxm : p.1 < 2 * m - 1
      · let t := (p.1 - 1) / 2
        have ht : t < m - 1 := by omega
        have hpar : p.1 = 2 * t + 1 ∨ p.1 = 2 * t + 2 := by omega
        have hjv : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
        rcases hpar with hx | hx <;> rcases hjv with hy | hy | hy
        · exact Or.inl (Or.inl (Or.inr ⟨t, ht, hpS, by simp only [T1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨t, ht, hpS, by simp only [T1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩))
        · exact Or.inl (Or.inr ⟨t, ht, hpS, by simp only [T2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨t, ht, hpS, by simp only [T1, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩))
        · exact Or.inl (Or.inr ⟨t, ht, hpS, by simp only [T2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩)
        · exact Or.inl (Or.inr ⟨t, ht, hpS, by simp only [T2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega⟩)
      · refine Or.inr ⟨hpS, ?_⟩
        simp only [Tend, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        omega
  have hL : (S ∩ L).card ≤ 2 := card_inter_leftPath_le_two hS
  have hT1 : ∀ t ∈ Finset.range (m - 1), (S ∩ T1 t).card ≤ 1 := fun t _ =>
    card_inter_upTri_le_one hS (2 * t + 1) 0
  have hT2 : ∀ t ∈ Finset.range (m - 1), (S ∩ T2 t).card ≤ 1 := fun t _ =>
    card_inter_dnTri_le_one hS (2 * t + 1) 1
  have hTend : (S ∩ Tend).card ≤ 1 := by
    have : Tend = {(2 * m - 1, 0), (2 * m - 1 + 1, 0), (2 * m - 1, 1)} := by
      have : 2 * m - 1 + 1 = 2 * m := by omega
      simp [Tend, this]
    rw [this]
    exact card_inter_upTri_le_one hS (2 * m - 1) 0
  have hsum_le : (S ∩ strip3 (2 * m)).card ≤
      (S ∩ L).card +
      (∑ t ∈ Finset.range (m - 1), (S ∩ T1 t).card) +
      (∑ t ∈ Finset.range (m - 1), (S ∩ T2 t).card) +
      (S ∩ Tend).card := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le
      ((S ∩ L) ∪ ((Finset.range (m - 1)).biUnion (fun t => S ∩ T1 t)) ∪
        ((Finset.range (m - 1)).biUnion (fun t => S ∩ T2 t))) (S ∩ Tend)
    have h3 := Finset.card_union_le
      ((S ∩ L) ∪ ((Finset.range (m - 1)).biUnion (fun t => S ∩ T1 t)))
      ((Finset.range (m - 1)).biUnion (fun t => S ∩ T2 t))
    have h4 := Finset.card_union_le (S ∩ L)
      ((Finset.range (m - 1)).biUnion (fun t => S ∩ T1 t))
    have h5 := Finset.card_biUnion_le (s := Finset.range (m - 1)) (t := fun t => S ∩ T1 t)
    have h6 := Finset.card_biUnion_le (s := Finset.range (m - 1)) (t := fun t => S ∩ T2 t)
    omega
  have hS1 : ∑ t ∈ Finset.range (m - 1), (S ∩ T1 t).card ≤ m - 1 := by
    calc ∑ t ∈ Finset.range (m - 1), (S ∩ T1 t).card
        ≤ ∑ _t ∈ Finset.range (m - 1), 1 := Finset.sum_le_sum hT1
      _ = m - 1 := by simp
  have hS2 : ∑ t ∈ Finset.range (m - 1), (S ∩ T2 t).card ≤ m - 1 := by
    calc ∑ t ∈ Finset.range (m - 1), (S ∩ T2 t).card
        ≤ ∑ _t ∈ Finset.range (m - 1), 1 := Finset.sum_le_sum hT2
      _ = m - 1 := by simp
  refine ⟨by omega, fun heq => ?_⟩
  have hLeq : (S ∩ L).card = 2 := by omega
  have hS1eq : ∑ t ∈ Finset.range (m - 1), (S ∩ T1 t).card = m - 1 := by omega
  have hS2eq : ∑ t ∈ Finset.range (m - 1), (S ∩ T2 t).card = m - 1 := by omega
  have hT1eq : ∀ t < m - 1, (S ∩ T1 t).card = 1 := by
    intro t ht
    by_contra hne
    have hlt : (S ∩ T1 t).card < 1 := Nat.lt_of_le_of_ne (hT1 t (Finset.mem_range.mpr ht)) hne
    have : ∑ u ∈ Finset.range (m - 1), (S ∩ T1 u).card < ∑ _u ∈ Finset.range (m - 1), 1 :=
      Finset.sum_lt_sum hT1 ⟨t, Finset.mem_range.mpr ht, hlt⟩
    simp at this
    omega
  have hT2eq : ∀ t < m - 1, (S ∩ T2 t).card = 1 := by
    intro t ht
    by_contra hne
    have hlt : (S ∩ T2 t).card < 1 := Nat.lt_of_le_of_ne (hT2 t (Finset.mem_range.mpr ht)) hne
    have : ∑ u ∈ Finset.range (m - 1), (S ∩ T2 u).card < ∑ _u ∈ Finset.range (m - 1), 1 :=
      Finset.sum_lt_sum hT2 ⟨t, Finset.mem_range.mpr ht, hlt⟩
    simp at this
    omega
  have hS_indep := (mem_indepSets.mp hS).2
  intro t
  induction t with
  | zero =>
    intro _
    exact card_inter_leftPath_eq_two hS hLeq
  | succ t ih =>
    intro htm
    have ⟨h0, h2⟩ := ih (by omega)
    have ht' : t < m - 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hT1eq t ht']; omega)
    simp only [Finset.mem_inter, T1, Finset.mem_insert, Finset.mem_singleton] at hx
    have hnext0 : (2 * (t + 1), 0) ∈ S := by
      rcases hx.2 with rfl | rfl | rfl
      · exact absurd (by unfold Adj; omega) (hS_indep _ h0 _ hx.1)
      · simpa [show 2 * (t + 1) = 2 * t + 2 by ring] using hx.1
      · exact absurd (by unfold Adj; omega) (hS_indep _ h2 _ hx.1)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hT2eq t ht']; omega)
    simp only [Finset.mem_inter, T2, Finset.mem_insert, Finset.mem_singleton] at hy
    have hnext2 : (2 * (t + 1), 2) ∈ S := by
      rcases hy.2 with rfl | rfl | rfl
      · exact absurd (by unfold Adj; omega) (hS_indep _ hnext0 _ hy.1)
      · exact absurd (by unfold Adj; omega) (hS_indep _ h2 _ hy.1)
      · simpa [show 2 * (t + 1) = 2 * t + 2 by ring] using hy.1
    exact ⟨hnext0, hnext2⟩

lemma card_split_strip3 {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ V n) :
    S.card = (S ∩ strip3 n).card + (subC n S).card := by
  rw [card_subC]
  have hEq : S ∩ strip3 n = S.filter (fun p => p.2 ≤ 2) := by
    ext p
    simp only [Finset.mem_inter, strip3, Finset.mem_filter]
    constructor
    · intro ⟨hp, _, h2⟩; exact ⟨hp, h2⟩
    · intro ⟨hp, h2⟩; exact ⟨hp, hS hp, h2⟩
  rw [hEq]
  have hnot : S.filter (fun p => 3 ≤ p.2) = S.filter (fun p => ¬ p.2 ≤ 2) := by
    ext p
    simp only [Finset.mem_filter]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [hnot, Finset.card_filter_add_card_filter_not]

lemma peeling_subC {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n → alpha (n - 4) + 1 < alpha (n - 3))
    {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) :
    S.card ≤ n + alpha (n - 3) ∧
    (S.card = n + alpha (n - 3) → (subC n S).card = alpha (n - 3)) := by
  have hSsub := (mem_indepSets.mp hS).1
  have hsplit := card_split_strip3 hSsub
  have hC : (subC n S).card ≤ alpha (n - 3) := card_le_alpha (subC_mem_indepSets hS)
  rcases Nat.even_or_odd n with ⟨m, hm_eq⟩ | ⟨m, rfl⟩
  · have hm2 : 2 ≤ m := by omega
    have h2m : n = 2 * m := by omega
    subst h2m
    have ⟨hle, hchar⟩ := card_strip3_even hm2 hS
    by_cases hfull : (S ∩ strip3 (2 * m)).card = 2 * m + 1
    · have hrow2 := hchar hfull
      have hno3 : ∀ p ∈ S, p.2 ≠ 3 := by
        intro p hp h3
        have hpV := mem_V.mp (hSsub hp)
        have hS_indep := (mem_indepSets.mp hS).2
        by_cases hpar : p.1 % 2 = 0
        · have ht : p.1 / 2 ≤ m - 1 := by omega
          have hmem := (hrow2 (p.1 / 2) ht).2
          exact hS_indep _ hmem _ hp (by unfold Adj; omega)
        · have ht : p.1 / 2 + 1 ≤ m - 1 := by omega
          have hmem := (hrow2 (p.1 / 2 + 1) ht).2
          exact hS_indep _ hmem _ hp (by unfold Adj; omega)
      let S4 := (S.filter (fun p => 3 ≤ p.2)).image (fun p => (p.1, p.2 - 4))
      have hS4_mem : S4 ∈ indepSets (2 * m - 4) := by
        rw [mem_indepSets]
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          simp only [Finset.mem_filter] at hp
          have hv := mem_V.mp (hSsub hp.1)
          have hne := hno3 p hp.1
          rw [mem_V]; simp only; omega
        · intro x hx y hy hadj
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
          simp only [Finset.mem_filter] at hp hq
          have hp4 := hno3 p hp.1
          have hq4 := hno3 q hq.1
          apply (mem_indepSets.mp hS).2 p hp.1 q hq.1
          unfold Adj at hadj ⊢
          simp only at hadj
          omega
      have hS4_card : S4.card = (subC (2 * m) S).card := by
        rw [card_subC]
        apply Finset.card_image_of_injOn
        intro p hp q hq h
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        dsimp only at h
        have hp4 := hno3 p hp.1
        have hq4 := hno3 q hq.1
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        ext <;> omega
      have hC4 : (subC (2 * m) S).card ≤ alpha (2 * m - 4) := by
        rw [← hS4_card]; exact card_le_alpha hS4_mem
      have hgap := heven ⟨m, by omega⟩
      refine ⟨by omega, fun heq => by omega⟩
    · refine ⟨by omega, fun heq => by omega⟩
  · have hle := card_strip3_odd hS
    refine ⟨by omega, fun heq => by omega⟩

lemma peeling_all {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n → alpha (n - 4) + 1 < alpha (n - 3))
    (hlower : n + alpha (n - 3) ≤ alpha n) :
    alpha n = n + alpha (n - 3) ∧
    ∀ S ∈ indepSets n, S.card = alpha n →
      (subA n S).card = alpha (n - 3) ∧
      (subB n S).card = alpha (n - 3) ∧
      (subC n S).card = alpha (n - 3) := by
  have hupper : alpha n ≤ n + alpha (n - 3) :=
    alpha_le_of_forall (fun S hS => (peeling_subC hn heven hS).1)
  have hα : alpha n = n + alpha (n - 3) := le_antisymm hupper hlower
  refine ⟨hα, fun S hS hcard => ?_⟩
  rw [hα] at hcard
  have hSsub := (mem_indepSets.mp hS).1
  have hC := (peeling_subC hn heven hS).2 hcard
  have hS1 := rot_image_indepSets hS
  have hS1_card : (S.image (rot n)).card = n + alpha (n - 3) := by
    rw [card_rot_image hSsub, hcard]
  have hA : (subA n S).card = alpha (n - 3) := by
    rw [card_subA_eq_card_subC_rot (by omega) hSsub]
    exact (peeling_subC hn heven hS1).2 hS1_card
  have hS2 := rot_image_indepSets hS1
  have hS2_card : ((S.image (rot n)).image (rot n)).card = n + alpha (n - 3) := by
    rw [card_rot_image (mem_indepSets.mp hS1).1, hS1_card]
  have hB : (subB n S).card = alpha (n - 3) := by
    rw [card_subB_eq_card_subC_rot hSsub]
    exact (peeling_subC hn heven hS2).2 hS2_card
  exact ⟨hA, hB, hC⟩

/-! ## Section 3: Verified lockstep BoolTrie diagonal DP for n = 6, 7, 8 -/

inductive BoolTrie where
  | E : BoolTrie
  | L : ℕ → BoolTrie
  | N : BoolTrie → BoolTrie → BoolTrie
  deriving DecidableEq

open BoolTrie

def trieGet : BoolTrie → List Bool → ℕ
  | L v, [] => v
  | N l _, false :: t => trieGet l t
  | N _ r, true :: t => trieGet r t
  | _, _ => 0

def trieHas : BoolTrie → List Bool → Bool
  | L _, [] => true
  | N l _, false :: t => trieHas l t
  | N _ r, true :: t => trieHas r t
  | _, _ => false

def trieMax : BoolTrie → ℕ
  | E => 0
  | L v => v
  | N l r => max (trieMax l) (trieMax r)

lemma trieGet_le_trieMax (t : BoolTrie) (r : List Bool) : trieGet t r ≤ trieMax t := by
  induction t generalizing r with
  | E => simp [trieGet, trieMax]
  | L v => cases r <;> simp [trieGet, trieMax]
  | N l r' ihl ihr =>
    cases r with
    | nil => simp [trieGet]
    | cons b t =>
      cases b
      · exact (ihl t).trans (le_max_left _ _)
      · exact (ihr t).trans (le_max_right _ _)

def popcount : List Bool → ℕ
  | [] => 0
  | false :: t => popcount t
  | true :: t => popcount t + 1

def rowValidAux (prev : Bool) : List Bool → Bool
  | [] => true
  | b :: t => !(prev && b) && rowValidAux b t

def rowCompatAux : Bool → List Bool → List Bool → Bool
  | prevBit, [], [c] => !(prevBit && c)
  | prevBit, p :: ps, c :: cs => !(prevBit && c) && !(p && c) && rowCompatAux p ps cs
  | _, _, _ => false

def checkNextAux (tCur : BoolTrie) (v : ℕ) (prevBit curPrev : Bool) : List Bool → Bool
  | [] =>
      let ok0 := match tCur with
        | N l _ => trieHas l [] && decide (v ≤ trieGet l [])
        | _ => false
      let ok1 := if !prevBit && !curPrev then
        match tCur with
        | N _ r => trieHas r [] && decide (v + 1 ≤ trieGet r [])
        | _ => false
      else true
      ok0 && ok1
  | p :: ps =>
      let ok0 := match tCur with
        | N l _ => checkNextAux l v p false ps
        | _ => false
      let ok1 := if !prevBit && !curPrev && !p then
        match tCur with
        | N _ r => checkNextAux r (v + 1) p true ps
        | _ => false
      else true
      ok0 && ok1

lemma checkNextAux_sound :
    ∀ (prev cur : List Bool) (tCur : BoolTrie) (v : ℕ) (prevBit curPrev : Bool),
      checkNextAux tCur v prevBit curPrev prev = true →
      rowValidAux curPrev cur = true →
      rowCompatAux prevBit prev cur = true →
      trieHas tCur cur = true ∧ v + popcount cur ≤ trieGet tCur cur
  | [], [c], tCur, v, prevBit, curPrev, hchk, hval, hcomp => by
    unfold checkNextAux at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    simp only [rowValidAux, Bool.and_true] at hval
    simp only [rowCompatAux] at hcomp
    cases c
    · cases tCur with
      | E => simp at hchk
      | L _ => simp at hchk
      | N l r =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        exact ⟨hchk.1.1, by simpa [trieGet, popcount] using hchk.1.2⟩
    · have hpb : prevBit = false := by cases prevBit <;> simp_all
      have hcp : curPrev = false := by cases curPrev <;> simp_all
      subst hpb; subst hcp
      cases tCur with
      | E => simp at hchk
      | L _ => simp at hchk
      | N l r =>
        have hr := hchk.2
        simp only [Bool.not_false, true_and, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hr
        exact ⟨hr.1, by simpa [trieGet, popcount] using hr.2⟩
  | [], [], _, _, _, _, _, _, hcomp => by simp [rowCompatAux] at hcomp
  | [], _ :: _ :: _, _, _, _, _, _, _, hcomp => by simp [rowCompatAux] at hcomp
  | _ :: _, [], _, _, _, _, _, _, hcomp => by simp [rowCompatAux] at hcomp
  | p :: ps, c :: cs, tCur, v, prevBit, curPrev, hchk, hval, hcomp => by
    unfold checkNextAux at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    simp only [rowValidAux, Bool.and_eq_true] at hval
    simp only [rowCompatAux, Bool.and_eq_true] at hcomp
    cases c
    · cases tCur with
      | E => simp at hchk
      | L _ => simp at hchk
      | N l r =>
        have ih := checkNextAux_sound ps cs l v p false hchk.1 hval.2 hcomp.2
        simpa [trieHas, trieGet, popcount] using ih
    · have hpb : prevBit = false := by cases prevBit <;> simp_all
      have hcp : curPrev = false := by cases curPrev <;> simp_all
      have hp : p = false := by cases p <;> simp_all
      subst hpb; subst hcp; subst hp
      cases tCur with
      | E => simp at hchk
      | L _ => simp at hchk
      | N l r =>
        have hr := hchk.2
        simp only [Bool.not_false, true_and, ↓reduceIte] at hr
        have ih := checkNextAux_sound ps cs r (v + 1) false true hr hval.2 hcomp.2
        refine ⟨ih.1, ?_⟩
        simp only [trieGet, popcount]
        omega

def stepValidAux (tCur : BoolTrie) : List Bool → BoolTrie → Bool
  | _, E => true
  | pfxRev, L v => checkNextAux tCur v false false pfxRev.reverse
  | pfxRev, N l r =>
      stepValidAux tCur (false :: pfxRev) l && stepValidAux tCur (true :: pfxRev) r

def stepValid (tPrev tCur : BoolTrie) : Bool :=
  stepValidAux tCur [] tPrev

lemma stepValidAux_sound (tCur : BoolTrie) :
    ∀ (tPrev : BoolTrie) (pfxRev rest : List Bool),
      stepValidAux tCur pfxRev tPrev = true →
      trieHas tPrev rest = true →
      checkNextAux tCur (trieGet tPrev rest) false false (pfxRev.reverse ++ rest) = true
  | E, _, _, _, hhas => by simp [trieHas] at hhas
  | L v, pfxRev, [], hstep, _ => by
    simpa [stepValidAux, trieGet] using hstep
  | L _, _, _ :: _, _, hhas => by simp [trieHas] at hhas
  | N _ _, _, [], _, hhas => by simp [trieHas] at hhas
  | N l r, pfxRev, false :: rest, hstep, hhas => by
    simp only [stepValidAux, Bool.and_eq_true] at hstep
    have ih := stepValidAux_sound tCur l (false :: pfxRev) rest hstep.1 hhas
    simpa [List.reverse_cons, List.append_assoc, trieGet] using ih
  | N l r, pfxRev, true :: rest, hstep, hhas => by
    simp only [stepValidAux, Bool.and_eq_true] at hstep
    have ih := stepValidAux_sound tCur r (true :: pfxRev) rest hstep.2 hhas
    simpa [List.reverse_cons, List.append_assoc, trieGet] using ih

lemma stepValid_sound {tPrev tCur : BoolTrie} (hstep : stepValid tPrev tCur = true)
    {prev cur : List Bool} (hhas : trieHas tPrev prev = true)
    (hval : rowValidAux false cur = true) (hcomp : rowCompatAux false prev cur = true) :
    trieHas tCur cur = true ∧ trieGet tPrev prev + popcount cur ≤ trieGet tCur cur := by
  have hchk := stepValidAux_sound tCur tPrev [] prev hstep hhas
  simp only [List.reverse_nil, List.nil_append] at hchk
  exact checkNextAux_sound prev cur tCur (trieGet tPrev prev) false false hchk hval hcomp

def dpT0 : BoolTrie := (N (L 0) (L 1))
def dpT1 : BoolTrie := (N (N (L 1) (L 1)) (N (L 1) E))
def dpT2 : BoolTrie := (N (N (N (L 1) (L 2)) (N (L 2) E)) (N (N (L 2) (L 3)) E))
def dpT3 : BoolTrie := (N (N (N (N (L 3) (L 3)) (N (L 3) E)) (N (N (L 3) (L 3)) E)) (N (N (N (L 3) (L 4)) (N (L 3) E)) E))
def dpT4 : BoolTrie := (N (N (N (N (N (L 4) (L 4)) (N (L 4) E)) (N (N (L 5) (L 5)) E)) (N (N (N (L 4) (L 5)) (N (L 5) E)) E)) (N (N (N (N (L 4) (L 5)) (N (L 5) E)) (N (N (L 5) (L 6)) E)) E))
def dpT5 : BoolTrie := (N (N (N (N (N (N (L 6) (L 6)) (N (L 6) E)) (N (N (L 6) (L 6)) E)) (N (N (N (L 6) (L 7)) (N (L 6) E)) E)) (N (N (N (N (L 6) (L 7)) (N (L 7) E)) (N (N (L 6) (L 7)) E)) E)) (N (N (N (N (N (L 6) (L 7)) (N (L 7) E)) (N (N (L 7) (L 7)) E)) (N (N (N (L 6) (L 7)) (N (L 7) E)) E)) E))
def dpT6 : BoolTrie := (N (N (N (N (N (N (N (L 7) (L 8)) (N (L 8) E)) (N (N (L 8) (L 8)) E)) (N (N (N (L 8) (L 9)) (N (L 8) E)) E)) (N (N (N (N (L 8) (L 9)) (N (L 9) E)) (N (N (L 9) (L 9)) E)) E)) (N (N (N (N (N (L 8) (L 8)) (N (L 8) E)) (N (N (L 9) (L 9)) E)) (N (N (N (L 8) (L 9)) (N (L 9) E)) E)) E)) (N (N (N (N (N (N (L 8) (L 9)) (N (L 8) E)) (N (N (L 9) (L 9)) E)) (N (N (N (L 9) (L 10)) (N (L 9) E)) E)) (N (N (N (N (L 8) (L 9)) (N (L 9) E)) (N (N (L 9) (L 10)) E)) E)) E))
def dpT7 : BoolTrie := (N (N (N (N (N (N (N (N (L 10) (L 10)) (N (L 10) E)) (N (N (L 11) (L 11)) E)) (N (N (N (L 10) (L 11)) (N (L 10) E)) E)) (N (N (N (N (L 10) (L 11)) (N (L 11) E)) (N (N (L 11) (L 11)) E)) E)) (N (N (N (N (N (L 11) (L 11)) (N (L 11) E)) (N (N (L 12) (L 12)) E)) (N (N (N (L 11) (L 11)) (N (L 11) E)) E)) E)) (N (N (N (N (N (N (L 10) (L 11)) (N (L 11) E)) (N (N (L 11) (L 11)) E)) (N (N (N (L 11) (L 12)) (N (L 11) E)) E)) (N (N (N (N (L 10) (L 11)) (N (L 11) E)) (N (N (L 11) (L 11)) E)) E)) E)) (N (N (N (N (N (N (N (L 10) (L 11)) (N (L 11) E)) (N (N (L 11) (L 11)) E)) (N (N (N (L 11) (L 12)) (N (L 11) E)) E)) (N (N (N (N (L 11) (L 12)) (N (L 12) E)) (N (N (L 11) (L 12)) E)) E)) (N (N (N (N (N (L 11) (L 11)) (N (L 11) E)) (N (N (L 12) (L 12)) E)) (N (N (N (L 11) (L 12)) (N (L 11) E)) E)) E)) E))
def dpT8 : BoolTrie := (N (N (N (N (N (N (N (N (N (L 12) (L 13)) (N (L 13) E)) (N (N (L 13) (L 13)) E)) (N (N (N (L 13) (L 14)) (N (L 13) E)) E)) (N (N (N (N (L 13) (L 14)) (N (L 14) E)) (N (N (L 13) (L 14)) E)) E)) (N (N (N (N (N (L 13) (L 13)) (N (L 13) E)) (N (N (L 14) (L 14)) E)) (N (N (N (L 13) (L 14)) (N (L 13) E)) E)) E)) (N (N (N (N (N (N (L 13) (L 14)) (N (L 13) E)) (N (N (L 14) (L 14)) E)) (N (N (N (L 14) (L 15)) (N (L 14) E)) E)) (N (N (N (N (L 13) (L 14)) (N (L 14) E)) (N (N (L 14) (L 14)) E)) E)) E)) (N (N (N (N (N (N (N (L 13) (L 14)) (N (L 14) E)) (N (N (L 13) (L 14)) E)) (N (N (N (L 13) (L 14)) (N (L 14) E)) E)) (N (N (N (N (L 14) (L 15)) (N (L 15) E)) (N (N (L 14) (L 15)) E)) E)) (N (N (N (N (N (L 13) (L 14)) (N (L 14) E)) (N (N (L 14) (L 14)) E)) (N (N (N (L 13) (L 14)) (N (L 14) E)) E)) E)) E)) (N (N (N (N (N (N (N (N (L 13) (L 14)) (N (L 14) E)) (N (N (L 14) (L 14)) E)) (N (N (N (L 13) (L 14)) (N (L 14) E)) E)) (N (N (N (N (L 14) (L 15)) (N (L 15) E)) (N (N (L 14) (L 15)) E)) E)) (N (N (N (N (N (L 14) (L 14)) (N (L 14) E)) (N (N (L 15) (L 15)) E)) (N (N (N (L 14) (L 15)) (N (L 14) E)) E)) E)) (N (N (N (N (N (N (L 13) (L 14)) (N (L 14) E)) (N (N (L 14) (L 14)) E)) (N (N (N (L 14) (L 15)) (N (L 14) E)) E)) (N (N (N (N (L 14) (L 15)) (N (L 15) E)) (N (N (L 14) (L 15)) E)) E)) E)) E))

def dpT : ℕ → BoolTrie
  | 0 => dpT0
  | 1 => dpT1
  | 2 => dpT2
  | 3 => dpT3
  | 4 => dpT4
  | 5 => dpT5
  | 6 => dpT6
  | 7 => dpT7
  | _ => dpT8

lemma step_ok_0 : stepValid dpT0 dpT1 = true := by decide
lemma step_ok_1 : stepValid dpT1 dpT2 = true := by decide
lemma step_ok_2 : stepValid dpT2 dpT3 = true := by decide
lemma step_ok_3 : stepValid dpT3 dpT4 = true := by decide
lemma step_ok_4 : stepValid dpT4 dpT5 = true := by decide
lemma step_ok_5 : stepValid dpT5 dpT6 = true := by decide
lemma step_ok_6 : stepValid dpT6 dpT7 = true := by decide
lemma step_ok_7 : stepValid dpT7 dpT8 = true := by decide

lemma dpT_step_ok {d : ℕ} (hd : d < 8) : stepValid (dpT d) (dpT (d + 1)) = true := by
  interval_cases d
  · exact step_ok_0
  · exact step_ok_1
  · exact step_ok_2
  · exact step_ok_3
  · exact step_ok_4
  · exact step_ok_5
  · exact step_ok_6
  · exact step_ok_7

lemma max_ok_6 : trieMax dpT6 = 10 := by decide
lemma max_ok_7 : trieMax dpT7 = 12 := by decide
lemma max_ok_8 : trieMax dpT8 = 15 := by decide

def rowOf (S : Finset (ℕ × ℕ)) (d : ℕ) : List Bool :=
  (List.range (d + 1)).map (fun i => decide ((i, d - i) ∈ S))

def rowsRev (S : Finset (ℕ × ℕ)) : ℕ → List (List Bool)
  | 0 => [rowOf S 0]
  | d + 1 => rowOf S (d + 1) :: rowsRev S d

lemma rowValidAux_of_forall (prev : Bool) (l : List Bool)
    (h0 : prev = true → l.head? ≠ some true)
    (h1 : ∀ i, i + 1 < l.length → !(l[i]! && l[i + 1]!) = true) :
    rowValidAux prev l = true := by
  induction l generalizing prev with
  | nil => simp [rowValidAux]
  | cons b t ih =>
    simp only [rowValidAux, Bool.and_eq_true]
    constructor
    · cases prev <;> cases b <;> simp_all
    · apply ih
      · intro hb
        cases t with
        | nil => simp
        | cons b' t' =>
          have := h1 0 (by simp)
          subst hb
          cases b' <;> simp_all
      · intro i hi
        have := h1 (i + 1) (by simp; omega)
        simpa using this

lemma rowOf_valid {n d : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) :
    rowValidAux false (rowOf S d) = true := by
  apply rowValidAux_of_forall
  · simp
  · intro i hi
    simp only [rowOf, List.length_map, List.length_range] at hi
    have hget1 : (rowOf S d)[i]! = decide ((i, d - i) ∈ S) := by
      simp [rowOf, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : i < d + 1)]
    have hget2 : (rowOf S d)[i + 1]! = decide ((i + 1, d - (i + 1)) ∈ S) := by
      simp [rowOf, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : i + 1 < d + 1)]
    rw [hget1, hget2]
    by_cases h1 : (i, d - i) ∈ S
    · by_cases h2 : (i + 1, d - (i + 1)) ∈ S
      · exfalso
        exact (mem_indepSets.mp hS).2 _ h1 _ h2 (by unfold Adj; omega)
      · simp [h1, h2]
    · simp [h1]

lemma rowCompatAux_of_forall :
    ∀ (prev cur : List Bool) (prevBit : Bool),
      cur.length = prev.length + 1 →
      (prevBit = true → cur.head? ≠ some true) →
      (∀ i, i < prev.length → !(prev[i]! && cur[i]!) = true) →
      (∀ i, i < prev.length → !(prev[i]! && cur[i + 1]!) = true) →
      rowCompatAux prevBit prev cur = true
  | [], [c], prevBit, _, h0, _, _ => by
    simp only [rowCompatAux]
    cases prevBit <;> cases c <;> simp_all
  | [], [], _, hlen, _, _, _ => by simp at hlen
  | [], _ :: _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | p :: ps, c :: cs, prevBit, hlen, h0, h1, h2 => by
    simp only [rowCompatAux, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases prevBit <;> cases c <;> simp_all
    · have := h1 0 (by simp)
      simpa using this
    · apply rowCompatAux_of_forall ps cs p (by simp at hlen; omega)
      · intro hp
        cases cs with
        | nil => simp
        | cons c' cs' =>
          have := h2 0 (by simp)
          subst hp
          cases c' <;> simp_all
      · intro i hi
        have := h1 (i + 1) (by simp; omega)
        simpa using this
      · intro i hi
        have := h2 (i + 1) (by simp; omega)
        simpa using this

lemma rowOf_compat {n d : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) :
    rowCompatAux false (rowOf S d) (rowOf S (d + 1)) = true := by
  apply rowCompatAux_of_forall
  · simp [rowOf]
  · simp
  · intro i hi
    simp only [rowOf, List.length_map, List.length_range] at hi
    have hget1 : (rowOf S d)[i]! = decide ((i, d - i) ∈ S) := by
      simp [rowOf, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : i < d + 1)]
    have hget2 : (rowOf S (d + 1))[i]! = decide ((i, d + 1 - i) ∈ S) := by
      simp [rowOf, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : i < d + 2)]
    rw [hget1, hget2]
    by_cases h1 : (i, d - i) ∈ S
    · by_cases h2 : (i, d + 1 - i) ∈ S
      · exfalso
        exact (mem_indepSets.mp hS).2 _ h1 _ h2 (by unfold Adj; omega)
      · simp [h1, h2]
    · simp [h1]
  · intro i hi
    simp only [rowOf, List.length_map, List.length_range] at hi
    have hget1 : (rowOf S d)[i]! = decide ((i, d - i) ∈ S) := by
      simp [rowOf, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : i < d + 1)]
    have hget2 : (rowOf S (d + 1))[i + 1]! = decide ((i + 1, d - i) ∈ S) := by
      simp [rowOf, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : i + 1 < d + 2)]
    rw [hget1, hget2]
    by_cases h1 : (i, d - i) ∈ S
    · by_cases h2 : (i + 1, d - i) ∈ S
      · exfalso
        exact (mem_indepSets.mp hS).2 _ h1 _ h2 (by unfold Adj; omega)
      · simp [h1, h2]
    · simp [h1]

lemma popcount_map_eq_length_filter {α : Type*} (l : List α) (f : α → Bool) :
    popcount (l.map f) = (l.filter f).length := by
  induction l with
  | nil => simp [popcount]
  | cons a t ih =>
    cases h : f a <;> simp [popcount, ih, h]

lemma popcount_rowOf (S : Finset (ℕ × ℕ)) (d : ℕ) :
    popcount (rowOf S d) = (S.filter (fun p => p.1 + p.2 = d)).card := by
  rw [rowOf, popcount_map_eq_length_filter]
  have h1 : ((List.range (d + 1)).filter (fun x => decide ((x, d - x) ∈ S))).length =
      ((Finset.range (d + 1)).filter (fun i => (i, d - i) ∈ S)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext x
    simp
  rw [h1]
  have hbi : S.filter (fun p => p.1 + p.2 = d) =
      ((Finset.range (d + 1)).filter (fun i => (i, d - i) ∈ S)).image (fun i => (i, d - i)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨hpS, hsum⟩
      refine ⟨p.1, ⟨by omega, ?_⟩, ?_⟩
      · have : (p.1, d - p.1) = p := by ext <;> simp <;> omega
        rw [this]; exact hpS
      · ext <;> simp <;> omega
    · rintro ⟨i, ⟨hi, hmem⟩, rfl⟩
      exact ⟨hmem, by omega⟩
  rw [hbi, Finset.card_image_of_injective]
  intro a b hab
  exact congrArg Prod.fst hab

def prefixCard (S : Finset (ℕ × ℕ)) (d : ℕ) : ℕ :=
  (S.filter (fun p => p.1 + p.2 ≤ d)).card

lemma prefixCard_zero (S : Finset (ℕ × ℕ)) :
    prefixCard S 0 = popcount (rowOf S 0) := by
  rw [popcount_rowOf]
  simp only [prefixCard]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

lemma prefixCard_succ (S : Finset (ℕ × ℕ)) (d : ℕ) :
    prefixCard S (d + 1) = prefixCard S d + popcount (rowOf S (d + 1)) := by
  rw [popcount_rowOf]
  simp only [prefixCard]
  have hsplit : S.filter (fun p => p.1 + p.2 ≤ d + 1) =
      S.filter (fun p => p.1 + p.2 ≤ d) ∪ S.filter (fun p => p.1 + p.2 = d + 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hle : p.1 + p.2 ≤ d
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  have hdisj : Disjoint (S.filter (fun p => p.1 + p.2 ≤ d))
      (S.filter (fun p => p.1 + p.2 = d + 1)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

lemma prefixCard_eq_card {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ V n) :
    prefixCard S n = S.card := by
  simp only [prefixCard]
  congr 1
  ext p
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hp
  exact mem_V.mp (hS hp)

lemma dp_bound {n d : ℕ} (hd : d ≤ 8) {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) :
    trieHas (dpT d) (rowOf S d) = true ∧
    prefixCard S d ≤ trieGet (dpT d) (rowOf S d) := by
  induction d with
  | zero =>
    rw [prefixCard_zero]
    simp only [dpT, dpT0, rowOf, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, Nat.sub_zero]
    by_cases h : (0, 0) ∈ S <;> simp [h, trieHas, trieGet, popcount]
  | succ d ih =>
    have ⟨hhas, hle⟩ := ih (by omega)
    have hstep := dpT_step_ok (by omega : d < 8)
    have ⟨hhas', hle'⟩ := stepValid_sound hstep hhas (rowOf_valid hS) (rowOf_compat hS)
    refine ⟨hhas', ?_⟩
    rw [prefixCard_succ]
    omega

lemma alpha_le_trieMax {n : ℕ} (hn : n ≤ 8) : alpha n ≤ trieMax (dpT n) := by
  apply alpha_le_of_forall
  intro S hS
  rw [← prefixCard_eq_card (mem_indepSets.mp hS).1]
  exact (dp_bound hn hS).2.trans (trieGet_le_trieMax _ _)

lemma alpha_6 : alpha 6 = 10 :=
  le_antisymm ((alpha_le_trieMax (by omega)).trans (by change trieMax dpT6 ≤ 10; rw [max_ok_6]))
    (alphaFormula_le_alpha 6)

lemma alpha_7 : alpha 7 = 12 :=
  le_antisymm ((alpha_le_trieMax (by omega)).trans (by change trieMax dpT7 ≤ 12; rw [max_ok_7]))
    (alphaFormula_le_alpha 7)

lemma alpha_8 : alpha 8 = 15 :=
  le_antisymm ((alpha_le_trieMax (by omega)).trans (by change trieMax dpT8 ≤ 15; rw [max_ok_8]))
    (alphaFormula_le_alpha 8)

theorem alpha_eq_formula : ∀ n : ℕ, 6 ≤ n → alpha n = alphaFormula n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h9 : n < 9
    · interval_cases n
      · exact alpha_6
      · exact alpha_7
      · exact alpha_8
    · have hge9 : 9 ≤ n := by omega
      have hprev : alpha (n - 3) = alphaFormula (n - 3) := ih (n - 3) (by omega) (by omega)
      have heven : Even n → alpha (n - 4) + 1 < alpha (n - 3) := by
        intro hev
        have h10 : 10 ≤ n := by
          rcases hev with ⟨m, rfl⟩; omega
        rw [ih (n - 4) (by omega) (by omega), hprev]
        exact alphaFormula_strict_inc_gap h10
      have hlower : n + alpha (n - 3) ≤ alpha n := by
        rw [hprev, ← alphaFormula_sub_three (by omega)]
        exact alphaFormula_le_alpha n
      have ⟨hα, _⟩ := peeling_all (by omega) heven hlower
      rw [hα, hprev, ← alphaFormula_sub_three (by omega)]

lemma max_indep_subABC {n : ℕ} (hn : 9 ≤ n) {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n)
    (hcard : S.card = alpha n) :
    (subA n S).card = alpha (n - 3) ∧
    (subB n S).card = alpha (n - 3) ∧
    (subC n S).card = alpha (n - 3) := by
  have heven : Even n → alpha (n - 4) + 1 < alpha (n - 3) := by
    intro hev
    have h10 : 10 ≤ n := by rcases hev with ⟨m, rfl⟩; omega
    rw [alpha_eq_formula (n - 4) (by omega), alpha_eq_formula (n - 3) (by omega)]
    exact alphaFormula_strict_inc_gap h10
  have hlower : n + alpha (n - 3) ≤ alpha n := by
    rw [alpha_eq_formula (n - 3) (by omega), alpha_eq_formula n (by omega),
      ← alphaFormula_sub_three (by omega)]
  exact (peeling_all (by omega) heven hlower).2 S hS hcard

/-! ## Section 4: Optimal path backtracking and standard maximum independent sets -/

def optPredsAux (prevBit : Bool) (need : ℕ) : BoolTrie → List Bool → List (List Bool)
  | L v, [c] =>
      if !(prevBit && c) && decide (v = need) then [[]] else []
  | N l r, c :: cs =>
      if prevBit && c then []
      else
        let r0 := (optPredsAux false need l cs).map (false :: ·)
        let r1 := if !c then (optPredsAux true need r cs).map (true :: ·) else []
        r0 ++ r1
  | _, _ => []

lemma mem_optPredsAux :
    ∀ (tPrev : BoolTrie) (prev cur : List Bool) (prevBit : Bool) (need : ℕ),
      trieHas tPrev prev = true →
      trieGet tPrev prev = need →
      rowCompatAux prevBit prev cur = true →
      prev ∈ optPredsAux prevBit need tPrev cur
  | E, _, _, _, _, hhas, _, _ => by simp [trieHas] at hhas
  | L v, [], [c], prevBit, need, _, hget, hcomp => by
    simp only [trieGet] at hget
    simp only [rowCompatAux] at hcomp
    simp [optPredsAux, hcomp, hget]
  | L _, [], [], _, _, _, _, hcomp => by simp [rowCompatAux] at hcomp
  | L _, [], _ :: _ :: _, _, _, _, _, hcomp => by simp [rowCompatAux] at hcomp
  | L _, _ :: _, _, _, _, hhas, _, _ => by simp [trieHas] at hhas
  | N _ _, [], _, _, _, hhas, _, _ => by simp [trieHas] at hhas
  | N _ _, _ :: _, [], _, _, _, _, hcomp => by simp [rowCompatAux] at hcomp
  | N l r, false :: ps, c :: cs, prevBit, need, hhas, hget, hcomp => by
    simp only [rowCompatAux, Bool.and_eq_true] at hcomp
    have hpb : (prevBit && c) = false := by cases prevBit <;> cases c <;> simp_all
    simp only [optPredsAux, hpb, Bool.false_eq_true, ↓reduceIte, List.mem_append]
    left
    rw [List.mem_map]
    exact ⟨ps, mem_optPredsAux l ps cs false need hhas hget hcomp.2, rfl⟩
  | N l r, true :: ps, c :: cs, prevBit, need, hhas, hget, hcomp => by
    simp only [rowCompatAux, Bool.and_eq_true] at hcomp
    have hpb : (prevBit && c) = false := by cases prevBit <;> cases c <;> simp_all
    have hc : c = false := by cases c <;> simp_all
    subst hc
    simp only [optPredsAux, hpb, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.mem_append]
    right
    rw [List.mem_map]
    exact ⟨ps, mem_optPredsAux r ps cs true need hhas hget hcomp.2, rfl⟩

def optPathsFrom : ℕ → List Bool → List (List (List Bool))
  | 0, r => [[r]]
  | d + 1, cur =>
      let need := trieGet (dpT (d + 1)) cur - popcount cur
      (optPredsAux false need (dpT d) cur).flatMap (fun prev =>
        (optPathsFrom d prev).map (cur :: ·))

def optRootsAux (target : ℕ) : List Bool → BoolTrie → List (List Bool)
  | _, E => []
  | pfxRev, L v => if v = target then [pfxRev.reverse] else []
  | pfxRev, N l r =>
      optRootsAux target (false :: pfxRev) l ++ optRootsAux target (true :: pfxRev) r

lemma mem_optRootsAux (target : ℕ) :
    ∀ (t : BoolTrie) (pfxRev rest : List Bool),
      trieHas t rest = true →
      trieGet t rest = target →
      pfxRev.reverse ++ rest ∈ optRootsAux target pfxRev t
  | E, _, _, hhas, _ => by simp [trieHas] at hhas
  | L v, pfxRev, [], _, hget => by
    simp only [trieGet] at hget
    simp [optRootsAux, hget]
  | L _, _, _ :: _, hhas, _ => by simp [trieHas] at hhas
  | N _ _, _, [], hhas, _ => by simp [trieHas] at hhas
  | N l r, pfxRev, false :: rest, hhas, hget => by
    simp only [optRootsAux, List.mem_append]
    left
    simpa [List.reverse_cons, List.append_assoc] using
      mem_optRootsAux target l (false :: pfxRev) rest hhas hget
  | N l r, pfxRev, true :: rest, hhas, hget => by
    simp only [optRootsAux, List.mem_append]
    right
    simpa [List.reverse_cons, List.append_assoc] using
      mem_optRootsAux target r (true :: pfxRev) rest hhas hget

def allOptPaths (n target : ℕ) : List (List (List Bool)) :=
  (optRootsAux target [] (dpT n)).flatMap (optPathsFrom n)

lemma rowsRev_mem_optPathsFrom {n d : ℕ} (hd : d ≤ 8) {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n)
    (heq : prefixCard S d = trieGet (dpT d) (rowOf S d)) :
    rowsRev S d ∈ optPathsFrom d (rowOf S d) := by
  induction d with
  | zero => simp [rowsRev, optPathsFrom]
  | succ d ih =>
    have ⟨hhas, hle⟩ := dp_bound (by omega : d ≤ 8) hS
    have hstep := dpT_step_ok (by omega : d < 8)
    have ⟨_, hle'⟩ := stepValid_sound hstep hhas (rowOf_valid hS) (rowOf_compat hS)
    rw [prefixCard_succ] at heq
    have heq_prev : prefixCard S d = trieGet (dpT d) (rowOf S d) := by omega
    have hneed : trieGet (dpT d) (rowOf S d) =
        trieGet (dpT (d + 1)) (rowOf S (d + 1)) - popcount (rowOf S (d + 1)) := by omega
    simp only [rowsRev, optPathsFrom, List.mem_flatMap, List.mem_map]
    refine ⟨rowOf S d, ?_, rowsRev S d, ih (by omega) heq_prev, rfl⟩
    exact mem_optPredsAux (dpT d) (rowOf S d) (rowOf S (d + 1)) false _ hhas hneed (rowOf_compat hS)

lemma rowsRev_mem_allOptPaths {n target : ℕ} (hn : n ≤ 8) (ht : trieMax (dpT n) = target)
    {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets n) (hcard : S.card = target) :
    rowsRev S n ∈ allOptPaths n target := by
  subst ht
  have ⟨hhas, hle⟩ := dp_bound hn hS
  rw [prefixCard_eq_card (mem_indepSets.mp hS).1, hcard] at hle
  have hmax := trieGet_le_trieMax (dpT n) (rowOf S n)
  have hget : trieGet (dpT n) (rowOf S n) = trieMax (dpT n) := le_antisymm hmax hle
  simp only [allOptPaths, List.mem_flatMap]
  refine ⟨rowOf S n, ?_, ?_⟩
  · simpa using mem_optRootsAux (trieMax (dpT n)) (dpT n) [] (rowOf S n) hhas hget
  · apply rowsRev_mem_optPathsFrom hn hS
    rw [prefixCard_eq_card (mem_indepSets.mp hS).1, hcard, hget]

def pathMem (m : ℕ) (p : List (List Bool)) (i j : ℕ) : Bool :=
  (p.getD (m - (i + j)) []).getD i false

lemma pathMem_rowsRev {m i j : ℕ} (hij : i + j ≤ m) (S : Finset (ℕ × ℕ)) :
    pathMem m (rowsRev S m) i j = decide ((i, j) ∈ S) := by
  induction m with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    simp [pathMem, rowsRev, rowOf]
  | succ m ih =>
    by_cases heq : i + j = m + 1
    · have hsub : m + 1 - (i + j) = 0 := by omega
      simp only [pathMem, hsub, rowsRev, List.getD_cons_zero, rowOf]
      have hget : ((List.range (m + 1 + 1)).map (fun k => decide ((k, m + 1 - k) ∈ S))).getD i false =
          decide ((i, m + 1 - i) ∈ S) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by omega : i < m + 1 + 1)]
        simp
      rw [hget]
      have : m + 1 - i = j := by omega
      rw [this]
    · have hle : i + j ≤ m := by omega
      have hsub : m + 1 - (i + j) = (m - (i + j)) + 1 := by omega
      simp only [pathMem, hsub, rowsRev, List.getD_cons_succ]
      exact ih hle

/-! ### Standard maximum independent sets for n % 3 = 1 and n % 3 = 2 -/

def stdMem1_0 (n : ℕ) (a b : Fin 3) (p : ℕ × ℕ) : Bool :=
  let base := decide (color p = 0)
  let pA :=
    if a = 0 then base
    else if a = 1 then
      if p = (0, n - 1) then false else if p = (0, n) then true else base
    else
      if p = (0, n - 1) || p = (1, n - 3) then false
      else if p = (0, n) || p = (0, n - 2) then true else base
  if b = 0 then pA
  else if b = 1 then
    if p = (n - 1, 0) then false else if p = (n, 0) then true else pA
  else
    if p = (n - 1, 0) || p = (n - 3, 1) then false
    else if p = (n, 0) || p = (n - 2, 0) then true else pA

def stdMem1 (n : ℕ) (c a b : Fin 3) (p : ℕ × ℕ) : Bool :=
  stdMem1_0 n a b ((rot n)^[c.val] p)

def std1_0 (n : ℕ) (a b : Fin 3) : Finset (ℕ × ℕ) :=
  (V n).filter (fun p => stdMem1_0 n a b p = true)

def std1 (n : ℕ) (c a b : Fin 3) : Finset (ℕ × ℕ) :=
  (V n).filter (fun p => stdMem1 n c a b p = true)

lemma mem_std1_0 {n : ℕ} {a b : Fin 3} {p : ℕ × ℕ} :
    p ∈ std1_0 n a b ↔ p ∈ V n ∧ stdMem1_0 n a b p = true := Finset.mem_filter

lemma mem_std1 {n : ℕ} {c a b : Fin 3} {p : ℕ × ℕ} :
    p ∈ std1 n c a b ↔ p ∈ V n ∧ stdMem1 n c a b p = true := Finset.mem_filter

def stdMem2_0 (n : ℕ) (a b : Fin 3) (p : ℕ × ℕ) : Bool :=
  let base := decide (color p = 0)
  let pA :=
    if a = 0 then base
    else if a = 1 then
      if p = (1, n - 1) then false else if p = (0, n) then true else base
    else
      if p = (1, n - 1) || p = (2, n - 3) then false
      else if p = (0, n) || p = (2, n - 2) then true else base
  if b = 0 then pA
  else if b = 1 then
    if p = (n - 1, 1) then false else if p = (n, 0) then true else pA
  else
    if p = (n - 1, 1) || p = (n - 3, 2) then false
    else if p = (n, 0) || p = (n - 2, 2) then true else pA

def stdMem2 (n : ℕ) (c a b : Fin 3) (p : ℕ × ℕ) : Bool :=
  stdMem2_0 n a b ((rot n)^[c.val] p)

def std2_0 (n : ℕ) (a b : Fin 3) : Finset (ℕ × ℕ) :=
  (V n).filter (fun p => stdMem2_0 n a b p = true)

def std2 (n : ℕ) (c a b : Fin 3) : Finset (ℕ × ℕ) :=
  (V n).filter (fun p => stdMem2 n c a b p = true)

lemma mem_std2_0 {n : ℕ} {a b : Fin 3} {p : ℕ × ℕ} :
    p ∈ std2_0 n a b ↔ p ∈ V n ∧ stdMem2_0 n a b p = true := Finset.mem_filter

lemma mem_std2 {n : ℕ} {c a b : Fin 3} {p : ℕ × ℕ} :
    p ∈ std2 n c a b ↔ p ∈ V n ∧ stdMem2 n c a b p = true := Finset.mem_filter

def allVerts (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n + 1)).flatMap (fun i => (List.range (n + 1 - i)).map (fun j => (i, j)))

lemma mem_allVerts {n : ℕ} {q : ℕ × ℕ} : q ∈ allVerts n ↔ q ∈ V n := by
  simp only [allVerts, List.mem_flatMap, List.mem_range, List.mem_map, mem_V]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    simp only; omega
  · intro hq
    exact ⟨q.1, by omega, q.2, by omega, rfl⟩

def agreeAB (n : ℕ) (pA pB : List (List Bool)) : Bool :=
  (allVerts (n - 6)).all (fun q => pathMem (n - 3) pA (q.1 + 3) q.2 == pathMem (n - 3) pB q.1 q.2)

def agreeAC (n : ℕ) (pA pC : List (List Bool)) : Bool :=
  (allVerts (n - 6)).all (fun q => pathMem (n - 3) pA q.1 (q.2 + 3) == pathMem (n - 3) pC q.1 q.2)

def agreeBC (n : ℕ) (pB pC : List (List Bool)) : Bool :=
  (allVerts (n - 6)).all (fun q => pathMem (n - 3) pB q.1 (q.2 + 3) == pathMem (n - 3) pC (q.1 + 3) q.2)

def combMem (n : ℕ) (pA pB pC : List (List Bool)) (q : ℕ × ℕ) : Bool :=
  if q.1 + q.2 ≤ n - 3 then pathMem (n - 3) pA q.1 q.2
  else if 3 ≤ q.1 then pathMem (n - 3) pB (q.1 - 3) q.2
  else pathMem (n - 3) pC q.1 (q.2 - 3)

def fin3List : List (Fin 3) := [0, 1, 2]

def checkTriple9 (sols : List (List (List Bool))) : Bool :=
  sols.all fun pA =>
    (sols.filter (agreeAB 9 pA)).all fun pB =>
      (sols.filter (fun pC => agreeAC 9 pA pC && agreeBC 9 pB pC)).all fun pC =>
        (allVerts 9).all fun q => combMem 9 pA pB pC q == decide (color q = 0)

def checkTriple10 (sols : List (List (List Bool))) : Bool :=
  sols.all fun pA =>
    (sols.filter (agreeAB 10 pA)).all fun pB =>
      (sols.filter (fun pC => agreeAC 10 pA pC && agreeBC 10 pB pC)).all fun pC =>
        fin3List.any fun c => fin3List.any fun a => fin3List.any fun b =>
          (allVerts 10).all fun q => combMem 10 pA pB pC q == stdMem1 10 c a b q

def checkTriple11 (sols : List (List (List Bool))) : Bool :=
  sols.all fun pA =>
    (sols.filter (agreeAB 11 pA)).all fun pB =>
      (sols.filter (fun pC => agreeAC 11 pA pC && agreeBC 11 pB pC)).all fun pC =>
        fin3List.any fun c => fin3List.any fun a => fin3List.any fun b =>
          (allVerts 11).all fun q => combMem 11 pA pB pC q == stdMem2 11 c a b q

lemma base9_ok : checkTriple9 (allOptPaths 6 10) = true := by decide
lemma base10_ok : checkTriple10 (allOptPaths 7 12) = true := by decide
lemma base11_ok : checkTriple11 (allOptPaths 8 15) = true := by decide

lemma checkTriple9_elim {sols : List (List (List Bool))} (h : checkTriple9 sols = true)
    {pA pB pC : List (List Bool)} (hpA : pA ∈ sols) (hpB : pB ∈ sols) (hpC : pC ∈ sols)
    (hab : agreeAB 9 pA pB = true) (hac : agreeAC 9 pA pC = true) (hbc : agreeBC 9 pB pC = true) :
    ∀ q ∈ allVerts 9, combMem 9 pA pB pC q = decide (color q = 0) := by
  unfold checkTriple9 at h
  have h1 := List.all_eq_true.mp h pA hpA
  have h2 := List.all_eq_true.mp h1 pB (List.mem_filter.mpr ⟨hpB, hab⟩)
  have h3 := List.all_eq_true.mp h2 pC (List.mem_filter.mpr ⟨hpC, by simp [hac, hbc]⟩)
  intro q hq
  exact beq_iff_eq.mp (List.all_eq_true.mp h3 q hq)

lemma checkTriple10_elim {sols : List (List (List Bool))} (h : checkTriple10 sols = true)
    {pA pB pC : List (List Bool)} (hpA : pA ∈ sols) (hpB : pB ∈ sols) (hpC : pC ∈ sols)
    (hab : agreeAB 10 pA pB = true) (hac : agreeAC 10 pA pC = true) (hbc : agreeBC 10 pB pC = true) :
    ∃ c a b : Fin 3, ∀ q ∈ allVerts 10, combMem 10 pA pB pC q = stdMem1 10 c a b q := by
  unfold checkTriple10 at h
  have h1 := List.all_eq_true.mp h pA hpA
  have h2 := List.all_eq_true.mp h1 pB (List.mem_filter.mpr ⟨hpB, hab⟩)
  have h3 := List.all_eq_true.mp h2 pC (List.mem_filter.mpr ⟨hpC, by simp [hac, hbc]⟩)
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h3
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hc
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ha
  exact ⟨c, a, b, fun q hq => beq_iff_eq.mp (List.all_eq_true.mp hb q hq)⟩

lemma checkTriple11_elim {sols : List (List (List Bool))} (h : checkTriple11 sols = true)
    {pA pB pC : List (List Bool)} (hpA : pA ∈ sols) (hpB : pB ∈ sols) (hpC : pC ∈ sols)
    (hab : agreeAB 11 pA pB = true) (hac : agreeAC 11 pA pC = true) (hbc : agreeBC 11 pB pC = true) :
    ∃ c a b : Fin 3, ∀ q ∈ allVerts 11, combMem 11 pA pB pC q = stdMem2 11 c a b q := by
  unfold checkTriple11 at h
  have h1 := List.all_eq_true.mp h pA hpA
  have h2 := List.all_eq_true.mp h1 pB (List.mem_filter.mpr ⟨hpB, hab⟩)
  have h3 := List.all_eq_true.mp h2 pC (List.mem_filter.mpr ⟨hpC, by simp [hac, hbc]⟩)
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h3
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hc
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ha
  exact ⟨c, a, b, fun q hq => beq_iff_eq.mp (List.all_eq_true.mp hb q hq)⟩

lemma agree_subABC {n : ℕ} (hn : 9 ≤ n) (S : Finset (ℕ × ℕ)) :
    agreeAB n (rowsRev (subA n S) (n - 3)) (rowsRev (subB n S) (n - 3)) = true ∧
    agreeAC n (rowsRev (subA n S) (n - 3)) (rowsRev (subC n S) (n - 3)) = true ∧
    agreeBC n (rowsRev (subB n S) (n - 3)) (rowsRev (subC n S) (n - 3)) = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [agreeAB, List.all_eq_true]
    intro q hq
    have hqV := mem_V.mp (mem_allVerts.mp hq)
    rw [pathMem_rowsRev (by omega), pathMem_rowsRev (by omega), beq_iff_eq]
    congr 1; simp [mem_subA, mem_subB]; omega
  · rw [agreeAC, List.all_eq_true]
    intro q hq
    have hqV := mem_V.mp (mem_allVerts.mp hq)
    rw [pathMem_rowsRev (by omega), pathMem_rowsRev (by omega), beq_iff_eq]
    congr 1; simp [mem_subA, mem_subC]; omega
  · rw [agreeBC, List.all_eq_true]
    intro q hq
    have hqV := mem_V.mp (mem_allVerts.mp hq)
    rw [pathMem_rowsRev (by omega), pathMem_rowsRev (by omega), beq_iff_eq]
    congr 1; simp [mem_subB, mem_subC]

lemma combMem_subABC {n : ℕ} (hn : 9 ≤ n) (S : Finset (ℕ × ℕ)) {q : ℕ × ℕ} (hq : q ∈ V n) :
    combMem n (rowsRev (subA n S) (n - 3)) (rowsRev (subB n S) (n - 3))
      (rowsRev (subC n S) (n - 3)) q = decide (q ∈ S) := by
  have hqV := mem_V.mp hq
  unfold combMem
  split_ifs with h1 h2
  · rw [pathMem_rowsRev (by omega)]
    congr 1; simp [mem_subA, h1]
  · rw [pathMem_rowsRev (by omega)]
    congr 1; simp only [mem_subB]
    have : (q.1 - 3 + 3, q.2) = q := by ext <;> simp <;> omega
    rw [this]
  · have h3 : 3 ≤ q.2 := by omega
    rw [pathMem_rowsRev (by omega)]
    congr 1; simp only [mem_subC]
    have : (q.1, q.2 - 3 + 3) = q := by ext <;> simp <;> omega
    rw [this]

lemma classify_9 {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets 9) (hcard : S.card = alpha 9) :
    S = colorSet 9 0 := by
  have ⟨hA, hB, hC⟩ := max_indep_subABC (by omega) hS hcard
  have h93 : (9 - 3 : ℕ) = 6 := rfl
  rw [h93, alpha_6] at hA hB hC
  have hSA : subA 9 S ∈ indepSets 6 := h93 ▸ subA_mem_indepSets hS
  have hSB : subB 9 S ∈ indepSets 6 := h93 ▸ subB_mem_indepSets hS
  have hSC : subC 9 S ∈ indepSets 6 := h93 ▸ subC_mem_indepSets hS
  have hpA := rowsRev_mem_allOptPaths (n := 6) (target := 10) (by omega) max_ok_6 hSA hA
  have hpB := rowsRev_mem_allOptPaths (n := 6) (target := 10) (by omega) max_ok_6 hSB hB
  have hpC := rowsRev_mem_allOptPaths (n := 6) (target := 10) (by omega) max_ok_6 hSC hC
  have ⟨hab, hac, hbc⟩ := agree_subABC (by omega : 9 ≤ 9) S
  have hqAll := checkTriple9_elim base9_ok hpA hpB hpC hab hac hbc
  ext q
  rw [mem_colorSet]
  constructor
  · intro hqS
    have hqV := (mem_indepSets.mp hS).1 hqS
    refine ⟨hqV, ?_⟩
    have heq := hqAll q (mem_allVerts.mpr hqV)
    rw [combMem_subABC (by omega) S hqV] at heq
    simp [hqS] at heq
    exact heq
  · intro ⟨hqV, hc⟩
    have heq := hqAll q (mem_allVerts.mpr hqV)
    rw [combMem_subABC (by omega) S hqV] at heq
    simp [hc] at heq
    exact heq

lemma classify_10 {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets 10) (hcard : S.card = alpha 10) :
    ∃ c a b : Fin 3, S = std1 10 c a b := by
  have ⟨hA, hB, hC⟩ := max_indep_subABC (by omega) hS hcard
  have h103 : (10 - 3 : ℕ) = 7 := rfl
  rw [h103, alpha_7] at hA hB hC
  have hSA : subA 10 S ∈ indepSets 7 := h103 ▸ subA_mem_indepSets hS
  have hSB : subB 10 S ∈ indepSets 7 := h103 ▸ subB_mem_indepSets hS
  have hSC : subC 10 S ∈ indepSets 7 := h103 ▸ subC_mem_indepSets hS
  have hpA := rowsRev_mem_allOptPaths (n := 7) (target := 12) (by omega) max_ok_7 hSA hA
  have hpB := rowsRev_mem_allOptPaths (n := 7) (target := 12) (by omega) max_ok_7 hSB hB
  have hpC := rowsRev_mem_allOptPaths (n := 7) (target := 12) (by omega) max_ok_7 hSC hC
  have ⟨hab, hac, hbc⟩ := agree_subABC (by omega : 9 ≤ 10) S
  obtain ⟨c, a, b, hqAll⟩ := checkTriple10_elim base10_ok hpA hpB hpC hab hac hbc
  refine ⟨c, a, b, ?_⟩
  ext q
  rw [mem_std1]
  constructor
  · intro hqS
    have hqV := (mem_indepSets.mp hS).1 hqS
    refine ⟨hqV, ?_⟩
    have heq := hqAll q (mem_allVerts.mpr hqV)
    rw [combMem_subABC (by omega) S hqV] at heq
    simp [hqS] at heq
    exact heq
  · intro ⟨hqV, hm⟩
    have heq := hqAll q (mem_allVerts.mpr hqV)
    rw [combMem_subABC (by omega) S hqV] at heq
    simp [hm] at heq
    exact heq

lemma classify_11 {S : Finset (ℕ × ℕ)} (hS : S ∈ indepSets 11) (hcard : S.card = alpha 11) :
    ∃ c a b : Fin 3, S = std2 11 c a b := by
  have ⟨hA, hB, hC⟩ := max_indep_subABC (by omega) hS hcard
  have h113 : (11 - 3 : ℕ) = 8 := rfl
  rw [h113, alpha_8] at hA hB hC
  have hSA : subA 11 S ∈ indepSets 8 := h113 ▸ subA_mem_indepSets hS
  have hSB : subB 11 S ∈ indepSets 8 := h113 ▸ subB_mem_indepSets hS
  have hSC : subC 11 S ∈ indepSets 8 := h113 ▸ subC_mem_indepSets hS
  have hpA := rowsRev_mem_allOptPaths (n := 8) (target := 15) (by omega) max_ok_8 hSA hA
  have hpB := rowsRev_mem_allOptPaths (n := 8) (target := 15) (by omega) max_ok_8 hSB hB
  have hpC := rowsRev_mem_allOptPaths (n := 8) (target := 15) (by omega) max_ok_8 hSC hC
  have ⟨hab, hac, hbc⟩ := agree_subABC (by omega : 9 ≤ 11) S
  obtain ⟨c, a, b, hqAll⟩ := checkTriple11_elim base11_ok hpA hpB hpC hab hac hbc
  refine ⟨c, a, b, ?_⟩
  ext q
  rw [mem_std2]
  constructor
  · intro hqS
    have hqV := (mem_indepSets.mp hS).1 hqS
    refine ⟨hqV, ?_⟩
    have heq := hqAll q (mem_allVerts.mpr hqV)
    rw [combMem_subABC (by omega) S hqV] at heq
    simp [hqS] at heq
    exact heq
  · intro ⟨hqV, hm⟩
    have heq := hqAll q (mem_allVerts.mpr hqV)
    rw [combMem_subABC (by omega) S hqV] at heq
    simp [hm] at heq
    exact heq

/-! ### Properties of `std1` and `std2` (independence, cardinality, injectivity) -/

lemma stdMem1_0_eq_true {n : ℕ} (hn : 10 ≤ n) (a b : Fin 3) (p : ℕ × ℕ) :
    stdMem1_0 n a b p = true ↔
      (color p = 0 ∧ ¬ (a ≠ 0 ∧ p = (0, n - 1)) ∧ ¬ (a = 2 ∧ p = (1, n - 3)) ∧
        ¬ (b ≠ 0 ∧ p = (n - 1, 0)) ∧ ¬ (b = 2 ∧ p = (n - 3, 1))) ∨
      (a ≠ 0 ∧ p = (0, n)) ∨ (a = 2 ∧ p = (0, n - 2)) ∨
      (b ≠ 0 ∧ p = (n, 0)) ∨ (b = 2 ∧ p = (n - 2, 0)) := by
  have hA : ∀ x : Bool,
      ((if a = 0 then x
        else if a = 1 then if p = (0, n - 1) then false else if p = (0, n) then true else x
        else if p = (0, n - 1) || p = (1, n - 3) then false
             else if p = (0, n) || p = (0, n - 2) then true else x) = true) ↔
      ((x = true ∧ ¬ (a ≠ 0 ∧ p = (0, n - 1)) ∧ ¬ (a = 2 ∧ p = (1, n - 3))) ∨
       (a ≠ 0 ∧ p = (0, n)) ∨ (a = 2 ∧ p = (0, n - 2))) := by
    intro x
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_and,
      and_true, or_false, false_or, Bool.or_eq_true, decide_eq_true_eq]
    · split_ifs with h1 h2
      · subst h1; simp only [false_iff]
        rintro (⟨_, h⟩ | h)
        · exact h trivial
        · simp only [Prod.mk.injEq] at h; omega
      · subst h2; simp
      · simp [h1, h2]
    · split_ifs with h1 h2
      · simp only [Bool.false_eq_true, false_iff]
        rcases h1 with rfl | rfl
        · rintro (⟨_, h, _⟩ | h | h)
          · exact h rfl
          · simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; omega
        · rintro (⟨_, _, h⟩ | h | h)
          · exact h rfl
          · simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; omega
      · simp only [true_iff]; exact Or.inr h2
      · push Not at h1 h2
        simp [h1.1, h1.2, h2.1, h2.2]
  have hB : ∀ y : Bool,
      ((if b = 0 then y
        else if b = 1 then if p = (n - 1, 0) then false else if p = (n, 0) then true else y
        else if p = (n - 1, 0) || p = (n - 3, 1) then false
             else if p = (n, 0) || p = (n - 2, 0) then true else y) = true) ↔
      ((y = true ∧ ¬ (b ≠ 0 ∧ p = (n - 1, 0)) ∧ ¬ (b = 2 ∧ p = (n - 3, 1))) ∨
       (b ≠ 0 ∧ p = (n, 0)) ∨ (b = 2 ∧ p = (n - 2, 0))) := by
    intro y
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_and,
      and_true, or_false, false_or, Bool.or_eq_true, decide_eq_true_eq]
    · split_ifs with h1 h2
      · subst h1; simp only [false_iff]
        rintro (⟨_, h⟩ | h)
        · exact h trivial
        · simp only [Prod.mk.injEq] at h; omega
      · subst h2; simp
      · simp [h1, h2]
    · split_ifs with h1 h2
      · simp only [Bool.false_eq_true, false_iff]
        rcases h1 with rfl | rfl
        · rintro (⟨_, h, _⟩ | h | h)
          · exact h rfl
          · simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; omega
        · rintro (⟨_, _, h⟩ | h | h)
          · exact h rfl
          · simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; omega
      · simp only [true_iff]; exact Or.inr h2
      · push Not at h1 h2
        simp [h1.1, h1.2, h2.1, h2.2]
  unfold stdMem1_0
  dsimp only
  rw [hB, hA, decide_eq_true_eq]
  constructor
  · rintro (⟨(⟨hc, hn1, hn2⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩), hn3, hn4⟩ | h | h)
    · exact Or.inl ⟨hc, hn1, hn2, hn3, hn4⟩
    · exact Or.inr (Or.inl ⟨ha, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rintro (⟨hc, hn1, hn2, hn3, hn4⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | h | h)
    · exact Or.inl ⟨Or.inl ⟨hc, hn1, hn2⟩, hn3, hn4⟩
    · refine Or.inl ⟨Or.inr (Or.inl ⟨ha, rfl⟩), ?_, ?_⟩ <;>
        (rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega)
    · refine Or.inl ⟨Or.inr (Or.inr ⟨ha, rfl⟩), ?_, ?_⟩ <;>
        (rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

lemma stdMem2_0_eq_true {n : ℕ} (hn : 11 ≤ n) (a b : Fin 3) (p : ℕ × ℕ) :
    stdMem2_0 n a b p = true ↔
      (color p = 0 ∧ ¬ (a ≠ 0 ∧ p = (1, n - 1)) ∧ ¬ (a = 2 ∧ p = (2, n - 3)) ∧
        ¬ (b ≠ 0 ∧ p = (n - 1, 1)) ∧ ¬ (b = 2 ∧ p = (n - 3, 2))) ∨
      (a ≠ 0 ∧ p = (0, n)) ∨ (a = 2 ∧ p = (2, n - 2)) ∨
      (b ≠ 0 ∧ p = (n, 0)) ∨ (b = 2 ∧ p = (n - 2, 2)) := by
  have hA : ∀ x : Bool,
      ((if a = 0 then x
        else if a = 1 then if p = (1, n - 1) then false else if p = (0, n) then true else x
        else if p = (1, n - 1) || p = (2, n - 3) then false
             else if p = (0, n) || p = (2, n - 2) then true else x) = true) ↔
      ((x = true ∧ ¬ (a ≠ 0 ∧ p = (1, n - 1)) ∧ ¬ (a = 2 ∧ p = (2, n - 3))) ∨
       (a ≠ 0 ∧ p = (0, n)) ∨ (a = 2 ∧ p = (2, n - 2))) := by
    intro x
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_and,
      and_true, or_false, false_or, Bool.or_eq_true, decide_eq_true_eq]
    · split_ifs with h1 h2
      · subst h1; simp only [false_iff]
        rintro (⟨_, h⟩ | h)
        · exact h trivial
        · simp only [Prod.mk.injEq] at h; omega
      · subst h2; simp
      · simp [h1, h2]
    · split_ifs with h1 h2
      · simp only [Bool.false_eq_true, false_iff]
        rcases h1 with rfl | rfl
        · rintro (⟨_, h, _⟩ | h | h)
          · exact h rfl
          · simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; omega
        · rintro (⟨_, _, h⟩ | h | h)
          · exact h rfl
          · simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; omega
      · simp only [true_iff]; exact Or.inr h2
      · push Not at h1 h2
        simp [h1.1, h1.2, h2.1, h2.2]
  have hB : ∀ y : Bool,
      ((if b = 0 then y
        else if b = 1 then if p = (n - 1, 1) then false else if p = (n, 0) then true else y
        else if p = (n - 1, 1) || p = (n - 3, 2) then false
             else if p = (n, 0) || p = (n - 2, 2) then true else y) = true) ↔
      ((y = true ∧ ¬ (b ≠ 0 ∧ p = (n - 1, 1)) ∧ ¬ (b = 2 ∧ p = (n - 3, 2))) ∨
       (b ≠ 0 ∧ p = (n, 0)) ∨ (b = 2 ∧ p = (n - 2, 2))) := by
    intro y
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_and,
      and_true, or_false, false_or, Bool.or_eq_true, decide_eq_true_eq]
    · split_ifs with h1 h2
      · subst h1; simp only [false_iff]
        rintro (⟨_, h⟩ | h)
        · exact h trivial
        · simp only [Prod.mk.injEq] at h; omega
      · subst h2; simp
      · simp [h1, h2]
    · split_ifs with h1 h2
      · simp only [Bool.false_eq_true, false_iff]
        rcases h1 with rfl | rfl
        · rintro (⟨_, h, _⟩ | h | h)
          · exact h rfl
          · simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; omega
        · rintro (⟨_, _, h⟩ | h | h)
          · exact h rfl
          · simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; omega
      · simp only [true_iff]; exact Or.inr h2
      · push Not at h1 h2
        simp [h1.1, h1.2, h2.1, h2.2]
  unfold stdMem2_0
  dsimp only
  rw [hB, hA, decide_eq_true_eq]
  constructor
  · rintro (⟨(⟨hc, hn1, hn2⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩), hn3, hn4⟩ | h | h)
    · exact Or.inl ⟨hc, hn1, hn2, hn3, hn4⟩
    · exact Or.inr (Or.inl ⟨ha, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rintro (⟨hc, hn1, hn2, hn3, hn4⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | h | h)
    · exact Or.inl ⟨Or.inl ⟨hc, hn1, hn2⟩, hn3, hn4⟩
    · refine Or.inl ⟨Or.inr (Or.inl ⟨ha, rfl⟩), ?_, ?_⟩ <;>
        (rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega)
    · refine Or.inl ⟨Or.inr (Or.inr ⟨ha, rfl⟩), ?_, ?_⟩ <;>
        (rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

lemma stdMem1_0_interior {n : ℕ} (hn : 10 ≤ n) (a b : Fin 3) {p : ℕ × ℕ}
    (h1 : p.1 < n - 3) (h2 : p.2 < n - 3) :
    stdMem1_0 n a b p = decide (color p = 0) := by
  rw [Bool.eq_iff_iff, stdMem1_0_eq_true hn, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact h.1
    all_goals (simp only at h1 h2; omega)
  · intro hc
    refine Or.inl ⟨hc, ?_, ?_, ?_, ?_⟩ <;> (rintro ⟨_, rfl⟩; simp only at h1 h2; omega)

lemma stdMem2_0_interior {n : ℕ} (hn : 11 ≤ n) (a b : Fin 3) {p : ℕ × ℕ}
    (h1 : p.1 < n - 3) (h2 : p.2 < n - 3) :
    stdMem2_0 n a b p = decide (color p = 0) := by
  rw [Bool.eq_iff_iff, stdMem2_0_eq_true hn, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact h.1
    all_goals (simp only at h1 h2; omega)
  · intro hc
    refine Or.inl ⟨hc, ?_, ?_, ?_, ?_⟩ <;> (rintro ⟨_, rfl⟩; simp only at h1 h2; omega)

lemma std1_0_mem_indepSets {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) (a b : Fin 3) :
    std1_0 n a b ∈ indepSets n := by
  rw [mem_indepSets]
  refine ⟨Finset.filter_subset _ _, fun p hp q hq hadj => ?_⟩
  rw [mem_std1_0, mem_V, stdMem1_0_eq_true hn] at hp hq
  have h1 : ∀ x y : ℕ × ℕ, x.1 + x.2 ≤ n → y.1 + y.2 ≤ n → Adj x y →
      (color x = 0 ∧ ¬ (a ≠ 0 ∧ x = (0, n - 1)) ∧ ¬ (a = 2 ∧ x = (1, n - 3)) ∧
        ¬ (b ≠ 0 ∧ x = (n - 1, 0)) ∧ ¬ (b = 2 ∧ x = (n - 3, 1))) →
      ¬ ((a ≠ 0 ∧ y = (0, n)) ∨ (a = 2 ∧ y = (0, n - 2)) ∨
         (b ≠ 0 ∧ y = (n, 0)) ∨ (b = 2 ∧ y = (n - 2, 0))) := by
    rintro x y hx hy hxy ⟨hxc, hnr1, hnr2, hnr3, hnr4⟩
      (⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩)
    · unfold Adj at hxy; unfold color at hxc; apply hnr1; exact ⟨ha, by ext <;> simp <;> omega⟩
    · unfold Adj at hxy; unfold color at hxc
      by_cases hx0 : x.1 = 0
      · apply hnr1; exact ⟨by subst ha; decide, by ext <;> simp <;> omega⟩
      · apply hnr2; exact ⟨ha, by ext <;> simp <;> omega⟩
    · unfold Adj at hxy; unfold color at hxc; apply hnr3; exact ⟨hb, by ext <;> simp <;> omega⟩
    · unfold Adj at hxy; unfold color at hxc
      by_cases hy0 : x.2 = 0
      · apply hnr3; exact ⟨by subst hb; decide, by ext <;> simp <;> omega⟩
      · apply hnr4; exact ⟨hb, by ext <;> simp <;> omega⟩
  rcases hp.2 with hp0 | hpA <;> rcases hq.2 with hq0 | hqA
  · exact adj_color_ne hadj (hp0.1.trans hq0.1.symm)
  · exact h1 p q hp.1 hq.1 hadj hp0 hqA
  · exact h1 q p hq.1 hp.1 (adj_symm.mpr hadj) hq0 hpA
  · rcases hpA with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hqA with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    (unfold Adj at hadj; omega)

lemma std2_0_mem_indepSets {n : ℕ} (hn : 11 ≤ n) (hmod : n % 3 = 2) (a b : Fin 3) :
    std2_0 n a b ∈ indepSets n := by
  rw [mem_indepSets]
  refine ⟨Finset.filter_subset _ _, fun p hp q hq hadj => ?_⟩
  rw [mem_std2_0, mem_V, stdMem2_0_eq_true hn] at hp hq
  have h1 : ∀ x y : ℕ × ℕ, x.1 + x.2 ≤ n → y.1 + y.2 ≤ n → Adj x y →
      (color x = 0 ∧ ¬ (a ≠ 0 ∧ x = (1, n - 1)) ∧ ¬ (a = 2 ∧ x = (2, n - 3)) ∧
        ¬ (b ≠ 0 ∧ x = (n - 1, 1)) ∧ ¬ (b = 2 ∧ x = (n - 3, 2))) →
      ¬ ((a ≠ 0 ∧ y = (0, n)) ∨ (a = 2 ∧ y = (2, n - 2)) ∨
         (b ≠ 0 ∧ y = (n, 0)) ∨ (b = 2 ∧ y = (n - 2, 2))) := by
    rintro x y hx hy hxy ⟨hxc, hnr1, hnr2, hnr3, hnr4⟩
      (⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩)
    · unfold Adj at hxy; unfold color at hxc; apply hnr1; exact ⟨ha, by ext <;> simp <;> omega⟩
    · unfold Adj at hxy; unfold color at hxc
      by_cases hx1 : x.1 = 1
      · apply hnr1; exact ⟨by subst ha; decide, by ext <;> simp <;> omega⟩
      · apply hnr2; exact ⟨ha, by ext <;> simp <;> omega⟩
    · unfold Adj at hxy; unfold color at hxc; apply hnr3; exact ⟨hb, by ext <;> simp <;> omega⟩
    · unfold Adj at hxy; unfold color at hxc
      by_cases hy1 : x.2 = 1
      · apply hnr3; exact ⟨by subst hb; decide, by ext <;> simp <;> omega⟩
      · apply hnr4; exact ⟨hb, by ext <;> simp <;> omega⟩
  rcases hp.2 with hp0 | hpA <;> rcases hq.2 with hq0 | hqA
  · exact adj_color_ne hadj (hp0.1.trans hq0.1.symm)
  · exact h1 p q hp.1 hq.1 hadj hp0 hqA
  · exact h1 q p hq.1 hp.1 (adj_symm.mpr hadj) hq0 hpA
  · rcases hpA with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hqA with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    (unfold Adj at hadj; omega)

lemma card_swap_pair {α : Type*} [DecidableEq α] {S T : Finset α}
    (h1 : (S \ T).card = (T \ S).card) : S.card = T.card := by
  have hs := Finset.card_sdiff_add_card_inter S T
  have ht := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at ht
  omega

lemma card_std1_0 {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) (a b : Fin 3) :
    (std1_0 n a b).card = alphaFormula n := by
  rw [← card_colorSet_zero n]
  apply card_swap_pair
  let addA : Finset (ℕ × ℕ) :=
    if a = 0 then ∅ else if a = 1 then {(0, n)} else {(0, n), (0, n - 2)}
  let remA : Finset (ℕ × ℕ) :=
    if a = 0 then ∅ else if a = 1 then {(0, n - 1)} else {(0, n - 1), (1, n - 3)}
  let addB : Finset (ℕ × ℕ) :=
    if b = 0 then ∅ else if b = 1 then {(n, 0)} else {(n, 0), (n - 2, 0)}
  let remB : Finset (ℕ × ℕ) :=
    if b = 0 then ∅ else if b = 1 then {(n - 1, 0)} else {(n - 1, 0), (n - 3, 1)}
  have hs1 : std1_0 n a b \ colorSet n 0 = addA ∪ addB := by
    ext p
    simp only [Finset.mem_sdiff, mem_std1_0, mem_colorSet, mem_V, stdMem1_0_eq_true hn,
      Finset.mem_union, addA, addB]
    constructor
    · rintro ⟨⟨hpV, hp | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩⟩, hnc⟩
      · exact absurd ⟨hpV, hp.1⟩ hnc
      · left; fin_cases a <;> simp_all
      · left; subst ha; simp
      · right; fin_cases b <;> simp_all
      · right; subst hb; simp
    · intro h
      rcases h with hA | hB
      · fin_cases a
        · simp at hA
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at hA
          subst hA; refine ⟨⟨by omega, Or.inr (Or.inl ⟨by decide, rfl⟩)⟩, ?_⟩
          intro ⟨_, hc⟩; unfold color at hc; omega
        · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hA
          rcases hA with rfl | rfl
          · refine ⟨⟨by omega, Or.inr (Or.inl ⟨by decide, rfl⟩)⟩, ?_⟩
            intro ⟨_, hc⟩; unfold color at hc; omega
          · refine ⟨⟨by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, ?_⟩
            intro ⟨_, hc⟩; unfold color at hc; omega
      · fin_cases b
        · simp at hB
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at hB
          subst hB; refine ⟨⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))⟩, ?_⟩
          intro ⟨_, hc⟩; unfold color at hc; omega
        · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · refine ⟨⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))⟩, ?_⟩
            intro ⟨_, hc⟩; unfold color at hc; omega
          · refine ⟨⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩, ?_⟩
            intro ⟨_, hc⟩; unfold color at hc; omega
  have hs2 : colorSet n 0 \ std1_0 n a b = remA ∪ remB := by
    ext p
    simp only [Finset.mem_sdiff, mem_std1_0, mem_colorSet, mem_V, stdMem1_0_eq_true hn,
      Finset.mem_union, remA, remB]
    constructor
    · rintro ⟨⟨hpV, hpc⟩, hns⟩
      by_cases h1 : a ≠ 0 ∧ p = (0, n - 1)
      · left; rcases h1 with ⟨ha, rfl⟩; fin_cases a <;> simp_all
      · by_cases h2 : a = 2 ∧ p = (1, n - 3)
        · left; rcases h2 with ⟨rfl, rfl⟩; simp
        · by_cases h3 : b ≠ 0 ∧ p = (n - 1, 0)
          · right; rcases h3 with ⟨hb, rfl⟩; fin_cases b <;> simp_all
          · by_cases h4 : b = 2 ∧ p = (n - 3, 1)
            · right; rcases h4 with ⟨rfl, rfl⟩; simp
            · exact absurd ⟨hpV, Or.inl ⟨hpc, h1, h2, h3, h4⟩⟩ hns
    · intro h
      rcases h with hA | hB
      · fin_cases a
        · simp at hA
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at hA
          subst hA; refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
          rintro ⟨_, ⟨_, hnr, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
          · exact hnr ⟨by decide, rfl⟩
          all_goals (simp only [Prod.mk.injEq] at h; omega)
        · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hA
          rcases hA with rfl | rfl
          · refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
            rintro ⟨_, ⟨_, hnr, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
            · exact hnr ⟨by decide, rfl⟩
            all_goals (simp only [Prod.mk.injEq] at h; omega)
          · refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
            rintro ⟨_, ⟨_, _, hnr, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
            · exact hnr ⟨rfl, rfl⟩
            all_goals (simp only [Prod.mk.injEq] at h; omega)
      · fin_cases b
        · simp at hB
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at hB
          subst hB; refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
          rintro ⟨_, ⟨_, _, _, hnr, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
          · exact hnr ⟨by decide, rfl⟩
          all_goals (simp only [Prod.mk.injEq] at h; omega)
        · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
            rintro ⟨_, ⟨_, _, _, hnr, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
            · exact hnr ⟨by decide, rfl⟩
            all_goals (simp only [Prod.mk.injEq] at h; omega)
          · refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
            rintro ⟨_, ⟨_, _, _, _, hnr⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
            · exact hnr ⟨rfl, rfl⟩
            all_goals (simp only [Prod.mk.injEq] at h; omega)
  rw [hs1, hs2]
  have hd1 : Disjoint addA addB := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hp1 : p.1 ≤ 2 := by
      simp only [addA] at h1
      fin_cases a
      · simp at h1
      · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at h1; rw [h1]; omega
      · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at h1; rcases h1 with rfl | rfl <;> omega
    have hp2 : n - 3 ≤ p.1 := by
      simp only [addB] at h2
      fin_cases b
      · simp at h2
      · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at h2; rw [h2]; omega
      · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at h2; rcases h2 with rfl | rfl <;> omega
    omega
  have hd2 : Disjoint remA remB := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hp1 : p.1 ≤ 2 := by
      simp only [remA] at h1
      fin_cases a
      · simp at h1
      · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at h1; rw [h1]; omega
      · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at h1; rcases h1 with rfl | rfl <;> omega
    have hp2 : n - 3 ≤ p.1 := by
      simp only [remB] at h2
      fin_cases b
      · simp at h2
      · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at h2; rw [h2]; omega
      · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at h2; rcases h2 with rfl | rfl <;> omega
    omega
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
  have hA : addA.card = remA.card := by
    simp only [addA, remA]
    fin_cases a
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      have hne1 : (0, n) ≠ (0, n - 2) := by intro h; simp at h; omega
      have hne2 : (0, n - 1) ≠ (1, n - 3) := by intro h; simp at h
      rw [Finset.card_pair hne1, Finset.card_pair hne2]
  have hB : addB.card = remB.card := by
    simp only [addB, remB]
    fin_cases b
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      have hne1 : (n, 0) ≠ (n - 2, 0) := by intro h; simp at h; omega
      have hne2 : (n - 1, 0) ≠ (n - 3, 1) := by intro h; simp at h
      rw [Finset.card_pair hne1, Finset.card_pair hne2]
  omega

lemma card_std2_0 {n : ℕ} (hn : 11 ≤ n) (hmod : n % 3 = 2) (a b : Fin 3) :
    (std2_0 n a b).card = alphaFormula n := by
  rw [← card_colorSet_zero n]
  apply card_swap_pair
  let addA : Finset (ℕ × ℕ) :=
    if a = 0 then ∅ else if a = 1 then {(0, n)} else {(0, n), (2, n - 2)}
  let remA : Finset (ℕ × ℕ) :=
    if a = 0 then ∅ else if a = 1 then {(1, n - 1)} else {(1, n - 1), (2, n - 3)}
  let addB : Finset (ℕ × ℕ) :=
    if b = 0 then ∅ else if b = 1 then {(n, 0)} else {(n, 0), (n - 2, 2)}
  let remB : Finset (ℕ × ℕ) :=
    if b = 0 then ∅ else if b = 1 then {(n - 1, 1)} else {(n - 1, 1), (n - 3, 2)}
  have hs1 : std2_0 n a b \ colorSet n 0 = addA ∪ addB := by
    ext p
    simp only [Finset.mem_sdiff, mem_std2_0, mem_colorSet, mem_V, stdMem2_0_eq_true hn,
      Finset.mem_union, addA, addB]
    constructor
    · rintro ⟨⟨hpV, hp | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩⟩, hnc⟩
      · exact absurd ⟨hpV, hp.1⟩ hnc
      · left; fin_cases a <;> simp_all
      · left; subst ha; simp
      · right; fin_cases b <;> simp_all
      · right; subst hb; simp
    · intro h
      rcases h with hA | hB
      · fin_cases a
        · simp at hA
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at hA
          subst hA; refine ⟨⟨by omega, Or.inr (Or.inl ⟨by decide, rfl⟩)⟩, ?_⟩
          intro ⟨_, hc⟩; unfold color at hc; omega
        · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hA
          rcases hA with rfl | rfl
          · refine ⟨⟨by omega, Or.inr (Or.inl ⟨by decide, rfl⟩)⟩, ?_⟩
            intro ⟨_, hc⟩; unfold color at hc; omega
          · refine ⟨⟨by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, ?_⟩
            intro ⟨_, hc⟩; unfold color at hc; omega
      · fin_cases b
        · simp at hB
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at hB
          subst hB; refine ⟨⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))⟩, ?_⟩
          intro ⟨_, hc⟩; unfold color at hc; omega
        · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · refine ⟨⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))⟩, ?_⟩
            intro ⟨_, hc⟩; unfold color at hc; omega
          · refine ⟨⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩, ?_⟩
            intro ⟨_, hc⟩; unfold color at hc; omega
  have hs2 : colorSet n 0 \ std2_0 n a b = remA ∪ remB := by
    ext p
    simp only [Finset.mem_sdiff, mem_std2_0, mem_colorSet, mem_V, stdMem2_0_eq_true hn,
      Finset.mem_union, remA, remB]
    constructor
    · rintro ⟨⟨hpV, hpc⟩, hns⟩
      by_cases h1 : a ≠ 0 ∧ p = (1, n - 1)
      · left; rcases h1 with ⟨ha, rfl⟩; fin_cases a <;> simp_all
      · by_cases h2 : a = 2 ∧ p = (2, n - 3)
        · left; rcases h2 with ⟨rfl, rfl⟩; simp
        · by_cases h3 : b ≠ 0 ∧ p = (n - 1, 1)
          · right; rcases h3 with ⟨hb, rfl⟩; fin_cases b <;> simp_all
          · by_cases h4 : b = 2 ∧ p = (n - 3, 2)
            · right; rcases h4 with ⟨rfl, rfl⟩; simp
            · exact absurd ⟨hpV, Or.inl ⟨hpc, h1, h2, h3, h4⟩⟩ hns
    · intro h
      rcases h with hA | hB
      · fin_cases a
        · simp at hA
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at hA
          subst hA; refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
          rintro ⟨_, ⟨_, hnr, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
          · exact hnr ⟨by decide, rfl⟩
          all_goals (simp only [Prod.mk.injEq] at h; omega)
        · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hA
          rcases hA with rfl | rfl
          · refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
            rintro ⟨_, ⟨_, hnr, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
            · exact hnr ⟨by decide, rfl⟩
            all_goals (simp only [Prod.mk.injEq] at h; omega)
          · refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
            rintro ⟨_, ⟨_, _, hnr, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
            · exact hnr ⟨rfl, rfl⟩
            all_goals (simp only [Prod.mk.injEq] at h; omega)
      · fin_cases b
        · simp at hB
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at hB
          subst hB; refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
          rintro ⟨_, ⟨_, _, _, hnr, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
          · exact hnr ⟨by decide, rfl⟩
          all_goals (simp only [Prod.mk.injEq] at h; omega)
        · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
            rintro ⟨_, ⟨_, _, _, hnr, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
            · exact hnr ⟨by decide, rfl⟩
            all_goals (simp only [Prod.mk.injEq] at h; omega)
          · refine ⟨⟨by omega, by unfold color; omega⟩, ?_⟩
            rintro ⟨_, ⟨_, _, _, _, hnr⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
            · exact hnr ⟨rfl, rfl⟩
            all_goals (simp only [Prod.mk.injEq] at h; omega)
  rw [hs1, hs2]
  have hd1 : Disjoint addA addB := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hp1 : p.1 ≤ 2 := by
      simp only [addA] at h1
      fin_cases a
      · simp at h1
      · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at h1; rw [h1]; omega
      · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at h1; rcases h1 with rfl | rfl <;> omega
    have hp2 : n - 3 ≤ p.1 := by
      simp only [addB] at h2
      fin_cases b
      · simp at h2
      · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at h2; rw [h2]; omega
      · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at h2; rcases h2 with rfl | rfl <;> omega
    omega
  have hd2 : Disjoint remA remB := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hp1 : p.1 ≤ 2 := by
      simp only [remA] at h1
      fin_cases a
      · simp at h1
      · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at h1; rw [h1]; omega
      · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at h1; rcases h1 with rfl | rfl <;> omega
    have hp2 : n - 3 ≤ p.1 := by
      simp only [remB] at h2
      fin_cases b
      · simp at h2
      · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Finset.mem_singleton] at h2; rw [h2]; omega
      · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at h2; rcases h2 with rfl | rfl <;> omega
    omega
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
  have hA : addA.card = remA.card := by
    simp only [addA, remA]
    fin_cases a
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      have hne1 : (0, n) ≠ (2, n - 2) := by intro h; simp at h
      have hne2 : (1, n - 1) ≠ (2, n - 3) := by intro h; simp at h
      rw [Finset.card_pair hne1, Finset.card_pair hne2]
  have hB : addB.card = remB.card := by
    simp only [addB, remB]
    fin_cases b
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      have hne1 : (n, 0) ≠ (n - 2, 2) := by intro h; simp at h
      have hne2 : (n - 1, 1) ≠ (n - 3, 2) := by intro h; simp at h
      rw [Finset.card_pair hne1, Finset.card_pair hne2]
  omega

lemma std1_mem_indepSets {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) (c a b : Fin 3) :
    std1 n c a b ∈ indepSets n := by
  have h0 := std1_0_mem_indepSets hn hmod a b
  rw [mem_indepSets] at h0 ⊢
  refine ⟨Finset.filter_subset _ _, fun p hp q hq hadj => ?_⟩
  rw [mem_std1] at hp hq
  have hp' : (rot n)^[c.val] p ∈ std1_0 n a b :=
    mem_std1_0.mpr ⟨rot_iter_mem_V c.val hp.1, hp.2⟩
  have hq' : (rot n)^[c.val] q ∈ std1_0 n a b :=
    mem_std1_0.mpr ⟨rot_iter_mem_V c.val hq.1, hq.2⟩
  exact h0.2 _ hp' _ hq' ((rot_iter_adj c.val hp.1 hq.1).mpr hadj)

lemma std2_mem_indepSets {n : ℕ} (hn : 11 ≤ n) (hmod : n % 3 = 2) (c a b : Fin 3) :
    std2 n c a b ∈ indepSets n := by
  have h0 := std2_0_mem_indepSets hn hmod a b
  rw [mem_indepSets] at h0 ⊢
  refine ⟨Finset.filter_subset _ _, fun p hp q hq hadj => ?_⟩
  rw [mem_std2] at hp hq
  have hp' : (rot n)^[c.val] p ∈ std2_0 n a b :=
    mem_std2_0.mpr ⟨rot_iter_mem_V c.val hp.1, hp.2⟩
  have hq' : (rot n)^[c.val] q ∈ std2_0 n a b :=
    mem_std2_0.mpr ⟨rot_iter_mem_V c.val hq.1, hq.2⟩
  exact h0.2 _ hp' _ hq' ((rot_iter_adj c.val hp.1 hq.1).mpr hadj)

lemma std1_image_rot {n : ℕ} (c a b : Fin 3) :
    (std1 n c a b).image (rot n)^[c.val] = std1_0 n a b := by
  ext q
  simp only [Finset.mem_image, mem_std1, mem_std1_0, stdMem1]
  constructor
  · rintro ⟨p, ⟨hpV, hpm⟩, rfl⟩
    exact ⟨rot_iter_mem_V c.val hpV, hpm⟩
  · intro ⟨hqV, hqm⟩
    refine ⟨(rot n)^[(3 - c.val) % 3] q, ⟨rot_iter_mem_V _ hqV, ?_⟩, ?_⟩
    · have hsum : (c.val + (3 - c.val) % 3) % 3 = 0 := by omega
      rw [← Function.iterate_add_apply, rot_iter_mod3 _ hqV, hsum]
      exact hqm
    · have hsum : (c.val + (3 - c.val) % 3) % 3 = 0 := by omega
      rw [← Function.iterate_add_apply, rot_iter_mod3 _ hqV, hsum]
      rfl

lemma std2_image_rot {n : ℕ} (c a b : Fin 3) :
    (std2 n c a b).image (rot n)^[c.val] = std2_0 n a b := by
  ext q
  simp only [Finset.mem_image, mem_std2, mem_std2_0, stdMem2]
  constructor
  · rintro ⟨p, ⟨hpV, hpm⟩, rfl⟩
    exact ⟨rot_iter_mem_V c.val hpV, hpm⟩
  · intro ⟨hqV, hqm⟩
    refine ⟨(rot n)^[(3 - c.val) % 3] q, ⟨rot_iter_mem_V _ hqV, ?_⟩, ?_⟩
    · have hsum : (c.val + (3 - c.val) % 3) % 3 = 0 := by omega
      rw [← Function.iterate_add_apply, rot_iter_mod3 _ hqV, hsum]
      exact hqm
    · have hsum : (c.val + (3 - c.val) % 3) % 3 = 0 := by omega
      rw [← Function.iterate_add_apply, rot_iter_mod3 _ hqV, hsum]
      rfl

lemma card_std1 {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) (c a b : Fin 3) :
    (std1 n c a b).card = alphaFormula n := by
  have hsub : std1 n c a b ⊆ V n := Finset.filter_subset _ _
  rw [← card_rot_iter_image c.val hsub, std1_image_rot, card_std1_0 hn hmod a b]

lemma card_std2 {n : ℕ} (hn : 11 ≤ n) (hmod : n % 3 = 2) (c a b : Fin 3) :
    (std2 n c a b).card = alphaFormula n := by
  have hsub : std2 n c a b ⊆ V n := Finset.filter_subset _ _
  rw [← card_rot_iter_image c.val hsub, std2_image_rot, card_std2_0 hn hmod a b]

lemma rot_iter_interior_box {n : ℕ} (hn : 10 ≤ n) (c : Fin 3) {p : ℕ × ℕ}
    (hp1 : 2 ≤ p.1) (hp2 : 2 ≤ p.2) (hp3 : p.1 + p.2 ≤ n)
    (hp4 : p.1 < n - 3) (hp5 : p.2 < n - 3) :
    ((rot n)^[c.val] p).1 < n - 3 ∧ ((rot n)^[c.val] p).2 < n - 3 := by
  fin_cases c
  · exact ⟨hp4, hp5⟩
  · change (rot n p).1 < n - 3 ∧ (rot n p).2 < n - 3
    simp only [rot]; omega
  · change (rot n (rot n p)).1 < n - 3 ∧ (rot n (rot n p)).2 < n - 3
    simp only [rot]; omega

lemma std1_mem_of_box {n : ℕ} (hn : 10 ≤ n) (c a b : Fin 3) {p : ℕ × ℕ}
    (hp1 : 2 ≤ p.1) (hp2 : 2 ≤ p.2) (hp3 : p.1 + p.2 ≤ n)
    (hp4 : p.1 < n - 3) (hp5 : p.2 < n - 3) :
    p ∈ std1 n c a b ↔ (color p + 2 * c.val * n) % 3 = 0 := by
  have hpV : p ∈ V n := mem_V.mpr (by omega)
  have hbox := rot_iter_interior_box hn c hp1 hp2 hp3 hp4 hp5
  simp only [mem_std1, stdMem1, hpV, true_and]
  rw [stdMem1_0_interior hn a b hbox.1 hbox.2, rot_iter_color c.val hpV, decide_eq_true_eq]

lemma std2_mem_of_box {n : ℕ} (hn : 11 ≤ n) (c a b : Fin 3) {p : ℕ × ℕ}
    (hp1 : 2 ≤ p.1) (hp2 : 2 ≤ p.2) (hp3 : p.1 + p.2 ≤ n)
    (hp4 : p.1 < n - 3) (hp5 : p.2 < n - 3) :
    p ∈ std2 n c a b ↔ (color p + 2 * c.val * n) % 3 = 0 := by
  have hpV : p ∈ V n := mem_V.mpr (by omega)
  have hbox := rot_iter_interior_box (by omega) c hp1 hp2 hp3 hp4 hp5
  simp only [mem_std2, stdMem2, hpV, true_and]
  rw [stdMem2_0_interior hn a b hbox.1 hbox.2, rot_iter_color c.val hpV, decide_eq_true_eq]

lemma std1_injective {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) :
    Function.Injective (fun t : Fin 3 × Fin 3 × Fin 3 => std1 n t.1 t.2.1 t.2.2) := by
  rintro ⟨c1, a1, b1⟩ ⟨c2, a2, b2⟩ hEq
  dsimp only at hEq
  have hc : c1 = c2 := by
    have h1 := std1_mem_of_box hn c1 a1 b1 (p := (3, 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 := std1_mem_of_box hn c2 a2 b2 (p := (3, 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h3 := std1_mem_of_box hn c1 a1 b1 (p := (4, 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h4 := std1_mem_of_box hn c2 a2 b2 (p := (4, 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h5 := std1_mem_of_box hn c1 a1 b1 (p := (3, 3)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h6 := std1_mem_of_box hn c2 a2 b2 (p := (3, 3)) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hEq] at h1 h3 h5
    have eq1 : ((color (3, 2) + 2 * c1.val * n) % 3 = 0) ↔ ((color (3, 2) + 2 * c2.val * n) % 3 = 0) := h1.symm.trans h2
    have eq2 : ((color (4, 2) + 2 * c1.val * n) % 3 = 0) ↔ ((color (4, 2) + 2 * c2.val * n) % 3 = 0) := h3.symm.trans h4
    have eq3 : ((color (3, 3) + 2 * c1.val * n) % 3 = 0) ↔ ((color (3, 3) + 2 * c2.val * n) % 3 = 0) := h5.symm.trans h6
    fin_cases c1 <;> fin_cases c2 <;> simp_all [color] <;> omega
  subst hc
  have h0 : std1_0 n a1 b1 = std1_0 n a2 b2 := by
    rw [← std1_image_rot c1 a1 b1, ← std1_image_rot c1 a2 b2, hEq]
  have hA1 : ∀ a b : Fin 3, ((0, n) ∈ std1_0 n a b) ↔ a ≠ 0 := by
    intro a b
    rw [mem_std1_0, mem_V, stdMem1_0_eq_true hn]
    constructor
    · rintro ⟨_, ⟨hc, _⟩ | ⟨ha, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
      · unfold color at hc; omega
      · exact ha
      all_goals (simp only [Prod.mk.injEq] at h; omega)
    · intro ha; exact ⟨by omega, Or.inr (Or.inl ⟨ha, rfl⟩)⟩
  have hA2 : ∀ a b : Fin 3, ((0, n - 2) ∈ std1_0 n a b) ↔ a = 2 := by
    intro a b
    rw [mem_std1_0, mem_V, stdMem1_0_eq_true hn]
    constructor
    · rintro ⟨_, ⟨hc, _⟩ | ⟨_, h⟩ | ⟨ha, _⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
      · unfold color at hc; omega
      · simp only [Prod.mk.injEq] at h; omega
      · exact ha
      all_goals (simp only [Prod.mk.injEq] at h; omega)
    · intro ha; exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨ha, rfl⟩))⟩
  have hB1 : ∀ a b : Fin 3, ((n, 0) ∈ std1_0 n a b) ↔ b ≠ 0 := by
    intro a b
    rw [mem_std1_0, mem_V, stdMem1_0_eq_true hn]
    constructor
    · rintro ⟨_, ⟨hc, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hb, _⟩ | ⟨_, h⟩⟩
      · unfold color at hc; omega
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; omega
      · exact hb
      · simp only [Prod.mk.injEq] at h; omega
    · intro hb; exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, rfl⟩)))⟩
  have hB2 : ∀ a b : Fin 3, ((n - 2, 0) ∈ std1_0 n a b) ↔ b = 2 := by
    intro a b
    rw [mem_std1_0, mem_V, stdMem1_0_eq_true hn]
    constructor
    · rintro ⟨_, ⟨hc, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hb, _⟩⟩
      · unfold color at hc; omega
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; omega
      · exact hb
    · intro hb; exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, rfl⟩)))⟩
  have ha1 : a1 ≠ 0 ↔ a2 ≠ 0 := by rw [← hA1 a1 b1, ← hA1 a2 b2, h0]
  have ha2 : a1 = 2 ↔ a2 = 2 := by rw [← hA2 a1 b1, ← hA2 a2 b2, h0]
  have hb1 : b1 ≠ 0 ↔ b2 ≠ 0 := by rw [← hB1 a1 b1, ← hB1 a2 b2, h0]
  have hb2 : b1 = 2 ↔ b2 = 2 := by rw [← hB2 a1 b1, ← hB2 a2 b2, h0]
  have ha : a1 = a2 := by fin_cases a1 <;> fin_cases a2 <;> simp_all
  have hb : b1 = b2 := by fin_cases b1 <;> fin_cases b2 <;> simp_all
  subst ha; subst hb; rfl

lemma std2_injective {n : ℕ} (hn : 11 ≤ n) (hmod : n % 3 = 2) :
    Function.Injective (fun t : Fin 3 × Fin 3 × Fin 3 => std2 n t.1 t.2.1 t.2.2) := by
  rintro ⟨c1, a1, b1⟩ ⟨c2, a2, b2⟩ hEq
  dsimp only at hEq
  have hc : c1 = c2 := by
    have h1 := std2_mem_of_box hn c1 a1 b1 (p := (3, 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 := std2_mem_of_box hn c2 a2 b2 (p := (3, 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h3 := std2_mem_of_box hn c1 a1 b1 (p := (4, 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h4 := std2_mem_of_box hn c2 a2 b2 (p := (4, 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h5 := std2_mem_of_box hn c1 a1 b1 (p := (3, 3)) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h6 := std2_mem_of_box hn c2 a2 b2 (p := (3, 3)) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hEq] at h1 h3 h5
    have eq1 : ((color (3, 2) + 2 * c1.val * n) % 3 = 0) ↔ ((color (3, 2) + 2 * c2.val * n) % 3 = 0) := h1.symm.trans h2
    have eq2 : ((color (4, 2) + 2 * c1.val * n) % 3 = 0) ↔ ((color (4, 2) + 2 * c2.val * n) % 3 = 0) := h3.symm.trans h4
    have eq3 : ((color (3, 3) + 2 * c1.val * n) % 3 = 0) ↔ ((color (3, 3) + 2 * c2.val * n) % 3 = 0) := h5.symm.trans h6
    fin_cases c1 <;> fin_cases c2 <;> simp_all [color] <;> omega
  subst hc
  have h0 : std2_0 n a1 b1 = std2_0 n a2 b2 := by
    rw [← std2_image_rot c1 a1 b1, ← std2_image_rot c1 a2 b2, hEq]
  have hA1 : ∀ a b : Fin 3, ((0, n) ∈ std2_0 n a b) ↔ a ≠ 0 := by
    intro a b
    rw [mem_std2_0, mem_V, stdMem2_0_eq_true hn]
    constructor
    · rintro ⟨_, ⟨hc, _⟩ | ⟨ha, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
      · unfold color at hc; omega
      · exact ha
      all_goals (simp only [Prod.mk.injEq] at h; omega)
    · intro ha; exact ⟨by omega, Or.inr (Or.inl ⟨ha, rfl⟩)⟩
  have hA2 : ∀ a b : Fin 3, ((2, n - 2) ∈ std2_0 n a b) ↔ a = 2 := by
    intro a b
    rw [mem_std2_0, mem_V, stdMem2_0_eq_true hn]
    constructor
    · rintro ⟨_, ⟨hc, _⟩ | ⟨_, h⟩ | ⟨ha, _⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
      · unfold color at hc; omega
      · simp only [Prod.mk.injEq] at h; omega
      · exact ha
      all_goals (simp only [Prod.mk.injEq] at h; omega)
    · intro ha; exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨ha, rfl⟩))⟩
  have hB1 : ∀ a b : Fin 3, ((n, 0) ∈ std2_0 n a b) ↔ b ≠ 0 := by
    intro a b
    rw [mem_std2_0, mem_V, stdMem2_0_eq_true hn]
    constructor
    · rintro ⟨_, ⟨hc, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hb, _⟩ | ⟨_, h⟩⟩
      · unfold color at hc; omega
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; omega
      · exact hb
      · simp only [Prod.mk.injEq] at h; omega
    · intro hb; exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, rfl⟩)))⟩
  have hB2 : ∀ a b : Fin 3, ((n - 2, 2) ∈ std2_0 n a b) ↔ b = 2 := by
    intro a b
    rw [mem_std2_0, mem_V, stdMem2_0_eq_true hn]
    constructor
    · rintro ⟨_, ⟨hc, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hb, _⟩⟩
      · unfold color at hc; omega
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; omega
      · exact hb
    · intro hb; exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, rfl⟩)))⟩
  have ha1 : a1 ≠ 0 ↔ a2 ≠ 0 := by rw [← hA1 a1 b1, ← hA1 a2 b2, h0]
  have ha2 : a1 = 2 ↔ a2 = 2 := by rw [← hA2 a1 b1, ← hA2 a2 b2, h0]
  have hb1 : b1 ≠ 0 ↔ b2 ≠ 0 := by rw [← hB1 a1 b1, ← hB1 a2 b2, h0]
  have hb2 : b1 = 2 ↔ b2 = 2 := by rw [← hB2 a1 b1, ← hB2 a2 b2, h0]
  have ha : a1 = a2 := by fin_cases a1 <;> fin_cases a2 <;> simp_all
  have hb : b1 = b2 := by fin_cases b1 <;> fin_cases b2 <;> simp_all
  subst ha; subst hb; rfl

/-! ## Section 5: Inductive classification for all n >= 9 and main theorem -/

theorem classify_mod0 :
    ∀ n : ℕ, 9 ≤ n → n % 3 = 0 →
      ∀ S ∈ indepSets n, S.card = alpha n → S = colorSet n 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hmod S hS hcard
    by_cases h12 : n < 12
    · have hn9 : n = 9 := by omega
      subst hn9
      exact classify_9 hS hcard
    · have ⟨hA, hB, hC⟩ := max_indep_subABC hn hS hcard
      have hSA := ih (n - 3) (by omega) (by omega) (by omega) (subA n S) (subA_mem_indepSets hS) hA
      have hSB := ih (n - 3) (by omega) (by omega) (by omega) (subB n S) (subB_mem_indepSets hS) hB
      have hSC := ih (n - 3) (by omega) (by omega) (by omega) (subC n S) (subC_mem_indepSets hS) hC
      have hSsub := (mem_indepSets.mp hS).1
      ext p
      rw [mem_colorSet, mem_V]
      constructor
      · intro hpS
        have hpV := mem_V.mp (hSsub hpS)
        refine ⟨hpV, ?_⟩
        by_cases h1 : p.1 + p.2 ≤ n - 3
        · have : p ∈ subA n S := mem_subA.mpr ⟨hpS, h1⟩
          rw [hSA, mem_colorSet] at this; exact this.2
        · by_cases h2 : 3 ≤ p.1
          · have : (p.1 - 3, p.2) ∈ subB n S := by
              rw [mem_subB]; convert hpS using 1; ext <;> simp <;> omega
            rw [hSB, mem_colorSet] at this
            have hc := this.2
            unfold color at hc ⊢; simp only at hc; omega
          · have h3 : 3 ≤ p.2 := by omega
            have : (p.1, p.2 - 3) ∈ subC n S := by
              rw [mem_subC]; convert hpS using 1; ext <;> simp <;> omega
            rw [hSC, mem_colorSet] at this
            have hc := this.2
            unfold color at hc ⊢; simp only at hc; omega
      · intro ⟨hpV, hpc⟩
        by_cases h1 : p.1 + p.2 ≤ n - 3
        · have : p ∈ subA n S := by
            rw [hSA, mem_colorSet]; exact ⟨mem_V.mpr h1, hpc⟩
          exact (mem_subA.mp this).1
        · by_cases h2 : 3 ≤ p.1
          · have : (p.1 - 3, p.2) ∈ subB n S := by
              rw [hSB, mem_colorSet]
              refine ⟨mem_V.mpr (by simp; omega), ?_⟩
              unfold color at hpc ⊢; simp only; omega
            rw [mem_subB] at this
            convert this using 1; ext <;> simp <;> omega
          · have h3 : 3 ≤ p.2 := by omega
            have : (p.1, p.2 - 3) ∈ subC n S := by
              rw [hSC, mem_colorSet]
              refine ⟨mem_V.mpr (by simp; omega), ?_⟩
              unfold color at hpc ⊢; simp only; omega
            rw [mem_subC] at this
            convert this using 1; ext <;> simp <;> omega

lemma stdMem1_0_shiftB {n : ℕ} (hn : 13 ≤ n) (a a' b : Fin 3) {p : ℕ × ℕ}
    (hpV : p ∈ V n) (hi : n - 3 ≤ p.1) :
    stdMem1_0 n a b p = stdMem1_0 (n - 3) a' b (p.1 - 3, p.2) := by
  have hpv := mem_V.mp hpV
  rw [Bool.eq_iff_iff, stdMem1_0_eq_true (by omega), stdMem1_0_eq_true (by omega)]
  have hcol : color (p.1 - 3, p.2) = color p := by unfold color; simp only; omega
  rw [hcol]
  constructor
  · rintro (⟨hc, _, _, hnr3, hnr4⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩)
    · refine Or.inl ⟨hc, ?_, ?_, ?_, ?_⟩
      · rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega
      · rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega
      · rintro ⟨hb, h⟩; apply hnr3; exact ⟨hb, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
      · rintro ⟨hb, h⟩; apply hnr4; exact ⟨hb, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
    · simp only at hi; omega
    · simp only at hi; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, by ext <;> simp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, by ext <;> simp <;> omega⟩)))
  · rintro (⟨hc, _, _, hnr3, hnr4⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩)
    · refine Or.inl ⟨hc, ?_, ?_, ?_, ?_⟩
      · rintro ⟨_, rfl⟩; simp only at hi; omega
      · rintro ⟨_, rfl⟩; simp only at hi; omega
      · rintro ⟨hb, rfl⟩; apply hnr3; exact ⟨hb, by ext <;> simp <;> omega⟩
      · rintro ⟨hb, rfl⟩; apply hnr4; exact ⟨hb, by ext <;> simp <;> omega⟩
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩)))

lemma stdMem1_0_shiftC {n : ℕ} (hn : 13 ≤ n) (a b b' : Fin 3) {p : ℕ × ℕ}
    (hpV : p ∈ V n) (hj : n - 3 ≤ p.2) :
    stdMem1_0 n a b p = stdMem1_0 (n - 3) a b' (p.1, p.2 - 3) := by
  have hpv := mem_V.mp hpV
  rw [Bool.eq_iff_iff, stdMem1_0_eq_true (by omega), stdMem1_0_eq_true (by omega)]
  have hcol : color (p.1, p.2 - 3) = color p := by unfold color; simp only; omega
  rw [hcol]
  constructor
  · rintro (⟨hc, hnr1, hnr2, _, _⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)
    · refine Or.inl ⟨hc, ?_, ?_, ?_, ?_⟩
      · rintro ⟨ha, h⟩; apply hnr1; exact ⟨ha, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
      · rintro ⟨ha, h⟩; apply hnr2; exact ⟨ha, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
      · rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega
      · rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega
    · exact Or.inr (Or.inl ⟨ha, by ext <;> simp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, by ext <;> simp <;> omega⟩))
    · simp only at hj; omega
    · simp only at hj; omega
  · rintro (⟨hc, hnr1, hnr2, _, _⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · refine Or.inl ⟨hc, ?_, ?_, ?_, ?_⟩
      · rintro ⟨ha, rfl⟩; apply hnr1; exact ⟨ha, by ext <;> simp <;> omega⟩
      · rintro ⟨ha, rfl⟩; apply hnr2; exact ⟨ha, by ext <;> simp <;> omega⟩
      · rintro ⟨_, rfl⟩; simp only at hj; omega
      · rintro ⟨_, rfl⟩; simp only at hj; omega
    · exact Or.inr (Or.inl ⟨ha, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩))
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; omega

lemma stdMem2_0_shiftB {n : ℕ} (hn : 14 ≤ n) (a a' b : Fin 3) {p : ℕ × ℕ}
    (hpV : p ∈ V n) (hi : n - 3 ≤ p.1) :
    stdMem2_0 n a b p = stdMem2_0 (n - 3) a' b (p.1 - 3, p.2) := by
  have hpv := mem_V.mp hpV
  rw [Bool.eq_iff_iff, stdMem2_0_eq_true (by omega), stdMem2_0_eq_true (by omega)]
  have hcol : color (p.1 - 3, p.2) = color p := by unfold color; simp only; omega
  rw [hcol]
  constructor
  · rintro (⟨hc, _, _, hnr3, hnr4⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩)
    · refine Or.inl ⟨hc, ?_, ?_, ?_, ?_⟩
      · rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega
      · rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega
      · rintro ⟨hb, h⟩; apply hnr3; exact ⟨hb, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
      · rintro ⟨hb, h⟩; apply hnr4; exact ⟨hb, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
    · simp only at hi; omega
    · simp only at hi; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, by ext <;> simp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, by ext <;> simp <;> omega⟩)))
  · rintro (⟨hc, _, _, hnr3, hnr4⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩)
    · refine Or.inl ⟨hc, ?_, ?_, ?_, ?_⟩
      · rintro ⟨_, rfl⟩; simp only at hi; omega
      · rintro ⟨_, rfl⟩; simp only at hi; omega
      · rintro ⟨hb, rfl⟩; apply hnr3; exact ⟨hb, by ext <;> simp <;> omega⟩
      · rintro ⟨hb, rfl⟩; apply hnr4; exact ⟨hb, by ext <;> simp <;> omega⟩
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩)))

lemma stdMem2_0_shiftC {n : ℕ} (hn : 14 ≤ n) (a b b' : Fin 3) {p : ℕ × ℕ}
    (hpV : p ∈ V n) (hj : n - 3 ≤ p.2) :
    stdMem2_0 n a b p = stdMem2_0 (n - 3) a b' (p.1, p.2 - 3) := by
  have hpv := mem_V.mp hpV
  rw [Bool.eq_iff_iff, stdMem2_0_eq_true (by omega), stdMem2_0_eq_true (by omega)]
  have hcol : color (p.1, p.2 - 3) = color p := by unfold color; simp only; omega
  rw [hcol]
  constructor
  · rintro (⟨hc, hnr1, hnr2, _, _⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)
    · refine Or.inl ⟨hc, ?_, ?_, ?_, ?_⟩
      · rintro ⟨ha, h⟩; apply hnr1; exact ⟨ha, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
      · rintro ⟨ha, h⟩; apply hnr2; exact ⟨ha, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩
      · rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega
      · rintro ⟨_, h⟩; simp only [Prod.mk.injEq] at h; omega
    · exact Or.inr (Or.inl ⟨ha, by ext <;> simp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, by ext <;> simp <;> omega⟩))
    · simp only at hj; omega
    · simp only at hj; omega
  · rintro (⟨hc, hnr1, hnr2, _, _⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · refine Or.inl ⟨hc, ?_, ?_, ?_, ?_⟩
      · rintro ⟨ha, rfl⟩; apply hnr1; exact ⟨ha, by ext <;> simp <;> omega⟩
      · rintro ⟨ha, rfl⟩; apply hnr2; exact ⟨ha, by ext <;> simp <;> omega⟩
      · rintro ⟨_, rfl⟩; simp only at hj; omega
      · rintro ⟨_, rfl⟩; simp only at hj; omega
    · exact Or.inr (Or.inl ⟨ha, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, by simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega⟩))
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; omega

lemma glue_std1_0 {n : ℕ} (hn13 : 13 ≤ n) {S' : Finset (ℕ × ℕ)} (hS'sub : S' ⊆ V n)
    {aA' bA' aB' bB' aC' bC' : Fin 3}
    (hSA' : subA n S' = std1 (n - 3) 0 aA' bA')
    (hSB' : subB n S' = std1 (n - 3) 0 aB' bB')
    (hSC' : subC n S' = std1 (n - 3) 0 aC' bC') :
    S' = std1_0 n aC' bB' := by
  ext p
  rw [mem_std1_0]
  constructor
  · intro hpS'
    have hpV := hS'sub hpS'
    have hpv := mem_V.mp hpV
    refine ⟨hpV, ?_⟩
    by_cases hi : n - 3 ≤ p.1
    · rw [stdMem1_0_shiftB hn13 aC' aB' bB' hpV hi]
      have : (p.1 - 3, p.2) ∈ subB n S' := by
        rw [mem_subB]; convert hpS' using 1; ext <;> simp <;> omega
      rw [hSB', mem_std1] at this
      simpa [stdMem1] using this.2
    · by_cases hj : n - 3 ≤ p.2
      · rw [stdMem1_0_shiftC hn13 aC' bB' bC' hpV hj]
        have : (p.1, p.2 - 3) ∈ subC n S' := by
          rw [mem_subC]; convert hpS' using 1; ext <;> simp <;> omega
        rw [hSC', mem_std1] at this
        simpa [stdMem1] using this.2
      · rw [stdMem1_0_interior (by omega) aC' bB' (by omega) (by omega), decide_eq_true_eq]
        by_cases h1 : p.1 + p.2 ≤ n - 3 ∧ p.1 < n - 6 ∧ p.2 < n - 6
        · have : p ∈ subA n S' := mem_subA.mpr ⟨hpS', h1.1⟩
          rw [hSA', mem_std1] at this
          have hm := this.2
          simp only [stdMem1, Fin.val_zero, Function.iterate_zero_apply] at hm
          rw [stdMem1_0_interior (by omega) aA' bA' (by omega) (by omega), decide_eq_true_eq] at hm
          exact hm
        · by_cases h2 : 3 ≤ p.1 ∧ p.2 < n - 6
          · have : (p.1 - 3, p.2) ∈ subB n S' := by
              rw [mem_subB]; convert hpS' using 1; ext <;> simp <;> omega
            rw [hSB', mem_std1] at this
            have hm := this.2
            simp only [stdMem1, Fin.val_zero, Function.iterate_zero_apply] at hm
            rw [stdMem1_0_interior (by omega) aB' bB' (by simp; omega) (by simp; omega), decide_eq_true_eq] at hm
            unfold color at hm ⊢; simp only at hm; omega
          · have h3 : 3 ≤ p.2 ∧ p.1 < n - 6 := by omega
            have : (p.1, p.2 - 3) ∈ subC n S' := by
              rw [mem_subC]; convert hpS' using 1; ext <;> simp <;> omega
            rw [hSC', mem_std1] at this
            have hm := this.2
            simp only [stdMem1, Fin.val_zero, Function.iterate_zero_apply] at hm
            rw [stdMem1_0_interior (by omega) aC' bC' (by simp; omega) (by simp; omega), decide_eq_true_eq] at hm
            unfold color at hm ⊢; simp only at hm; omega
  · intro ⟨hpV, hpm⟩
    have hpv := mem_V.mp hpV
    by_cases hi : n - 3 ≤ p.1
    · rw [stdMem1_0_shiftB hn13 aC' aB' bB' hpV hi] at hpm
      have : (p.1 - 3, p.2) ∈ subB n S' := by
        rw [hSB', mem_std1]
        exact ⟨mem_V.mpr (by simp; omega), by simpa [stdMem1] using hpm⟩
      rw [mem_subB] at this
      convert this using 1; ext <;> simp <;> omega
    · by_cases hj : n - 3 ≤ p.2
      · rw [stdMem1_0_shiftC hn13 aC' bB' bC' hpV hj] at hpm
        have : (p.1, p.2 - 3) ∈ subC n S' := by
          rw [hSC', mem_std1]
          exact ⟨mem_V.mpr (by simp; omega), by simpa [stdMem1] using hpm⟩
        rw [mem_subC] at this
        convert this using 1; ext <;> simp <;> omega
      · rw [stdMem1_0_interior (by omega) aC' bB' (by omega) (by omega), decide_eq_true_eq] at hpm
        by_cases h1 : p.1 + p.2 ≤ n - 3 ∧ p.1 < n - 6 ∧ p.2 < n - 6
        · have : p ∈ subA n S' := by
            rw [hSA', mem_std1]
            refine ⟨mem_V.mpr h1.1, ?_⟩
            simp only [stdMem1, Fin.val_zero, Function.iterate_zero_apply]
            rw [stdMem1_0_interior (by omega) aA' bA' (by omega) (by omega), decide_eq_true_eq]
            exact hpm
          exact (mem_subA.mp this).1
        · by_cases h2 : 3 ≤ p.1 ∧ p.2 < n - 6
          · have : (p.1 - 3, p.2) ∈ subB n S' := by
              rw [hSB', mem_std1]
              refine ⟨mem_V.mpr (by simp; omega), ?_⟩
              simp only [stdMem1, Fin.val_zero, Function.iterate_zero_apply]
              rw [stdMem1_0_interior (by omega) aB' bB' (by simp; omega) (by simp; omega), decide_eq_true_eq]
              unfold color at hpm ⊢; simp only; omega
            rw [mem_subB] at this
            convert this using 1; ext <;> simp <;> omega
          · have h3 : 3 ≤ p.2 ∧ p.1 < n - 6 := by omega
            have : (p.1, p.2 - 3) ∈ subC n S' := by
              rw [hSC', mem_std1]
              refine ⟨mem_V.mpr (by simp; omega), ?_⟩
              simp only [stdMem1, Fin.val_zero, Function.iterate_zero_apply]
              rw [stdMem1_0_interior (by omega) aC' bC' (by simp; omega) (by simp; omega), decide_eq_true_eq]
              unfold color at hpm ⊢; simp only; omega
            rw [mem_subC] at this
            convert this using 1; ext <;> simp <;> omega

lemma glue_std2_0 {n : ℕ} (hn14 : 14 ≤ n) {S' : Finset (ℕ × ℕ)} (hS'sub : S' ⊆ V n)
    {aA' bA' aB' bB' aC' bC' : Fin 3}
    (hSA' : subA n S' = std2 (n - 3) 0 aA' bA')
    (hSB' : subB n S' = std2 (n - 3) 0 aB' bB')
    (hSC' : subC n S' = std2 (n - 3) 0 aC' bC') :
    S' = std2_0 n aC' bB' := by
  ext p
  rw [mem_std2_0]
  constructor
  · intro hpS'
    have hpV := hS'sub hpS'
    have hpv := mem_V.mp hpV
    refine ⟨hpV, ?_⟩
    by_cases hi : n - 3 ≤ p.1
    · rw [stdMem2_0_shiftB hn14 aC' aB' bB' hpV hi]
      have : (p.1 - 3, p.2) ∈ subB n S' := by
        rw [mem_subB]; convert hpS' using 1; ext <;> simp <;> omega
      rw [hSB', mem_std2] at this
      simpa [stdMem2] using this.2
    · by_cases hj : n - 3 ≤ p.2
      · rw [stdMem2_0_shiftC hn14 aC' bB' bC' hpV hj]
        have : (p.1, p.2 - 3) ∈ subC n S' := by
          rw [mem_subC]; convert hpS' using 1; ext <;> simp <;> omega
        rw [hSC', mem_std2] at this
        simpa [stdMem2] using this.2
      · rw [stdMem2_0_interior (by omega) aC' bB' (by omega) (by omega), decide_eq_true_eq]
        by_cases h1 : p.1 + p.2 ≤ n - 3 ∧ p.1 < n - 6 ∧ p.2 < n - 6
        · have : p ∈ subA n S' := mem_subA.mpr ⟨hpS', h1.1⟩
          rw [hSA', mem_std2] at this
          have hm := this.2
          simp only [stdMem2, Fin.val_zero, Function.iterate_zero_apply] at hm
          rw [stdMem2_0_interior (by omega) aA' bA' (by omega) (by omega), decide_eq_true_eq] at hm
          exact hm
        · by_cases h2 : 3 ≤ p.1 ∧ p.2 < n - 6
          · have : (p.1 - 3, p.2) ∈ subB n S' := by
              rw [mem_subB]; convert hpS' using 1; ext <;> simp <;> omega
            rw [hSB', mem_std2] at this
            have hm := this.2
            simp only [stdMem2, Fin.val_zero, Function.iterate_zero_apply] at hm
            rw [stdMem2_0_interior (by omega) aB' bB' (by simp; omega) (by simp; omega), decide_eq_true_eq] at hm
            unfold color at hm ⊢; simp only at hm; omega
          · have h3 : 3 ≤ p.2 ∧ p.1 < n - 6 := by omega
            have : (p.1, p.2 - 3) ∈ subC n S' := by
              rw [mem_subC]; convert hpS' using 1; ext <;> simp <;> omega
            rw [hSC', mem_std2] at this
            have hm := this.2
            simp only [stdMem2, Fin.val_zero, Function.iterate_zero_apply] at hm
            rw [stdMem2_0_interior (by omega) aC' bC' (by simp; omega) (by simp; omega), decide_eq_true_eq] at hm
            unfold color at hm ⊢; simp only at hm; omega
  · intro ⟨hpV, hpm⟩
    have hpv := mem_V.mp hpV
    by_cases hi : n - 3 ≤ p.1
    · rw [stdMem2_0_shiftB hn14 aC' aB' bB' hpV hi] at hpm
      have : (p.1 - 3, p.2) ∈ subB n S' := by
        rw [hSB', mem_std2]
        exact ⟨mem_V.mpr (by simp; omega), by simpa [stdMem2] using hpm⟩
      rw [mem_subB] at this
      convert this using 1; ext <;> simp <;> omega
    · by_cases hj : n - 3 ≤ p.2
      · rw [stdMem2_0_shiftC hn14 aC' bB' bC' hpV hj] at hpm
        have : (p.1, p.2 - 3) ∈ subC n S' := by
          rw [hSC', mem_std2]
          exact ⟨mem_V.mpr (by simp; omega), by simpa [stdMem2] using hpm⟩
        rw [mem_subC] at this
        convert this using 1; ext <;> simp <;> omega
      · rw [stdMem2_0_interior (by omega) aC' bB' (by omega) (by omega), decide_eq_true_eq] at hpm
        by_cases h1 : p.1 + p.2 ≤ n - 3 ∧ p.1 < n - 6 ∧ p.2 < n - 6
        · have : p ∈ subA n S' := by
            rw [hSA', mem_std2]
            refine ⟨mem_V.mpr h1.1, ?_⟩
            simp only [stdMem2, Fin.val_zero, Function.iterate_zero_apply]
            rw [stdMem2_0_interior (by omega) aA' bA' (by omega) (by omega), decide_eq_true_eq]
            exact hpm
          exact (mem_subA.mp this).1
        · by_cases h2 : 3 ≤ p.1 ∧ p.2 < n - 6
          · have : (p.1 - 3, p.2) ∈ subB n S' := by
              rw [hSB', mem_std2]
              refine ⟨mem_V.mpr (by simp; omega), ?_⟩
              simp only [stdMem2, Fin.val_zero, Function.iterate_zero_apply]
              rw [stdMem2_0_interior (by omega) aB' bB' (by simp; omega) (by simp; omega), decide_eq_true_eq]
              unfold color at hpm ⊢; simp only; omega
            rw [mem_subB] at this
            convert this using 1; ext <;> simp <;> omega
          · have h3 : 3 ≤ p.2 ∧ p.1 < n - 6 := by omega
            have : (p.1, p.2 - 3) ∈ subC n S' := by
              rw [hSC', mem_std2]
              refine ⟨mem_V.mpr (by simp; omega), ?_⟩
              simp only [stdMem2, Fin.val_zero, Function.iterate_zero_apply]
              rw [stdMem2_0_interior (by omega) aC' bC' (by simp; omega) (by simp; omega), decide_eq_true_eq]
              unfold color at hpm ⊢; simp only; omega
            rw [mem_subC] at this
            convert this using 1; ext <;> simp <;> omega

lemma unrotate_std1 {n : ℕ} {S : Finset (ℕ × ℕ)} (hSsub : S ⊆ V n) (c a b : Fin 3)
    (h : S.image (rot n)^[c.val] = std1_0 n a b) : S = std1 n c a b := by
  ext p
  rw [mem_std1]
  constructor
  · intro hpS
    have hpV := hSsub hpS
    refine ⟨hpV, ?_⟩
    have hmem : (rot n)^[c.val] p ∈ S.image (rot n)^[c.val] := Finset.mem_image.mpr ⟨p, hpS, rfl⟩
    rw [h, mem_std1_0] at hmem
    exact hmem.2
  · intro ⟨hpV, hpm⟩
    have hmem : (rot n)^[c.val] p ∈ S.image (rot n)^[c.val] := by
      rw [h, mem_std1_0]
      exact ⟨rot_iter_mem_V c.val hpV, hpm⟩
    rcases Finset.mem_image.mp hmem with ⟨q, hqS, hqp⟩
    have hqV := hSsub hqS
    have hEq : q = p := by
      have := congrArg (rot n)^[(3 - c.val) % 3] hqp
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        rot_iter_mod3 _ hqV, rot_iter_mod3 _ hpV] at this
      have h0 : ((3 - c.val) % 3 + c.val) % 3 = 0 := by omega
      rw [h0] at this
      exact this
    rw [← hEq]; exact hqS

lemma unrotate_std2 {n : ℕ} {S : Finset (ℕ × ℕ)} (hSsub : S ⊆ V n) (c a b : Fin 3)
    (h : S.image (rot n)^[c.val] = std2_0 n a b) : S = std2 n c a b := by
  ext p
  rw [mem_std2]
  constructor
  · intro hpS
    have hpV := hSsub hpS
    refine ⟨hpV, ?_⟩
    have hmem : (rot n)^[c.val] p ∈ S.image (rot n)^[c.val] := Finset.mem_image.mpr ⟨p, hpS, rfl⟩
    rw [h, mem_std2_0] at hmem
    exact hmem.2
  · intro ⟨hpV, hpm⟩
    have hmem : (rot n)^[c.val] p ∈ S.image (rot n)^[c.val] := by
      rw [h, mem_std2_0]
      exact ⟨rot_iter_mem_V c.val hpV, hpm⟩
    rcases Finset.mem_image.mp hmem with ⟨q, hqS, hqp⟩
    have hqV := hSsub hqS
    have hEq : q = p := by
      have := congrArg (rot n)^[(3 - c.val) % 3] hqp
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        rot_iter_mod3 _ hqV, rot_iter_mod3 _ hpV] at this
      have h0 : ((3 - c.val) % 3 + c.val) % 3 = 0 := by omega
      rw [h0] at this
      exact this
    rw [← hEq]; exact hqS

theorem classify_mod1 :
    ∀ n : ℕ, 10 ≤ n → n % 3 = 1 →
      ∀ S ∈ indepSets n, S.card = alpha n → ∃ c a b : Fin 3, S = std1 n c a b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hmod S hS hcard
    by_cases h13 : n < 13
    · have hn10 : n = 10 := by omega
      subst hn10
      exact classify_10 hS hcard
    · have hn13 : 13 ≤ n := by omega
      -- Helper: any max indep set of V n has all three subA, subB, subC sharing the same dominant color
      have hsameColor : ∀ T ∈ indepSets n, T.card = alpha n →
          ∃ c aA bA aB bB aC bC : Fin 3,
            subA n T = std1 (n - 3) c aA bA ∧
            subB n T = std1 (n - 3) c aB bB ∧
            subC n T = std1 (n - 3) c aC bC := by
        intro T hT hTcard
        have ⟨hA, hB, hC⟩ := max_indep_subABC (by omega) hT hTcard
        obtain ⟨cA, aA, bA, hSA⟩ := ih (n - 3) (by omega) (by omega) (by omega) _ (subA_mem_indepSets hT) hA
        obtain ⟨cB, aB, bB, hSB⟩ := ih (n - 3) (by omega) (by omega) (by omega) _ (subB_mem_indepSets hT) hB
        obtain ⟨cC, aC, bC, hSC⟩ := ih (n - 3) (by omega) (by omega) (by omega) _ (subC_mem_indepSets hT) hC
        have hcAB : cA = cB := by
          have htri : ∀ p : ℕ × ℕ, (p = (5, 2) ∨ p = (6, 2) ∨ p = (5, 3)) →
              ((color p + 2 * cA.val * (n - 3)) % 3 = 0 ↔
               (color p + 2 * cB.val * (n - 3)) % 3 = 0) := by
            intro p hp
            have h1 : p ∈ subA n T ↔ (color p + 2 * cA.val * (n - 3)) % 3 = 0 := by
              rw [hSA]
              rcases hp with rfl | rfl | rfl <;>
                exact std1_mem_of_box (by omega) cA aA bA (by omega) (by omega) (by omega) (by omega) (by omega)
            have h2 : (p.1 - 3, p.2) ∈ subB n T ↔ (color (p.1 - 3, p.2) + 2 * cB.val * (n - 3)) % 3 = 0 := by
              rw [hSB]
              rcases hp with rfl | rfl | rfl <;>
                exact std1_mem_of_box (by omega) cB aB bB (by omega) (by omega) (by omega) (by omega) (by omega)
            have hcol : color (p.1 - 3, p.2) = color p := by
              rcases hp with rfl | rfl | rfl <;> decide
            have hmem : p ∈ subA n T ↔ (p.1 - 3, p.2) ∈ subB n T := by
              simp only [mem_subA, mem_subB]
              rcases hp with rfl | rfl | rfl <;> simp <;> omega
            rw [hcol] at h2
            exact h1.symm.trans (hmem.trans h2)
          have e1 := htri (5, 2) (Or.inl rfl)
          have e2 := htri (6, 2) (Or.inr (Or.inl rfl))
          have e3 := htri (5, 3) (Or.inr (Or.inr rfl))
          fin_cases cA <;> fin_cases cB <;> simp_all [color] <;> omega
        have hcAC : cA = cC := by
          have htri : ∀ p : ℕ × ℕ, (p = (2, 5) ∨ p = (2, 6) ∨ p = (3, 5)) →
              ((color p + 2 * cA.val * (n - 3)) % 3 = 0 ↔
               (color p + 2 * cC.val * (n - 3)) % 3 = 0) := by
            intro p hp
            have h1 : p ∈ subA n T ↔ (color p + 2 * cA.val * (n - 3)) % 3 = 0 := by
              rw [hSA]
              rcases hp with rfl | rfl | rfl <;>
                exact std1_mem_of_box (by omega) cA aA bA (by omega) (by omega) (by omega) (by omega) (by omega)
            have h2 : (p.1, p.2 - 3) ∈ subC n T ↔ (color (p.1, p.2 - 3) + 2 * cC.val * (n - 3)) % 3 = 0 := by
              rw [hSC]
              rcases hp with rfl | rfl | rfl <;>
                exact std1_mem_of_box (by omega) cC aC bC (by omega) (by omega) (by omega) (by omega) (by omega)
            have hcol : color (p.1, p.2 - 3) = color p := by
              rcases hp with rfl | rfl | rfl <;> decide
            have hmem : p ∈ subA n T ↔ (p.1, p.2 - 3) ∈ subC n T := by
              simp only [mem_subA, mem_subC]
              rcases hp with rfl | rfl | rfl <;> simp <;> omega
            rw [hcol] at h2
            exact h1.symm.trans (hmem.trans h2)
          have e1 := htri (2, 5) (Or.inl rfl)
          have e2 := htri (2, 6) (Or.inr (Or.inl rfl))
          have e3 := htri (3, 5) (Or.inr (Or.inr rfl))
          fin_cases cA <;> fin_cases cC <;> simp_all [color] <;> omega
        subst hcAB; subst hcAC
        exact ⟨cA, aA, bA, aB, bB, aC, bC, hSA, hSB, hSC⟩
      -- Get c for S, then rotate S by (rot n)^[c.val] to get S' with dominant color 0
      obtain ⟨c, aA, bA, aB, bB, aC, bC, hSA, hSB, hSC⟩ := hsameColor S hS hcard
      let S' := S.image (rot n)^[c.val]
      have hS' : S' ∈ indepSets n := rot_iter_image_indepSets c.val hS
      have hS'card : S'.card = alpha n := by
        rw [card_rot_iter_image c.val (mem_indepSets.mp hS).1, hcard]
      obtain ⟨c', aA', bA', aB', bB', aC', bC', hSA', hSB', hSC'⟩ := hsameColor S' hS' hS'card
      -- Verify c' = 0 using the 3-vertex interior triangle {(3, 2), (4, 2), (3, 3)}
      have hc'0 : c' = 0 := by
        have hboxA : ∀ q : ℕ × ℕ, (q = (3, 2) ∨ q = (4, 2) ∨ q = (3, 3)) →
            ((color q + 2 * c'.val * (n - 3)) % 3 = 0 ↔ color q = 0) := by
          intro q hq
          have hqV : q ∈ V n := by rcases hq with rfl | rfl | rfl <;> rw [mem_V] <;> omega
          have h1 : q ∈ S' ↔ (color q + 2 * c'.val * (n - 3)) % 3 = 0 := by
            have hqA : q ∈ subA n S' ↔ q ∈ S' := by
              rw [mem_subA]; rcases hq with rfl | rfl | rfl <;> simp <;> omega
            rw [← hqA, hSA']
            rcases hq with rfl | rfl | rfl <;>
              exact std1_mem_of_box (by omega) c' aA' bA' (by omega) (by omega) (by omega) (by omega) (by omega)
          -- p = (rot n)^[(3 - c.val) % 3] q satisfies (rot n)^[c.val] p = q
          let p := (rot n)^[(3 - c.val) % 3] q
          have hpV : p ∈ V n := rot_iter_mem_V _ hqV
          have hrotp : (rot n)^[c.val] p = q := by
            change (rot n)^[c.val] ((rot n)^[(3 - c.val) % 3] q) = q
            rw [← Function.iterate_add_apply, rot_iter_mod3 _ hqV]
            have : (c.val + (3 - c.val) % 3) % 3 = 0 := by omega
            rw [this]; rfl
          have hpS : q ∈ S' ↔ p ∈ S := by
            simp only [S', Finset.mem_image]
            constructor
            · rintro ⟨x, hxS, hxq⟩
              have hxV := (mem_indepSets.mp hS).1 hxS
              have hxp : x = p := by
                have := congrArg (rot n)^[(3 - c.val) % 3] hxq
                rw [← Function.iterate_add_apply, rot_iter_mod3 _ hxV] at this
                have h0 : ((3 - c.val) % 3 + c.val) % 3 = 0 := by omega
                rw [h0] at this
                exact this
              rw [← hxp]; exact hxS
            · intro hpS
              exact ⟨p, hpS, hrotp⟩
          have hpCol : p ∈ S ↔ (color p + 2 * c.val * (n - 3)) % 3 = 0 := by
            have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
            rcases hc_cases with rfl | rfl | rfl
            · have hpq : p = q := rfl
              rw [hpq]
              have hqA : q ∈ subA n S ↔ q ∈ S := by
                rw [mem_subA]; rcases hq with rfl | rfl | rfl <;> simp <;> omega
              rw [← hqA, hSA]
              rcases hq with rfl | rfl | rfl <;>
                exact std1_mem_of_box (by omega) 0 aA bA (by omega) (by omega) (by omega) (by omega) (by omega)
            · have hpb : p = (n - q.1 - q.2, q.1) := by
                rcases hq with rfl | rfl | rfl <;>
                  (change rot n (rot n _) = _; simp only [rot]; ext <;> simp <;> omega)
              have hpB : (p.1 - 3, p.2) ∈ subB n S ↔ p ∈ S := by
                rw [mem_subB]
                have : (p.1 - 3 + 3, p.2) = p := by
                  rw [hpb]; rcases hq with rfl | rfl | rfl <;> ext <;> simp <;> omega
                rw [this]
              rw [← hpB, hSB]
              have hbox : (p.1 - 3, p.2) ∈ std1 (n - 3) 1 aB bB ↔
                  (color (p.1 - 3, p.2) + 2 * (1 : Fin 3).val * (n - 3)) % 3 = 0 := by
                rw [hpb]; rcases hq with rfl | rfl | rfl <;>
                  exact std1_mem_of_box (by omega) 1 aB bB (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [hbox]
              have hcol : color (p.1 - 3, p.2) = color p := by
                rw [hpb]; unfold color; rcases hq with rfl | rfl | rfl <;> simp <;> omega
              rw [hcol]
            · have hpc : p = (q.2, n - q.1 - q.2) := by
                rcases hq with rfl | rfl | rfl <;> (change rot n _ = _; rfl)
              have hpC : (p.1, p.2 - 3) ∈ subC n S ↔ p ∈ S := by
                rw [mem_subC]
                have : (p.1, p.2 - 3 + 3) = p := by
                  rw [hpc]; rcases hq with rfl | rfl | rfl <;> ext <;> simp <;> omega
                rw [this]
              rw [← hpC, hSC]
              have hbox : (p.1, p.2 - 3) ∈ std1 (n - 3) 2 aC bC ↔
                  (color (p.1, p.2 - 3) + 2 * (2 : Fin 3).val * (n - 3)) % 3 = 0 := by
                rw [hpc]; rcases hq with rfl | rfl | rfl <;>
                  exact std1_mem_of_box (by omega) 2 aC bC (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [hbox]
              have hcol : color (p.1, p.2 - 3) = color p := by
                rw [hpc]; unfold color; rcases hq with rfl | rfl | rfl <;> simp <;> omega
              rw [hcol]
          have hcolq : color q = (color p + 2 * c.val * (n - 3)) % 3 := by
            have := rot_iter_color c.val hpV
            rw [hrotp] at this
            rw [this]
            have h1 : 2 * c.val * n = 2 * c.val * (n - 3) + 6 * c.val := by
              fin_cases c <;> simp <;> omega
            omega
          have hres := h1.symm.trans (hpS.trans hpCol)
          rw [← hcolq] at hres
          exact hres
        have e1 := hboxA (3, 2) (Or.inl rfl)
        have e2 := hboxA (4, 2) (Or.inr (Or.inl rfl))
        have e3 := hboxA (3, 3) (Or.inr (Or.inr rfl))
        have hc'_cases : c' = 0 ∨ c' = 1 ∨ c' = 2 := by fin_cases c' <;> simp
        rcases hc'_cases with rfl | rfl | rfl
        · rfl
        · exfalso; simp only [Fin.val_one, color] at e1 e2 e3; omega
        · exfalso; simp only [Fin.val_two, color] at e1 e2 e3; omega
      subst hc'0
      have hS'_eq : S' = std1_0 n aC' bB' :=
        glue_std1_0 hn13 (mem_indepSets.mp hS').1 hSA' hSB' hSC'
      exact ⟨c, aC', bB', unrotate_std1 (mem_indepSets.mp hS).1 c aC' bB' hS'_eq⟩

theorem classify_mod2 :
    ∀ n : ℕ, 11 ≤ n → n % 3 = 2 →
      ∀ S ∈ indepSets n, S.card = alpha n → ∃ c a b : Fin 3, S = std2 n c a b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hmod S hS hcard
    by_cases h14 : n < 14
    · have hn11 : n = 11 := by omega
      subst hn11
      exact classify_11 hS hcard
    · have hn14 : 14 ≤ n := by omega
      have hsameColor : ∀ T ∈ indepSets n, T.card = alpha n →
          ∃ c aA bA aB bB aC bC : Fin 3,
            subA n T = std2 (n - 3) c aA bA ∧
            subB n T = std2 (n - 3) c aB bB ∧
            subC n T = std2 (n - 3) c aC bC := by
        intro T hT hTcard
        have ⟨hA, hB, hC⟩ := max_indep_subABC (by omega) hT hTcard
        obtain ⟨cA, aA, bA, hSA⟩ := ih (n - 3) (by omega) (by omega) (by omega) _ (subA_mem_indepSets hT) hA
        obtain ⟨cB, aB, bB, hSB⟩ := ih (n - 3) (by omega) (by omega) (by omega) _ (subB_mem_indepSets hT) hB
        obtain ⟨cC, aC, bC, hSC⟩ := ih (n - 3) (by omega) (by omega) (by omega) _ (subC_mem_indepSets hT) hC
        have hcAB : cA = cB := by
          have htri : ∀ p : ℕ × ℕ, (p = (5, 2) ∨ p = (6, 2) ∨ p = (5, 3)) →
              ((color p + 2 * cA.val * (n - 3)) % 3 = 0 ↔
               (color p + 2 * cB.val * (n - 3)) % 3 = 0) := by
            intro p hp
            have h1 : p ∈ subA n T ↔ (color p + 2 * cA.val * (n - 3)) % 3 = 0 := by
              rw [hSA]
              rcases hp with rfl | rfl | rfl <;>
                exact std2_mem_of_box (by omega) cA aA bA (by omega) (by omega) (by omega) (by omega) (by omega)
            have h2 : (p.1 - 3, p.2) ∈ subB n T ↔ (color (p.1 - 3, p.2) + 2 * cB.val * (n - 3)) % 3 = 0 := by
              rw [hSB]
              rcases hp with rfl | rfl | rfl <;>
                exact std2_mem_of_box (by omega) cB aB bB (by omega) (by omega) (by omega) (by omega) (by omega)
            have hcol : color (p.1 - 3, p.2) = color p := by
              rcases hp with rfl | rfl | rfl <;> decide
            have hmem : p ∈ subA n T ↔ (p.1 - 3, p.2) ∈ subB n T := by
              simp only [mem_subA, mem_subB]
              rcases hp with rfl | rfl | rfl <;> simp <;> omega
            rw [hcol] at h2
            exact h1.symm.trans (hmem.trans h2)
          have e1 := htri (5, 2) (Or.inl rfl)
          have e2 := htri (6, 2) (Or.inr (Or.inl rfl))
          have e3 := htri (5, 3) (Or.inr (Or.inr rfl))
          fin_cases cA <;> fin_cases cB <;> simp_all [color] <;> omega
        have hcAC : cA = cC := by
          have htri : ∀ p : ℕ × ℕ, (p = (2, 5) ∨ p = (2, 6) ∨ p = (3, 5)) →
              ((color p + 2 * cA.val * (n - 3)) % 3 = 0 ↔
               (color p + 2 * cC.val * (n - 3)) % 3 = 0) := by
            intro p hp
            have h1 : p ∈ subA n T ↔ (color p + 2 * cA.val * (n - 3)) % 3 = 0 := by
              rw [hSA]
              rcases hp with rfl | rfl | rfl <;>
                exact std2_mem_of_box (by omega) cA aA bA (by omega) (by omega) (by omega) (by omega) (by omega)
            have h2 : (p.1, p.2 - 3) ∈ subC n T ↔ (color (p.1, p.2 - 3) + 2 * cC.val * (n - 3)) % 3 = 0 := by
              rw [hSC]
              rcases hp with rfl | rfl | rfl <;>
                exact std2_mem_of_box (by omega) cC aC bC (by omega) (by omega) (by omega) (by omega) (by omega)
            have hcol : color (p.1, p.2 - 3) = color p := by
              rcases hp with rfl | rfl | rfl <;> decide
            have hmem : p ∈ subA n T ↔ (p.1, p.2 - 3) ∈ subC n T := by
              simp only [mem_subA, mem_subC]
              rcases hp with rfl | rfl | rfl <;> simp <;> omega
            rw [hcol] at h2
            exact h1.symm.trans (hmem.trans h2)
          have e1 := htri (2, 5) (Or.inl rfl)
          have e2 := htri (2, 6) (Or.inr (Or.inl rfl))
          have e3 := htri (3, 5) (Or.inr (Or.inr rfl))
          fin_cases cA <;> fin_cases cC <;> simp_all [color] <;> omega
        subst hcAB; subst hcAC
        exact ⟨cA, aA, bA, aB, bB, aC, bC, hSA, hSB, hSC⟩
      obtain ⟨c, aA, bA, aB, bB, aC, bC, hSA, hSB, hSC⟩ := hsameColor S hS hcard
      let S' := S.image (rot n)^[c.val]
      have hS' : S' ∈ indepSets n := rot_iter_image_indepSets c.val hS
      have hS'card : S'.card = alpha n := by
        rw [card_rot_iter_image c.val (mem_indepSets.mp hS).1, hcard]
      obtain ⟨c', aA', bA', aB', bB', aC', bC', hSA', hSB', hSC'⟩ := hsameColor S' hS' hS'card
      have hc'0 : c' = 0 := by
        have hboxA : ∀ q : ℕ × ℕ, (q = (3, 2) ∨ q = (4, 2) ∨ q = (3, 3)) →
            ((color q + 2 * c'.val * (n - 3)) % 3 = 0 ↔ color q = 0) := by
          intro q hq
          have hqV : q ∈ V n := by rcases hq with rfl | rfl | rfl <;> rw [mem_V] <;> omega
          have h1 : q ∈ S' ↔ (color q + 2 * c'.val * (n - 3)) % 3 = 0 := by
            have hqA : q ∈ subA n S' ↔ q ∈ S' := by
              rw [mem_subA]; rcases hq with rfl | rfl | rfl <;> simp <;> omega
            rw [← hqA, hSA']
            rcases hq with rfl | rfl | rfl <;>
              exact std2_mem_of_box (by omega) c' aA' bA' (by omega) (by omega) (by omega) (by omega) (by omega)
          let p := (rot n)^[(3 - c.val) % 3] q
          have hpV : p ∈ V n := rot_iter_mem_V _ hqV
          have hrotp : (rot n)^[c.val] p = q := by
            change (rot n)^[c.val] ((rot n)^[(3 - c.val) % 3] q) = q
            rw [← Function.iterate_add_apply, rot_iter_mod3 _ hqV]
            have : (c.val + (3 - c.val) % 3) % 3 = 0 := by omega
            rw [this]; rfl
          have hpS : q ∈ S' ↔ p ∈ S := by
            simp only [S', Finset.mem_image]
            constructor
            · rintro ⟨x, hxS, hxq⟩
              have hxV := (mem_indepSets.mp hS).1 hxS
              have hxp : x = p := by
                have := congrArg (rot n)^[(3 - c.val) % 3] hxq
                rw [← Function.iterate_add_apply, rot_iter_mod3 _ hxV] at this
                have h0 : ((3 - c.val) % 3 + c.val) % 3 = 0 := by omega
                rw [h0] at this
                exact this
              rw [← hxp]; exact hxS
            · intro hpS
              exact ⟨p, hpS, hrotp⟩
          have hpCol : p ∈ S ↔ (color p + 2 * c.val * (n - 3)) % 3 = 0 := by
            have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
            rcases hc_cases with rfl | rfl | rfl
            · have hpq : p = q := rfl
              rw [hpq]
              have hqA : q ∈ subA n S ↔ q ∈ S := by
                rw [mem_subA]; rcases hq with rfl | rfl | rfl <;> simp <;> omega
              rw [← hqA, hSA]
              rcases hq with rfl | rfl | rfl <;>
                exact std2_mem_of_box (by omega) 0 aA bA (by omega) (by omega) (by omega) (by omega) (by omega)
            · have hpb : p = (n - q.1 - q.2, q.1) := by
                rcases hq with rfl | rfl | rfl <;>
                  (change rot n (rot n _) = _; simp only [rot]; ext <;> simp <;> omega)
              have hpB : (p.1 - 3, p.2) ∈ subB n S ↔ p ∈ S := by
                rw [mem_subB]
                have : (p.1 - 3 + 3, p.2) = p := by
                  rw [hpb]; rcases hq with rfl | rfl | rfl <;> ext <;> simp <;> omega
                rw [this]
              rw [← hpB, hSB]
              have hbox : (p.1 - 3, p.2) ∈ std2 (n - 3) 1 aB bB ↔
                  (color (p.1 - 3, p.2) + 2 * (1 : Fin 3).val * (n - 3)) % 3 = 0 := by
                rw [hpb]; rcases hq with rfl | rfl | rfl <;>
                  exact std2_mem_of_box (by omega) 1 aB bB (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [hbox]
              have hcol : color (p.1 - 3, p.2) = color p := by
                rw [hpb]; unfold color; rcases hq with rfl | rfl | rfl <;> simp <;> omega
              rw [hcol]
            · have hpc : p = (q.2, n - q.1 - q.2) := by
                rcases hq with rfl | rfl | rfl <;> (change rot n _ = _; rfl)
              have hpC : (p.1, p.2 - 3) ∈ subC n S ↔ p ∈ S := by
                rw [mem_subC]
                have : (p.1, p.2 - 3 + 3) = p := by
                  rw [hpc]; rcases hq with rfl | rfl | rfl <;> ext <;> simp <;> omega
                rw [this]
              rw [← hpC, hSC]
              have hbox : (p.1, p.2 - 3) ∈ std2 (n - 3) 2 aC bC ↔
                  (color (p.1, p.2 - 3) + 2 * (2 : Fin 3).val * (n - 3)) % 3 = 0 := by
                rw [hpc]; rcases hq with rfl | rfl | rfl <;>
                  exact std2_mem_of_box (by omega) 2 aC bC (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [hbox]
              have hcol : color (p.1, p.2 - 3) = color p := by
                rw [hpc]; unfold color; rcases hq with rfl | rfl | rfl <;> simp <;> omega
              rw [hcol]
          have hcolq : color q = (color p + 2 * c.val * (n - 3)) % 3 := by
            have := rot_iter_color c.val hpV
            rw [hrotp] at this
            rw [this]
            have h1 : 2 * c.val * n = 2 * c.val * (n - 3) + 6 * c.val := by
              fin_cases c <;> simp <;> omega
            omega
          have hres := h1.symm.trans (hpS.trans hpCol)
          rw [← hcolq] at hres
          exact hres
        have e1 := hboxA (3, 2) (Or.inl rfl)
        have e2 := hboxA (4, 2) (Or.inr (Or.inl rfl))
        have e3 := hboxA (3, 3) (Or.inr (Or.inr rfl))
        have hc'_cases : c' = 0 ∨ c' = 1 ∨ c' = 2 := by fin_cases c' <;> simp
        rcases hc'_cases with rfl | rfl | rfl
        · rfl
        · exfalso; simp only [Fin.val_one, color] at e1 e2 e3; omega
        · exfalso; simp only [Fin.val_two, color] at e1 e2 e3; omega
      subst hc'0
      have hS'_eq : S' = std2_0 n aC' bB' :=
        glue_std2_0 hn14 (mem_indepSets.mp hS').1 hSA' hSB' hSC'
      exact ⟨c, aC', bB', unrotate_std2 (mem_indepSets.mp hS).1 c aC' bB' hS'_eq⟩

lemma a_eq_one_of_mod0 {n : ℕ} (hn : 9 ≤ n) (hmod : n % 3 = 0) : a n = 1 := by
  unfold a
  have hEq : (indepSets n).filter (fun S => S.card = (indepSets n).sup Finset.card) =
      {colorSet n 0} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hS, hcard⟩
      exact classify_mod0 n hn hmod S hS hcard
    · rintro rfl
      refine ⟨colorSet_mem_indepSets n 0, ?_⟩
      change (colorSet n 0).card = alpha n
      rw [card_colorSet_zero n, alpha_eq_formula n (by omega)]
  rw [hEq, Finset.card_singleton]

lemma a_eq_27_of_mod1 {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) : a n = 27 := by
  unfold a
  have hEq : (indepSets n).filter (fun S => S.card = (indepSets n).sup Finset.card) =
      (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).image (fun t => std1 n t.1 t.2.1 t.2.2) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hS, hcard⟩
      obtain ⟨c, a, b, rfl⟩ := classify_mod1 n hn hmod S hS hcard
      exact ⟨(c, a, b), rfl⟩
    · rintro ⟨⟨c, a, b⟩, rfl⟩
      refine ⟨std1_mem_indepSets hn hmod c a b, ?_⟩
      change (std1 n c a b).card = alpha n
      rw [card_std1 hn hmod c a b, alpha_eq_formula n (by omega)]
  rw [hEq, Finset.card_image_of_injective _ (std1_injective hn hmod)]
  decide

lemma a_eq_27_of_mod2 {n : ℕ} (hn : 11 ≤ n) (hmod : n % 3 = 2) : a n = 27 := by
  unfold a
  have hEq : (indepSets n).filter (fun S => S.card = (indepSets n).sup Finset.card) =
      (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).image (fun t => std2 n t.1 t.2.1 t.2.2) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hS, hcard⟩
      obtain ⟨c, a, b, rfl⟩ := classify_mod2 n hn hmod S hS hcard
      exact ⟨(c, a, b), rfl⟩
    · rintro ⟨⟨c, a, b⟩, rfl⟩
      refine ⟨std2_mem_indepSets hn hmod c a b, ?_⟩
      change (std2 n c a b).card = alpha n
      rw [card_std2 hn hmod c a b, alpha_eq_formula n (by omega)]
  rw [hEq, Finset.card_image_of_injective _ (std2_injective hn hmod)]
  decide

theorem main_proof : ∀ n : ℕ, 12 ≤ n → a n = a (n - 3) := by
  intro n hn
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h | h | h
  · rw [a_eq_one_of_mod0 (by omega) h, a_eq_one_of_mod0 (by omega) (by omega)]
  · rw [a_eq_27_of_mod1 (by omega) h, a_eq_27_of_mod1 (by omega) (by omega)]
  · rw [a_eq_27_of_mod2 (by omega) h, a_eq_27_of_mod2 (by omega) (by omega)]

end OMA.A297557Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a297557.main :=
  OMA.A297557Proof.main_proof
