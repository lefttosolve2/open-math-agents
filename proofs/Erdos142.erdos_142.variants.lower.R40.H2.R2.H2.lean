import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2
import Mathlib

/-!
# Step: exact count of modular four-term configurations in a set below half the modulus

For `A ⊆ {1, …, N}` and `2 N < m`, the pairs `(x, y) ∈ A × A` for which some `c, d ∈ A` satisfy
`x + c ≡ 2 y` and `y + d ≡ 2 c (mod m)` are counted exactly.

Both sides of each congruence are at most `2 N < m`, so the congruences are equalities (`memF`): `x, y, c, d` is
a four-term progression in `A`, with any common difference. The pairs split into three classes.
`x = y`: then `c = d = x`, one pair for each element of `A` (`card_Feq`).
`x < y`: `(x, y)` are the first two terms of an increasing four-term progression in `A`, which is the set
counted on the right (`card_Flt`).
`x > y`: `(x, y) ↦ (3 y - 2 x, 2 y - x) = (d, c)` reverses the progression and is a bijection onto the same set,
with inverse `(u, v) ↦ (u + 3 (v - u), u + 2 (v - u))` (`card_Fgt`).
So the count is `|A| + 2 · #{increasing four-term progressions in A}`.
-/

namespace E142Rect

/-- Pairs `(x, y)` of `A` that start a four-term progression `x, y, c, d` in `A` (any orientation, or constant). -/
def F' (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => ∃ c ∈ A, ∃ d ∈ A, p.1 + c = 2 * p.2 ∧ p.2 + d = 2 * c)

def Feq (A : Finset ℕ) : Finset (ℕ × ℕ) := (F' A).filter (fun p => p.1 = p.2)

def Fne (A : Finset ℕ) : Finset (ℕ × ℕ) := (F' A).filter (fun p => ¬ p.1 = p.2)

def Flt (A : Finset ℕ) : Finset (ℕ × ℕ) := (Fne A).filter (fun p => p.1 < p.2)

def Fgt (A : Finset ℕ) : Finset (ℕ × ℕ) := (Fne A).filter (fun p => ¬ p.1 < p.2)

/-- Increasing four-term progressions of `A`, by their first two terms. -/
def G (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ ∀ i ∈ Finset.range 4, p.1 + i * (p.2 - p.1) ∈ A)

lemma mem_F' {A : Finset ℕ} {p : ℕ × ℕ} : p ∈ F' A ↔
    (p.1 ∈ A ∧ p.2 ∈ A) ∧ ∃ c ∈ A, ∃ d ∈ A, p.1 + c = 2 * p.2 ∧ p.2 + d = 2 * c := by
  unfold F'
  rw [Finset.mem_filter, Finset.mem_product]

lemma mem_Feq {A : Finset ℕ} {p : ℕ × ℕ} : p ∈ Feq A ↔ p ∈ F' A ∧ p.1 = p.2 := by
  unfold Feq
  rw [Finset.mem_filter]

lemma mem_Fne {A : Finset ℕ} {p : ℕ × ℕ} : p ∈ Fne A ↔ p ∈ F' A ∧ ¬ p.1 = p.2 := by
  unfold Fne
  rw [Finset.mem_filter]

lemma mem_Flt {A : Finset ℕ} {p : ℕ × ℕ} : p ∈ Flt A ↔ p ∈ Fne A ∧ p.1 < p.2 := by
  unfold Flt
  rw [Finset.mem_filter]

lemma mem_Fgt {A : Finset ℕ} {p : ℕ × ℕ} : p ∈ Fgt A ↔ p ∈ Fne A ∧ ¬ p.1 < p.2 := by
  unfold Fgt
  rw [Finset.mem_filter]

lemma mem_G {A : Finset ℕ} {p : ℕ × ℕ} : p ∈ G A ↔
    (p.1 ∈ A ∧ p.2 ∈ A) ∧ p.1 < p.2 ∧ ∀ i ∈ Finset.range 4, p.1 + i * (p.2 - p.1) ∈ A := by
  unfold G
  rw [Finset.mem_filter, Finset.mem_product]

/-- Below the modulus the two midpoint congruences are equalities. -/
lemma memF {N m : ℕ} {A : Finset ℕ} (hm : 2 * N < m) (hA : A ⊆ Finset.Icc 1 N) (x y : ℕ)
    (hx : x ∈ A) (hy : y ∈ A) :
    (∃ c ∈ A, ∃ d ∈ A, Nat.ModEq m (x + c) (2 * y) ∧ Nat.ModEq m (y + d) (2 * c)) ↔
    (∃ c ∈ A, ∃ d ∈ A, x + c = 2 * y ∧ y + d = 2 * c) := by
  have bx := Finset.mem_Icc.1 (hA hx)
  have by' := Finset.mem_Icc.1 (hA hy)
  constructor
  · rintro ⟨c, hc, d, hd, h1, h2⟩
    have bc := Finset.mem_Icc.1 (hA hc)
    have bd := Finset.mem_Icc.1 (hA hd)
    exact ⟨c, hc, d, hd, Nat.ModEq.eq_of_lt_of_lt h1 (by omega) (by omega),
      Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)⟩
  · rintro ⟨c, hc, d, hd, h1, h2⟩
    refine ⟨c, hc, d, hd, ?_, ?_⟩
    · show (x + c) % m = 2 * y % m
      rw [h1]
    · show (y + d) % m = 2 * c % m
      rw [h2]

lemma lt_to_G {A : Finset ℕ} (x y c d : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (e1 : x + c = 2 * y) (e2 : y + d = 2 * c) (hlt : x < y) :
    ∀ i ∈ Finset.range 4, x + i * (y - x) ∈ A := by
  intro i hi
  have hi' := Finset.mem_range.1 hi
  interval_cases i
  · rw [show x + 0 * (y - x) = x by omega]
    exact hx
  · rw [show x + 1 * (y - x) = y by omega]
    exact hy
  · rw [show x + 2 * (y - x) = c by omega]
    exact hc
  · rw [show x + 3 * (y - x) = d by omega]
    exact hd

lemma G_to_F {A : Finset ℕ} (x y : ℕ) (hlt : x < y)
    (hall : ∀ i ∈ Finset.range 4, x + i * (y - x) ∈ A) :
    ∃ c ∈ A, ∃ d ∈ A, x + c = 2 * y ∧ y + d = 2 * c :=
  ⟨x + 2 * (y - x), hall 2 (Finset.mem_range.2 (by norm_num)), x + 3 * (y - x),
    hall 3 (Finset.mem_range.2 (by norm_num)), by omega, by omega⟩

lemma gt_facts (x y c d : ℕ) (e1 : x + c = 2 * y) (e2 : y + d = 2 * c) (hgt : y < x) :
    3 * y - 2 * x = d ∧ 2 * y - x = c ∧ d < c ∧ d + 2 * (c - d) = y ∧ d + 3 * (c - d) = x := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma card_Feq (A : Finset ℕ) : (Feq A).card = A.card := by
  refine Finset.card_bij' (fun p _ => p.1) (fun x _ => (x, x)) ?_ ?_ ?_ ?_
  · intro p hp
    exact (mem_F'.1 (mem_Feq.1 hp).1).1.1
  · intro x hx
    exact mem_Feq.2 ⟨mem_F'.2 ⟨⟨hx, hx⟩, x, hx, x, hx,
      (by omega : x + x = 2 * x), (by omega : x + x = 2 * x)⟩, rfl⟩
  · intro p hp
    exact Prod.ext rfl (mem_Feq.1 hp).2
  · intro x _
    rfl

lemma card_Flt (A : Finset ℕ) : (Flt A).card = (G A).card := by
  refine Finset.card_bij' (fun p _ => p) (fun p _ => p) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hlt⟩ := mem_Flt.1 hp
    obtain ⟨hp2, -⟩ := mem_Fne.1 hp1
    obtain ⟨⟨hx, hy⟩, c, hc, d, hd, e1, e2⟩ := mem_F'.1 hp2
    exact mem_G.2 ⟨⟨hx, hy⟩, hlt, lt_to_G p.1 p.2 c d hx hy hc hd e1 e2 hlt⟩
  · intro p hp
    obtain ⟨⟨hx, hy⟩, hlt, hall⟩ := mem_G.1 hp
    exact mem_Flt.2 ⟨mem_Fne.2 ⟨mem_F'.2 ⟨⟨hx, hy⟩, G_to_F p.1 p.2 hlt hall⟩, by omega⟩, hlt⟩
  · intro p _
    rfl
  · intro p _
    rfl

lemma card_Fgt (A : Finset ℕ) : (Fgt A).card = (G A).card := by
  refine Finset.card_bij' (fun p _ => (3 * p.2 - 2 * p.1, 2 * p.2 - p.1))
    (fun p _ => (p.1 + 3 * (p.2 - p.1), p.1 + 2 * (p.2 - p.1))) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    obtain ⟨hp1, hnlt⟩ := mem_Fgt.1 hp
    obtain ⟨hp2, hne⟩ := mem_Fne.1 hp1
    obtain ⟨⟨hx, hy⟩, c, hc, d, hd, e1, e2⟩ := mem_F'.1 hp2
    have e1' : x + c = 2 * y := e1
    have e2' : y + d = 2 * c := e2
    have hne' : ¬ x = y := hne
    have hnlt' : ¬ x < y := hnlt
    obtain ⟨f1, f2, f3, f4, f5⟩ := gt_facts x y c d e1' e2' (by omega)
    show (3 * y - 2 * x, 2 * y - x) ∈ G A
    rw [f1, f2]
    exact mem_G.2 ⟨⟨hd, hc⟩, f3,
      lt_to_G d c y x hd hc hy hx (by omega) (by omega) f3⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨⟨hx, hy⟩, hlt, hall⟩ := mem_G.1 hp
    have hlt' : x < y := hlt
    have hall' : ∀ i ∈ Finset.range 4, x + i * (y - x) ∈ A := hall
    have h2 := hall' 2 (Finset.mem_range.2 (by norm_num))
    have h3 := hall' 3 (Finset.mem_range.2 (by norm_num))
    show (x + 3 * (y - x), x + 2 * (y - x)) ∈ Fgt A
    refine mem_Fgt.2 ⟨mem_Fne.2 ⟨mem_F'.2 ⟨⟨h3, h2⟩, y, hy, x, hx, ?_, ?_⟩, ?_⟩, ?_⟩
    · show x + 3 * (y - x) + y = 2 * (x + 2 * (y - x))
      omega
    · show x + 2 * (y - x) + x = 2 * y
      omega
    · show ¬ x + 3 * (y - x) = x + 2 * (y - x)
      omega
    · show ¬ x + 3 * (y - x) < x + 2 * (y - x)
      omega
  · rintro ⟨x, y⟩ hp
    obtain ⟨hp1, hnlt⟩ := mem_Fgt.1 hp
    obtain ⟨hp2, hne⟩ := mem_Fne.1 hp1
    obtain ⟨⟨hx, hy⟩, c, hc, d, hd, e1, e2⟩ := mem_F'.1 hp2
    have e1' : x + c = 2 * y := e1
    have e2' : y + d = 2 * c := e2
    have hne' : ¬ x = y := hne
    have hnlt' : ¬ x < y := hnlt
    obtain ⟨f1, f2, f3, f4, f5⟩ := gt_facts x y c d e1' e2' (by omega)
    show (3 * y - 2 * x + 3 * (2 * y - x - (3 * y - 2 * x)),
      3 * y - 2 * x + 2 * (2 * y - x - (3 * y - 2 * x))) = (x, y)
    rw [f1, f2, f5, f4]
  · rintro ⟨x, y⟩ hp
    obtain ⟨⟨hx, hy⟩, hlt, hall⟩ := mem_G.1 hp
    have hlt' : x < y := hlt
    show (3 * (x + 2 * (y - x)) - 2 * (x + 3 * (y - x)),
      2 * (x + 2 * (y - x)) - (x + 3 * (y - x))) = (x, y)
    exact Prod.ext (by show 3 * (x + 2 * (y - x)) - 2 * (x + 3 * (y - x)) = x; omega)
      (by show 2 * (x + 2 * (y - x)) - (x + 3 * (y - x)) = y; omega)

/-- Exact rectification: the modular count is the diagonal plus the two orientations of each
increasing four-term progression. -/
theorem rect : ∀ (N m : ℕ) (A : Finset ℕ), 2 * N < m → A ⊆ Finset.Icc 1 N →
    ((A ×ˢ A).filter (fun p => ∃ c ∈ A, ∃ d ∈ A,
      Nat.ModEq m (p.1 + c) (2 * p.2) ∧
      Nat.ModEq m (p.2 + d) (2 * c))).card =
    A.card + 2 * ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧
      ∀ i ∈ Finset.range 4, p.1 + i * (p.2 - p.1) ∈ A)).card := by
  intro N m A hm hA
  have hF : (A ×ˢ A).filter (fun p => ∃ c ∈ A, ∃ d ∈ A,
      Nat.ModEq m (p.1 + c) (2 * p.2) ∧ Nat.ModEq m (p.2 + d) (2 * c)) = F' A := by
    unfold F'
    apply Finset.filter_congr
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact memF hm hA p.1 p.2 h1 h2
  rw [hF]
  show (F' A).card = A.card + 2 * (G A).card
  have s1 : (Feq A).card + (Fne A).card = (F' A).card :=
    Finset.card_filter_add_card_filter_not (s := F' A) (fun p => p.1 = p.2)
  have s2 : (Flt A).card + (Fgt A).card = (Fne A).card :=
    Finset.card_filter_add_card_filter_not (s := Fne A) (fun p => p.1 < p.2)
  have c1 := card_Feq A
  have c2 := card_Flt A
  have c3 := card_Fgt A
  omega

end E142Rect

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2.H2 :=
  E142Rect.rect
