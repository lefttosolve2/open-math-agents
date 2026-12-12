import FormalConjectures.OEIS.«262403»

-- Reduction OeisA262403.conjecture_1.R2 of Additive decompositions of $\pi(T(n))$ — conjecture 1
-- Credit: @vovakirdan

/-!
# Separate additive coverage from the diagonal obstruction in A262403

Let B be the image of the triangular prime-counting function, with
no restrictions on the indices. Every target above four whose
predecessors at distances 2, 3 and 4 are missing lies just beyond
a jump of at least four. Outside such jumps the small values already
give a representation, except for a possible diagonal pair.

A target twice a value with multiple preimages is automatic. At a
unique preimage the exact obstruction becomes the absence of a
nonconstant arithmetic progression centred on that value in B.
No conjectured strict monotonicity of the prime counts is used.
-/

namespace OMA.R_OeisA262403_conjecture_1_R2
open OeisA262403 Finset

/-- Only targets just beyond a large jump, outside twice the range.
The two summands can both be required to exceed four. -/
def H1 : Prop :=
  ∀ t ∈ Set.range primeCountTriangular, 4 < t →
    (¬ ∃ b ∈ Set.range primeCountTriangular, t = 2*b) →
    (∃ j, primeCountTriangular j + 4 < t ∧ t < primeCountTriangular (j+1) + 2) →
    ∃ x ∈ Set.range primeCountTriangular, 4 < x ∧ x + 4 < t ∧
      t-x ∈ Set.range primeCountTriangular

/-- A symmetric pair around a uniquely attained centre whose double
is also in the range. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 < b → 2*b ∈ Set.range primeCountTriangular →
    (∃! k, primeCountTriangular k = b) →
    ∃ r : ℕ, 0 < r ∧ r < b ∧ b-r ∈ Set.range primeCountTriangular ∧
      b+r ∈ Set.range primeCountTriangular

lemma monoCount : Monotone primeCountTriangular := by
  intro i j h
  exact Nat.monotone_primeCounting (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h)))

lemma positive_iff (i : ℕ) : 0 < primeCountTriangular i ↔ 2 ≤ i := by
  constructor
  · intro h
    by_contra hn
    have hh := monoCount (show i ≤ 1 by omega)
    rw [show primeCountTriangular 1 = 0 by decide] at hh
    omega
  · intro h
    exact lt_of_lt_of_le (by decide : 0 < primeCountTriangular 2) (monoCount h)

lemma target_iff (i : ℕ) : 4 < primeCountTriangular i ↔ 4 < i := by
  constructor
  · intro h
    by_contra hn
    have hh := monoCount (show i ≤ 4 by omega)
    rw [show primeCountTriangular 4 = 4 by decide] at hh
    omega
  · intro h
    exact lt_of_lt_of_le (by decide : 4 < primeCountTriangular 5) (monoCount h)

lemma pairs (n : ℕ) : 0 < a n ↔
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j < n ∧
      primeCountTriangular n = primeCountTriangular i + primeCountTriangular j := by
  unfold a
  dsimp only
  rw [Finset.sum_pos_iff_of_nonneg (by intros; omega)]
  simp only [Finset.mem_Icc, Finset.card_pos, Finset.Nonempty, Finset.mem_filter]
  constructor
  · rintro ⟨i,⟨hi,hb⟩,j,⟨hij,hj⟩,he⟩
    exact ⟨i,j,hi,by omega,by omega,he⟩
  · rintro ⟨i,j,hi,hij,hj,he⟩
    exact ⟨i,⟨hi,by omega⟩,j,⟨by omega,by omega⟩,he⟩

lemma assemble {n i j : ℕ} (hi : 0 < primeCountTriangular i)
    (hj : 0 < primeCountTriangular j) (hne : i ≠ j)
    (he : primeCountTriangular n = primeCountTriangular i + primeCountTriangular j) :
    0 < a n := by
  have lt1 : i < n := lt_of_not_ge fun h => by have := monoCount h; omega
  have lt2 : j < n := lt_of_not_ge fun h => by have := monoCount h; omega
  apply (pairs n).mpr
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,(positive_iff i).mp hi,h,lt2,he⟩
  · exact ⟨j,i,(positive_iff j).mp hj,h,lt1,he.trans (Nat.add_comm _ _)⟩

lemma from_values {n x y : ℕ} (hx : x ∈ Set.range primeCountTriangular)
    (hy : y ∈ Set.range primeCountTriangular) (hp : 0 < x) (hq : 0 < y)
    (hne : x ≠ y) (he : primeCountTriangular n = x+y) : 0 < a n := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact assemble hp hq (fun h => hne (congrArg primeCountTriangular h)) he

lemma gap {t : ℕ} (ht : t ∈ Set.range primeCountTriangular) (hl : 4 < t)
    (hm : ∀ x : ℕ, 2 ≤ x → x ≤ 4 → t-x ∉ Set.range primeCountTriangular) :
    ∃ j, primeCountTriangular j+4 < t ∧ t < primeCountTriangular (j+1)+2 := by
  obtain ⟨n,hn⟩ := ht
  have hex : ∃ k, t ≤ primeCountTriangular k+4 := ⟨n,by omega⟩
  have hpos : 0 < Nat.find hex := by
    have hh := Nat.find_spec hex
    by_contra hn'
    rw [show Nat.find hex = 0 by omega, show primeCountTriangular 0 = 0 by decide] at hh
    omega
  let j := Nat.find hex - 1
  have hj : j+1 = Nat.find hex := by unfold j; omega
  have hh := Nat.find_spec hex
  rw [← hj] at hh
  refine ⟨j,lt_of_not_ge (Nat.find_min hex (show j < Nat.find hex by omega)),?_⟩
  by_contra h
  exact hm (t-primeCountTriangular (j+1)) (by omega) (by omega) ⟨j+1,by omega⟩

/-- Both reduced conditions are necessary. In particular the jump
restriction and unique-centre restriction do not cost a strengthening. -/
theorem necessary (h : ∀ n : ℕ, 4 < n → 0 < a n) : H1 ∧ H2 := by
  constructor
  · rintro t ⟨n,rfl⟩ ht _ ⟨j,hlo,hhi⟩
    obtain ⟨i,k,hi,hik,_,he⟩ := (pairs n).mp (h n ((target_iff n).mp ht))
    have h2 : 2 ≤ primeCountTriangular i :=
      le_trans (show 2 ≤ primeCountTriangular 2 by decide) (monoCount hi)
    have h4 : 4 < primeCountTriangular i := by
      rcases le_or_gt k j with hkj|hkj
      · have := monoCount hkj
        omega
      · have := monoCount (show j+1 ≤ k by omega)
        omega
    have := monoCount hik.le
    exact ⟨_,⟨i,rfl⟩,h4,by omega,⟨k,by omega⟩⟩
  · rintro b hb ⟨n,hn⟩ ⟨k,_,hu⟩
    obtain ⟨i,j,hi,hij,_,he⟩ := (pairs n).mp (h n ((target_iff n).mp (by omega)))
    have hp := (positive_iff i).mpr hi
    have hlt : primeCountTriangular i < primeCountTriangular j := by
      have := monoCount hij.le
      by_contra hf
      have hik := hu i (by omega)
      have hjk := hu j (by omega)
      omega
    exact ⟨b-primeCountTriangular i,by omega,by omega,⟨i,by omega⟩,⟨j,by omega⟩⟩

theorem main : H1 → H2 → type_of% @OeisA262403.conjecture_1 := by
  intro h₁ h₂ n hn
  let t := primeCountTriangular n
  have ht : t ∈ Set.range primeCountTriangular := ⟨n,rfl⟩
  have hl : 4 < t := (target_iff n).mpr hn
  by_cases hd : ∃ b ∈ Set.range primeCountTriangular, t = 2*b
  · obtain ⟨b,⟨k,hk⟩,he⟩ := hd
    by_cases h : ∀ j, primeCountTriangular j = b → j = k
    · obtain ⟨r,hr,hb,hm,hp⟩ := h₂ b (by omega) (he ▸ ht) ⟨k,hk,h⟩
      exact from_values hm hp (by omega) (by omega) (by omega) (by change t = _; omega)
    · push Not at h
      obtain ⟨j,hj,hne⟩ := h
      exact assemble (n := n) (i := j) (j := k) (by omega) (by omega) hne (by change t = _; omega)
  · have applyPair : ∀ x ∈ Set.range primeCountTriangular, 0 < x → x < t →
        t-x ∈ Set.range primeCountTriangular → 0 < a n := by
      intro x hx hp hlt hy
      exact from_values hx hy hp (by omega) (fun h => hd ⟨x,hx,by omega⟩) (by change t = _; omega)
    by_cases h : ∀ x : ℕ, 2 ≤ x → x ≤ 4 → t-x ∉ Set.range primeCountTriangular
    · obtain ⟨x,hx,hp,hb,hy⟩ := h₁ t ht hl hd (gap ht hl h)
      exact applyPair x hx (by omega) (by omega) hy
    · push Not at h
      obtain ⟨x,hx,hb,hy⟩ := h
      have hmem : x ∈ Set.range primeCountTriangular := by
        exact ⟨x,by interval_cases x <;> decide⟩
      exact applyPair x hmem (by omega) (by omega) hy

end OMA.R_OeisA262403_conjecture_1_R2
