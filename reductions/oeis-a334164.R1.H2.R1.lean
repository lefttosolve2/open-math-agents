import OMAReductions.R_oeis_a334164_R1

-- Reduction of oeis-a334164.R1.H2
-- Credit: @Aranduil

/-!
The two hypotheses are lower counts along different lines of the automaton.
In the row at index 2K+d+1 with K dyadic and even 2 ≤ d < K, the
middle is made of two equal lateral intervals of length K-d and a central
interval of length d-1. The lateral intervals contain a translated, rotated
copy of a coordinate line in the smaller standard wedge. H1 bounds that
coordinate line. H2 bounds the central diagonal, allowing two missing cells.
Other middle intervals follow by dyadic halving. The conclusion is the
stronger integer bound m+11 ≤ 6*a m for eligible m > 1.

The following partial results use neither hypothesis.
* dyadic_stripe proves that, at coordinate 2^j-1, all even positions within
  the completed triangle are on.
* two_bits proves the uniform odd bound at every 2^r+2^j+1 with 1 ≤ j < r.
* one_run gives the exact formula 4*a(2^k-2^j+1) = 2^k-2^(j+1)+8
  for 2 ≤ j < k, extending the odd contacts to runs of any length.
-/

-- Sections 1–4 by @scipher888, with local adaptations.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a334164.R1.H1.lean (via LTS Wiki)

namespace OMA.R_oeis_a334164_R1_H2_R1

open Finset OMA.S_oeis_a334164

/-! ### Section 1: Basic automaton properties, hexagonal norm, and D₆ symmetries -/

lemma mem_neighbors_iff {p q : Site} :
    q ∈ neighbors p ↔
      q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨
      q = (p.1, p.2 - 1) ∨ q = (p.1 + 1, p.2 - 1) ∨ q = (p.1 - 1, p.2 + 1) := by
  simp [neighbors]

lemma mem_neighbors_symm {p q : Site} : q ∈ neighbors p ↔ p ∈ neighbors q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [mem_neighbors_iff, Prod.mk.injEq]
  omega

lemma mem_next_iff {S : Finset Site} {p : Site} :
    p ∈ next S ↔ p ∈ S ∨ (neighbors p ∩ S).card = 1 := by
  simp only [next, mem_union, mem_filter, mem_biUnion]
  constructor
  · rintro (h | ⟨_, hcard⟩)
    · exact Or.inl h
    · exact Or.inr hcard
  · rintro (h | hcard)
    · exact Or.inl h
    · right
      refine ⟨?_, hcard⟩
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (neighbors p ∩ S).card)
      rw [mem_inter] at hq
      exact ⟨q, hq.2, mem_neighbors_symm.mp hq.1⟩

lemma onAfter_subset_succ (t : ℕ) : onAfter t ⊆ onAfter (t + 1) := by
  intro p hp
  exact mem_next_iff.mpr (Or.inl hp)

lemma onAfter_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : onAfter t₁ ⊆ onAfter t₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (onAfter_subset_succ _)

lemma not_mem_onAfter_of_two_neighbors {t : ℕ} {p : Site}
    (hoff : p ∉ onAfter t) (h2 : 2 ≤ (neighbors p ∩ onAfter t).card) :
    ∀ s, t ≤ s → p ∉ onAfter s := by
  intro s hs
  induction hs with
  | refl => exact hoff
  | @step m hm ih =>
    intro hp
    rcases mem_next_iff.mp hp with hp' | hcard
    · exact ih hp'
    · have hsub : neighbors p ∩ onAfter t ⊆ neighbors p ∩ onAfter m :=
        inter_subset_inter_left (onAfter_mono hm)
      have := card_le_card hsub
      omega

lemma hexNorm_sub_neighbor {p q : Site} (hq : q ∈ neighbors p) :
    (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) q ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) p + 1 ∧ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) p ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) q + 1 := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  rw [mem_neighbors_iff] at hq
  simp only [Prod.mk.injEq] at hq
  dsimp only
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    omega

lemma hexNorm_le_of_mem_onAfter {t : ℕ} {p : Site} (hp : p ∈ onAfter t) :
    (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) p ≤ t := by
  induction t generalizing p with
  | zero =>
    simp only [onAfter, mem_singleton] at hp
    subst hp
    decide
  | succ t ih =>
    rcases mem_next_iff.mp hp with hp' | hcard
    · exact (ih hp').trans (Nat.le_succ t)
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (neighbors p ∩ onAfter t).card)
      rw [mem_inter] at hq
      have h1 := (hexNorm_sub_neighbor hq.1).2
      have h2 := ih hq.2
      omega

/-! #### Symmetries of the hexagonal lattice -/

lemma symm_onAfter (f : Site ≃ Site)
    (h0 : f (0, 0) = (0, 0))
    (hnb : ∀ p q, q ∈ neighbors p ↔ f q ∈ neighbors (f p)) :
    ∀ t p, f p ∈ onAfter t ↔ p ∈ onAfter t := by
  intro t
  induction t with
  | zero =>
    intro p
    simp only [onAfter, mem_singleton]
    constructor
    · intro h; exact f.injective (h.trans h0.symm)
    · rintro rfl; exact h0
  | succ t ih =>
    intro p
    simp only [onAfter, mem_next_iff, ih]
    have hcard : (neighbors (f p) ∩ onAfter t).card = (neighbors p ∩ onAfter t).card := by
      refine Finset.card_bij (fun q _ => f.symm q) ?_ ?_ ?_
      · intro q hq
        rw [mem_inter] at hq ⊢
        refine ⟨?_, ?_⟩
        · rw [hnb, Equiv.apply_symm_apply]; exact hq.1
        · rw [← ih, Equiv.apply_symm_apply]; exact hq.2
      · intro q₁ _ q₂ _ h; exact f.symm.injective h
      · intro q hq
        rw [mem_inter] at hq
        refine ⟨f q, ?_, f.symm_apply_apply q⟩
        rw [mem_inter]
        exact ⟨(hnb p q).mp hq.1, (ih q).mpr hq.2⟩
    rw [hcard]

lemma swap_mem_onAfter (t : ℕ) (p : Site) :
    (p.2, p.1) ∈ onAfter t ↔ p ∈ onAfter t := by
  let swapEquiv : Site ≃ Site := {
    toFun p := (p.2, p.1)
    invFun p := (p.2, p.1)
    left_inv _ := rfl
    right_inv _ := rfl
  }
  refine symm_onAfter swapEquiv rfl ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [swapEquiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

lemma rot6_mem_onAfter (t : ℕ) (p : Site) :
    (-p.2, p.1 + p.2) ∈ onAfter t ↔ p ∈ onAfter t := by
  let rot6Equiv : Site ≃ Site := {
    toFun p := (-p.2, p.1 + p.2)
    invFun p := (p.1 + p.2, -p.1)
    left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
    right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
  }
  refine symm_onAfter rot6Equiv (by simp [rot6Equiv]) ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [rot6Equiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

lemma refl1_mem_onAfter (t : ℕ) (p : Site) :
    (-p.1, p.1 + p.2) ∈ onAfter t ↔ p ∈ onAfter t := by
  let refl1Equiv : Site ≃ Site := {
    toFun p := (-p.1, p.1 + p.2)
    invFun p := (-p.1, p.1 + p.2)
    left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
    right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
  }
  refine symm_onAfter refl1Equiv (by simp [refl1Equiv]) ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [refl1Equiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

lemma neg_mem_onAfter (t : ℕ) (p : Site) :
    (-p.1, -p.2) ∈ onAfter t ↔ p ∈ onAfter t := by
  let negEquiv : Site ≃ Site := {
    toFun p := (-p.1, -p.2)
    invFun p := (-p.1, -p.2)
    left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
    right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
  }
  refine symm_onAfter negEquiv (by simp [negEquiv]) ?_ t p
  intro ⟨x, y⟩ ⟨u, v⟩
  simp only [negEquiv, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
  omega

/-! #### Outer-shell Pascal mod 2 theorem -/

lemma card_pair_inter_eq_one {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (S : Finset α) :
    (({a, b} : Finset α) ∩ S).card = 1 ↔ (a ∈ S ↔ b ∉ S) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · have : ({a, b} : Finset α) ∩ S = {a, b} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    rw [this, card_pair hab]; simp [ha, hb]
  · have : ({a, b} : Finset α) ∩ S = {a} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    rw [this]; simp [ha, hb]
  · have : ({a, b} : Finset α) ∩ S = {b} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    rw [this]; simp [ha, hb]
  · have : ({a, b} : Finset α) ∩ S = ∅ := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; aesop
    rw [this]; simp [ha, hb]

lemma mem_onAfter_outer_shell :
    ∀ t (x y : ℕ), x + y = t → (((x : ℤ), (y : ℤ)) ∈ onAfter t ↔ Odd (t.choose x)) := by
  intro t
  induction t with
  | zero =>
    intro x y hxy
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx; subst hy
    simp [onAfter]
  | succ t ih =>
    intro x y hxy
    have hoff : ((x : ℤ), (y : ℤ)) ∉ onAfter t := by
      intro h
      have := hexNorm_le_of_mem_onAfter h
      dsimp only at this
      omega
    rw [show onAfter (t + 1) = next (onAfter t) from rfl, mem_next_iff, or_iff_right hoff]
    by_cases hx : x = 0
    · subst hx
      have hy : y = t + 1 := by omega
      subst hy
      have hsub : neighbors (((0 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ)) ∩ onAfter t = {(((0 : ℕ) : ℤ), (t : ℤ))} := by
        ext ⟨u, v⟩
        simp only [mem_inter, mem_neighbors_iff, mem_singleton, Prod.mk.injEq, Nat.cast_zero]
        constructor
        · rintro ⟨hnb, hon⟩
          have hnorm := hexNorm_le_of_mem_onAfter hon
          dsimp only at hnorm
          rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            omega
        · rintro ⟨rfl, rfl⟩
          refine ⟨?_, (ih 0 t (by omega)).mpr (by simp)⟩
          right; right; right; left; omega
      rw [hsub]
      simp
    · by_cases hy : y = 0
      · subst hy
        have hx' : x = t + 1 := by omega
        subst hx'
        have hsub : neighbors (((t + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) ∩ onAfter t = {((t : ℤ), ((0 : ℕ) : ℤ))} := by
          ext ⟨u, v⟩
          simp only [mem_inter, mem_neighbors_iff, mem_singleton, Prod.mk.injEq, Nat.cast_zero]
          constructor
          · rintro ⟨hnb, hon⟩
            have hnorm := hexNorm_le_of_mem_onAfter hon
            dsimp only at hnorm
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              omega
          · rintro ⟨rfl, rfl⟩
            refine ⟨?_, (ih t 0 (by omega)).mpr (by simp)⟩
            right; left; omega
        rw [hsub]
        simp
      · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        have hsub : neighbors (((x' + 1 : ℕ) : ℤ), ((y' + 1 : ℕ) : ℤ)) ∩ onAfter t =
            {(((x' : ℕ) : ℤ), ((y' + 1 : ℕ) : ℤ)), (((x' + 1 : ℕ) : ℤ), ((y' : ℕ) : ℤ))} ∩ onAfter t := by
          ext ⟨u, v⟩
          simp only [mem_inter, mem_neighbors_iff, mem_insert, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hnb, hon⟩
            refine ⟨?_, hon⟩
            have hnorm := hexNorm_le_of_mem_onAfter hon
            dsimp only at hnorm
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              omega
          · rintro ⟨hpair, hon⟩
            refine ⟨?_, hon⟩
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · right; left; omega
            · right; right; right; left; omega
        rw [hsub, card_pair_inter_eq_one (by intro h; simp at h)]
        rw [ih x' (y' + 1) (by omega), ih (x' + 1) y' (by omega), Nat.choose_succ_succ]
        rw [Nat.odd_add, ← Nat.not_odd_iff_even]

lemma axis_x_mem_onAfter (x t : ℕ) : ((x : ℤ), (0 : ℤ)) ∈ onAfter t ↔ x ≤ t := by
  constructor
  · intro h
    have := hexNorm_le_of_mem_onAfter h
    dsimp only at this
    omega
  · intro h
    exact onAfter_mono h ((mem_onAfter_outer_shell x x 0 (by omega)).mpr (by simp))

lemma axis_y_mem_onAfter (y t : ℕ) : ((0 : ℤ), (y : ℤ)) ∈ onAfter t ↔ y ≤ t := by
  rw [← swap_mem_onAfter]
  exact axis_x_mem_onAfter y t

/-! #### Dyadic shell theorem and Theorem 1: `a (2^n + 1) = 2` -/

lemma odd_choose_two_pow_sub_one (k : ℕ) :
    ∀ x, x ≤ 2 ^ k - 1 → Odd ((2 ^ k - 1).choose x) := by
  intro x hx
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k - 1) =
      ∑ i ∈ Finset.range (2 ^ k), (Polynomial.X : Polynomial (ZMod 2)) ^ i := by
    have hmul : (Polynomial.X + 1 : Polynomial (ZMod 2)) *
        (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k - 1) =
        (Polynomial.X + 1 : Polynomial (ZMod 2)) *
        ∑ i ∈ Finset.range (2 ^ k), (Polynomial.X : Polynomial (ZMod 2)) ^ i := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_two_pow)]
      have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k) =
          (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k) + 1 := by
        simpa using add_pow_char_pow (Polynomial.X : Polynomial (ZMod 2)) 1 2 k
      have h2 : (Polynomial.X + 1 : Polynomial (ZMod 2)) *
          ∑ i ∈ Finset.range (2 ^ k), (Polynomial.X : Polynomial (ZMod 2)) ^ i =
          (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k) + 1 := by
        have hgeom := geom_sum_mul (Polynomial.X : Polynomial (ZMod 2)) (2 ^ k)
        have hsub : (Polynomial.X : Polynomial (ZMod 2)) - 1 = Polynomial.X + 1 := by
          ext n; simp [sub_eq_add_neg]
        have hsub2 : (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k) - 1 =
            (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k) + 1 := by
          ext n; simp [sub_eq_add_neg]
        rw [hsub, hsub2] at hgeom
        rw [mul_comm, hgeom]
      rw [h1, h2]
    have hne : (Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro h
      have := congrArg (fun p => p.coeff 1) h
      simp [Polynomial.coeff_one] at this
    exact mul_left_cancel₀ hne hmul
  have hcoeff := congrArg (fun p => p.coeff x) hpoly
  rw [Polynomial.coeff_X_add_one_pow, Polynomial.finsetSum_coeff] at hcoeff
  have hlt : x < 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  simp only [Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hlt)] at hcoeff
  rw [Nat.odd_iff]
  have hmod : (((2 ^ k - 1).choose x : ℕ) : ZMod 2) = 1 := by simpa using hcoeff
  have := congrArg ZMod.val hmod
  simpa [ZMod.val_natCast, ZMod.val_one] using this

lemma dyadic_shell_on_first_quad {k : ℕ} (_hk : 1 ≤ k) {x y : ℕ}
    (hxy : x + y = 2 ^ k - 1) : ((x : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k - 1) := by
  rw [mem_onAfter_outer_shell (2 ^ k - 1) x y hxy]
  exact odd_choose_two_pow_sub_one k x (by omega)

lemma dyadic_shell_on {k : ℕ} (hk : 1 ≤ k) {p : Site}
    (hp : (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) p = 2 ^ k - 1) : p ∈ onAfter (2 ^ k - 1) := by
  rcases p with ⟨x, y⟩
  have hB : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  dsimp only at hp
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · lift x to ℕ using hx
      lift y to ℕ using hy
      exact dyadic_shell_on_first_quad hk (by omega)
    · by_cases hxy : 0 ≤ x + y
      · -- (x, y) with x ≥ 0, y < 0, x + y ≥ 0: apply rot6 -> (-y, x + y) in first quad
        rw [← rot6_mem_onAfter]
        set a := (-y).toNat
        set b := (x + y).toNat
        have ha : (a : ℤ) = -y := Int.toNat_of_nonneg (by omega)
        have hb : (b : ℤ) = x + y := Int.toNat_of_nonneg hxy
        rw [← ha, ← hb]
        exact dyadic_shell_on_first_quad hk (by omega)
      · -- x ≥ 0, y < 0, x + y < 0: apply neg then rot6 -> (x + y, -x)? Wait: neg gives (-x, -y) with -y > 0, -x ≤ 0, -x-y > 0
        rw [← neg_mem_onAfter, ← refl1_mem_onAfter]
        -- refl1 (-x, -y) = (x, -x - y) in first quad!
        set a := x.toNat
        set b := (-x - y).toNat
        have ha : (a : ℤ) = x := Int.toNat_of_nonneg hx
        have hb : (b : ℤ) = -x - y := Int.toNat_of_nonneg (by omega)
        have hstep : (- -x, -x + -y) = ((a : ℤ), (b : ℤ)) := by ext <;> omega
        rw [hstep]
        exact dyadic_shell_on_first_quad hk (by omega)
  · by_cases hy : 0 ≤ y
    · by_cases hxy : 0 ≤ x + y
      · -- x < 0, y ≥ 0, x + y ≥ 0: refl1 (x, y) = (-x, x + y) in first quad
        rw [← refl1_mem_onAfter]
        set a := (-x).toNat
        set b := (x + y).toNat
        have ha : (a : ℤ) = -x := Int.toNat_of_nonneg (by omega)
        have hb : (b : ℤ) = x + y := Int.toNat_of_nonneg hxy
        rw [← ha, ← hb]
        exact dyadic_shell_on_first_quad hk (by omega)
      · -- x < 0, y ≥ 0, x + y < 0: swap then rot6 -> (-x, x+y)? No: rot6 (-x, -y) = (y, -x-y)
        rw [← neg_mem_onAfter, ← rot6_mem_onAfter]
        set a := y.toNat
        set b := (-x - y).toNat
        have ha : (a : ℤ) = y := Int.toNat_of_nonneg hy
        have hb : (b : ℤ) = -x - y := Int.toNat_of_nonneg (by omega)
        have hstep : (- -y, -x + -y) = ((a : ℤ), (b : ℤ)) := by ext <;> omega
        rw [hstep]
        exact dyadic_shell_on_first_quad hk (by omega)
    · -- x < 0, y < 0: neg gives (-x, -y) in first quad
      rw [← neg_mem_onAfter]
      set a := (-x).toNat
      set b := (-y).toNat
      have ha : (a : ℤ) = -x := Int.toNat_of_nonneg (by omega)
      have hb : (b : ℤ) = -y := Int.toNat_of_nonneg (by omega)
      rw [← ha, ← hb]
      exact dyadic_shell_on_first_quad hk (by omega)

lemma dyadic_noncorner_off_first_quad {k : ℕ} (hk : 1 ≤ k) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 2 ^ k) (t : ℕ) :
    ((x : ℤ), (y : ℤ)) ∉ onAfter t := by
  by_cases ht : t < 2 ^ k - 1
  · intro h
    have := hexNorm_le_of_mem_onAfter h
    dsimp only at this
    omega
  · refine not_mem_onAfter_of_two_neighbors (t := 2 ^ k - 1) ?_ ?_ t (by omega)
    · intro h
      have := hexNorm_le_of_mem_onAfter h
      dsimp only at this
      omega
    · have hsub : {(((x - 1 : ℕ) : ℤ), (y : ℤ)), ((x : ℤ), ((y - 1 : ℕ) : ℤ))} ⊆
          neighbors ((x : ℤ), (y : ℤ)) ∩ onAfter (2 ^ k - 1) := by
        intro q hq
        rw [mem_insert, mem_singleton] at hq
        rw [mem_inter]
        rcases hq with rfl | rfl
        · refine ⟨?_, dyadic_shell_on_first_quad hk (by omega)⟩
          rw [mem_neighbors_iff]; right; left
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          exact Prod.ext (by omega) rfl
        · refine ⟨?_, dyadic_shell_on_first_quad hk (by omega)⟩
          rw [mem_neighbors_iff]; right; right; right; left
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          exact Prod.ext rfl (by omega)
      have hne : (((x - 1 : ℕ) : ℤ), (y : ℤ)) ≠ ((x : ℤ), ((y - 1 : ℕ) : ℤ)) := by
        intro h; simp at h; omega
      calc 2 = ({(((x - 1 : ℕ) : ℤ), (y : ℤ)), ((x : ℤ), ((y - 1 : ℕ) : ℤ))} : Finset Site).card :=
              (card_pair hne).symm
        _ ≤ (neighbors ((x : ℤ), (y : ℤ)) ∩ onAfter (2 ^ k - 1)).card := card_le_card hsub

lemma dyadic_noncorner_off {k : ℕ} (hk : 1 ≤ k) {p : Site}
    (hnorm : (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) p = 2 ^ k) (hnc : ¬ (fun (B : ℕ) (p : Site) => p = ((B : ℤ), 0) ∨ p = (0, (B : ℤ)) ∨ p = (-(B : ℤ), (B : ℤ)) ∨
  p = (-(B : ℤ), 0) ∨ p = (0, -(B : ℤ)) ∨ p = ((B : ℤ), -(B : ℤ))) (2 ^ k) p) (t : ℕ) :
    p ∉ onAfter t := by
  rcases p with ⟨x, y⟩
  set B := 2 ^ k
  have hB : 2 ≤ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  dsimp only at hnorm
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · lift x to ℕ using hx
      lift y to ℕ using hy
      have hsum : x + y = B := by omega
      have hx0 : 0 < x := by
        by_contra h; apply hnc; right; left; ext <;> dsimp <;> omega
      have hy0 : 0 < y := by
        by_contra h; apply hnc; left; ext <;> dsimp <;> omega
      exact dyadic_noncorner_off_first_quad hk hx0 hy0 hsum t
    · by_cases hxy : 0 ≤ x + y
      · rw [← rot6_mem_onAfter]
        set a := (-y).toNat
        set b := (x + y).toNat
        have ha : (a : ℤ) = -y := Int.toNat_of_nonneg (by omega)
        have hb : (b : ℤ) = x + y := Int.toNat_of_nonneg hxy
        have hsum : a + b = B := by omega
        rw [← ha, ← hb]
        have hb0 : 0 < b := by
          by_contra h; apply hnc; right; right; right; right; right; ext <;> dsimp <;> omega
        exact dyadic_noncorner_off_first_quad hk (by omega) hb0 hsum t
      · rw [← neg_mem_onAfter, ← refl1_mem_onAfter]
        set a := x.toNat
        set b := (-x - y).toNat
        have ha : (a : ℤ) = x := Int.toNat_of_nonneg hx
        have hb : (b : ℤ) = -x - y := Int.toNat_of_nonneg (by omega)
        have hsum : a + b = B := by omega
        have hstep : (- -x, -x + -y) = ((a : ℤ), (b : ℤ)) := by ext <;> omega
        rw [hstep]
        have ha0 : 0 < a := by
          by_contra h; apply hnc; right; right; right; right; left; ext <;> dsimp <;> omega
        exact dyadic_noncorner_off_first_quad hk ha0 (by omega) hsum t
  · by_cases hy : 0 ≤ y
    · by_cases hxy : 0 ≤ x + y
      · rw [← refl1_mem_onAfter]
        set a := (-x).toNat
        set b := (x + y).toNat
        have ha : (a : ℤ) = -x := Int.toNat_of_nonneg (by omega)
        have hb : (b : ℤ) = x + y := Int.toNat_of_nonneg hxy
        have hsum : a + b = B := by omega
        rw [← ha, ← hb]
        have hb0 : 0 < b := by
          by_contra h; apply hnc; right; right; left; ext <;> dsimp <;> omega
        exact dyadic_noncorner_off_first_quad hk (by omega) hb0 hsum t
      · rw [← neg_mem_onAfter, ← rot6_mem_onAfter]
        set a := y.toNat
        set b := (-x - y).toNat
        have ha : (a : ℤ) = y := Int.toNat_of_nonneg hy
        have hb : (b : ℤ) = -x - y := Int.toNat_of_nonneg (by omega)
        have hsum : a + b = B := by omega
        have hstep : (- -y, -x + -y) = ((a : ℤ), (b : ℤ)) := by ext <;> omega
        rw [hstep]
        have ha0 : 0 < a := by
          by_contra h; apply hnc; right; right; right; left; ext <;> dsimp <;> omega
        exact dyadic_noncorner_off_first_quad hk ha0 (by omega) hsum t
    · rw [← neg_mem_onAfter]
      set a := (-x).toNat
      set b := (-y).toNat
      have ha : (a : ℤ) = -x := Int.toNat_of_nonneg (by omega)
      have hb : (b : ℤ) = -y := Int.toNat_of_nonneg (by omega)
      have hsum : a + b = B := by omega
      rw [← ha, ← hb]
      exact dyadic_noncorner_off_first_quad hk (by omega) (by omega) hsum t

lemma sampleGeneration_eq_of_bounds {n k : ℕ} (hlo : 2 ^ k < n) (hhi : n ≤ 2 ^ (k + 1)) :
    sampleGeneration n = 2 ^ (k + 1) := by
  unfold sampleGeneration
  have hc : Nat.clog 2 n = k + 1 := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow hhi
    · by_contra! h
      have hle : Nat.clog 2 n ≤ k := by omega
      have hpow : n ≤ 2 ^ k := (Nat.le_pow_clog (by decide) n).trans (Nat.pow_le_pow_right (by decide) hle)
      omega
  rw [hc]

theorem a_two_pow_add_one (n : ℕ) (hn : 1 ≤ n) : a (2 ^ n + 1) = 2 := by
  unfold a
  have hsg : sampleGeneration (2 ^ n + 1) = 2 ^ (n + 1) := by
    apply sampleGeneration_eq_of_bounds (k := n) (by omega)
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega
  rw [hsg]
  have hfilt : (Finset.range (2 ^ n + 1)).filter
      (fun x => rowSite (2 ^ n + 1) x ∈ onAfter (2 ^ (n + 1) - 1)) = ({0, 2 ^ n} : Finset ℕ) := by
    apply Finset.ext
    intro x
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    simp only [rowSite]
    have hge : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega
    constructor
    · rintro ⟨hx, hon⟩
      by_contra hne
      push Not at hne
      have hpos1 : 0 < x := by omega
      have hpos2 : 0 < 2 ^ n - x := by omega
      have hsite : ((x : ℤ), ((2 ^ n + 1 : ℕ) : ℤ) - 1 - (x : ℤ)) =
          ((x : ℤ), ((2 ^ n - x : ℕ) : ℤ)) := by ext <;> omega
      rw [hsite] at hon
      exact dyadic_noncorner_off_first_quad hn hpos1 hpos2 (by omega) _ hon
    · rintro (hx | hx)
      · subst hx
        refine ⟨by positivity, ?_⟩
        have hsite : ((0 : ℤ), ((2 ^ n + 1 : ℕ) : ℤ) - 1 - (0 : ℤ)) = ((0 : ℤ), ((2 ^ n : ℕ) : ℤ)) := by
          ext <;> omega
        rw [Nat.cast_zero, hsite, axis_y_mem_onAfter]
        exact hge
      · rw [hx]
        refine ⟨by omega, ?_⟩
        have hsite : (((2 ^ n : ℕ) : ℤ), ((2 ^ n + 1 : ℕ) : ℤ) - 1 - ((2 ^ n : ℕ) : ℤ)) =
            (((2 ^ n : ℕ) : ℤ), (0 : ℤ)) := by ext <;> omega
        rw [hsite, axis_x_mem_onAfter]
        exact hge
  rw [hfilt, card_pair (by positivity)]

/-! ### Section 2: Corner light cone, 120° cone sealing, and row decomposition -/

lemma corner_light_cone {k : ℕ} (hk : 1 ≤ k) :
    ∀ s, ∀ p : Site, 2 ^ k ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) p → p ∈ onAfter (2 ^ k + s) →
      ∃ c : Site, (fun (B : ℕ) (p : Site) => p = ((B : ℤ), 0) ∨ p = (0, (B : ℤ)) ∨ p = (-(B : ℤ), (B : ℤ)) ∨
  p = (-(B : ℤ), 0) ∨ p = (0, -(B : ℤ)) ∨ p = ((B : ℤ), -(B : ℤ))) (2 ^ k) c ∧ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) (p.1 - c.1, p.2 - c.2) ≤ s := by
  intro s
  induction s with
  | zero =>
    intro p hnorm hp
    have hle := hexNorm_le_of_mem_onAfter hp
    have heq : (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) p = 2 ^ k := by omega
    by_contra hnc
    push Not at hnc
    have : ¬ (fun (B : ℕ) (p : Site) => p = ((B : ℤ), 0) ∨ p = (0, (B : ℤ)) ∨ p = (-(B : ℤ), (B : ℤ)) ∨
  p = (-(B : ℤ), 0) ∨ p = (0, -(B : ℤ)) ∨ p = ((B : ℤ), -(B : ℤ))) (2 ^ k) p := by
      intro hc
      have := hnc p hc
      have h0 : (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) (p.1 - p.1, p.2 - p.2) = 0 := by simp
      omega
    exact dyadic_noncorner_off hk heq this _ hp
  | succ s ih =>
    intro p hnorm hp
    rw [show 2 ^ k + (s + 1) = (2 ^ k + s) + 1 by omega] at hp
    rcases mem_next_iff.mp hp with hp' | hcard
    · obtain ⟨c, hc, hdist⟩ := ih p hnorm hp'
      exact ⟨c, hc, by omega⟩
    · by_cases heq : (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) p = 2 ^ k
      · by_cases hc : (fun (B : ℕ) (p : Site) => p = ((B : ℤ), 0) ∨ p = (0, (B : ℤ)) ∨ p = (-(B : ℤ), (B : ℤ)) ∨
  p = (-(B : ℤ), 0) ∨ p = (0, -(B : ℤ)) ∨ p = ((B : ℤ), -(B : ℤ))) (2 ^ k) p
        · exact ⟨p, hc, by simp⟩
        · exact absurd hp (dyadic_noncorner_off hk heq hc _)
      · obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (neighbors p ∩ onAfter (2 ^ k + s)).card)
        rw [mem_inter] at hq
        have hqnorm : 2 ^ k ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) q := by
          have := (hexNorm_sub_neighbor hq.1).2
          omega
        obtain ⟨c, hc, hdist⟩ := ih q hqnorm hq.2
        refine ⟨c, hc, ?_⟩
        have hnb := hq.1
        rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        rcases c with ⟨cx, cy⟩
        rw [mem_neighbors_iff] at hnb
        simp only [Prod.mk.injEq] at hnb
        dsimp only at hdist ⊢
        rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          omega

lemma middle_triangle_delay {k s : ℕ} (hk : 1 ≤ k) (hs : s < 2 ^ k)
    {x y : ℤ} (hx0 : 0 < x) (hxB : x < ((2 ^ k : ℕ) : ℤ)) (hy0 : 0 < y) (hyB : y < ((2 ^ k : ℕ) : ℤ))
    (hxy : ((2 ^ k : ℕ) : ℤ) < x + y) (hon : (x, y) ∈ onAfter (2 ^ k + s)) :
    x ≤ s ∨ y ≤ s := by
  set B := 2 ^ k
  have hnorm : B ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) (x, y) := by dsimp only; omega
  obtain ⟨c, hc, hdist⟩ := corner_light_cone hk s (x, y) hnorm hon
  
  dsimp only at hdist
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hdist <;> omega

lemma ray_y_iff {k s x : ℕ} (hk : 1 ≤ k) (hs : s < 2 ^ k) :
    ((x : ℤ), ((2 ^ k : ℕ) : ℤ)) ∈ onAfter (2 ^ k + s) ↔ x ≤ s := by
  set B := 2 ^ k
  have hB2 : 2 ≤ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  constructor
  · intro hon
    have hnorm : B ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) ((x : ℤ), (B : ℤ)) := by dsimp only; omega
    obtain ⟨c, hc, hdist⟩ := corner_light_cone hk s ((x : ℤ), (B : ℤ)) hnorm hon
    
    dsimp only at hdist
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hdist <;> omega
  · intro hxs
    suffices h : ∀ u : ℕ, u < B → ((u : ℤ), (B : ℤ)) ∈ onAfter (B + u) by
      exact onAfter_mono (by omega) (h x (by omega))
    intro u
    induction u with
    | zero =>
      intro _
      simpa using (axis_y_mem_onAfter B B).mpr le_rfl
    | succ u ih =>
      intro hu
      rw [show B + (u + 1) = (B + u) + 1 by omega, show onAfter (B + u + 1) = next (onAfter (B + u)) from rfl, mem_next_iff]
      right
      have hsub : neighbors (((u + 1 : ℕ) : ℤ), (B : ℤ)) ∩ onAfter (B + u) =
          {((u : ℤ), (B : ℤ))} := by
        ext ⟨a, b⟩
        simp only [mem_inter, mem_neighbors_iff, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hnb, hon⟩
          rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exfalso
            have hnorm : B ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) (((u + 1 : ℕ) : ℤ) + 1, (B : ℤ)) := by dsimp only; omega
            obtain ⟨c, hc, hd⟩ := corner_light_cone hk u _ hnorm hon
            dsimp only at hd
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hd <;> omega
          · omega
          · exfalso
            have hnorm : B ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) (((u + 1 : ℕ) : ℤ), (B : ℤ) + 1) := by dsimp only; omega
            obtain ⟨c, hc, hd⟩ := corner_light_cone hk u _ hnorm hon
            dsimp only at hd
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hd <;> omega
          · exfalso
            by_cases hu0 : u = 0
            · subst hu0
              have hsite : (((0 + 1 : ℕ) : ℤ), (B : ℤ) - 1) = (((1 : ℕ) : ℤ), ((B - 1 : ℕ) : ℤ)) := by
                ext <;> omega
              rw [hsite] at hon
              exact dyadic_noncorner_off_first_quad hk (by omega) (by omega) (by show 1 + (B - 1) = 2 ^ k; omega) _ hon
            · have := middle_triangle_delay hk (by omega : u < 2 ^ k) (by omega) (by show ((u + 1 : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
                (by omega) (by show (B : ℤ) - 1 < ((2 ^ k : ℕ) : ℤ); omega) (by show ((2 ^ k : ℕ) : ℤ) < ((u + 1 : ℕ) : ℤ) + ((B : ℤ) - 1); omega) hon
              omega
          · exfalso
            by_cases hlast : u + 2 = B
            · have hnorm : B ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) (((u + 1 : ℕ) : ℤ) + 1, (B : ℤ) - 1) := by dsimp only; omega
              obtain ⟨c, hc, hd⟩ := corner_light_cone hk u _ hnorm hon
              dsimp only at hd
              rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hd <;> omega
            · have := middle_triangle_delay hk (by omega : u < 2 ^ k) (by omega) (by show ((u + 1 : ℕ) : ℤ) + 1 < ((2 ^ k : ℕ) : ℤ); omega)
                (by omega) (by show (B : ℤ) - 1 < ((2 ^ k : ℕ) : ℤ); omega) (by show ((2 ^ k : ℕ) : ℤ) < ((u + 1 : ℕ) : ℤ) + 1 + ((B : ℤ) - 1); omega) hon
              omega
          · exfalso
            have hnorm : B ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) (((u + 1 : ℕ) : ℤ) - 1, (B : ℤ) + 1) := by dsimp only; omega
            obtain ⟨c, hc, hd⟩ := corner_light_cone hk u _ hnorm hon
            dsimp only at hd
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hd <;> omega
        · rintro ⟨rfl, rfl⟩
          refine ⟨?_, ih (by omega)⟩
          right; left; omega
      rw [hsub]
      simp

lemma ray_x_iff {k s y : ℕ} (hk : 1 ≤ k) (hs : s < 2 ^ k) :
    (((2 ^ k : ℕ) : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k + s) ↔ y ≤ s := by
  rw [← swap_mem_onAfter]
  exact ray_y_iff hk hs

lemma cone_sealing {k : ℕ} (hk : 1 ≤ k) :
    ∀ s < 2 ^ k, ∀ x y : ℤ, 0 ≤ y → 0 ≤ x + y →
      ((x, ((2 ^ k : ℕ) : ℤ) + y) ∈ onAfter (2 ^ k + s) ↔ (x, y) ∈ onAfter s) := by
  set B := 2 ^ k
  intro s
  induction s with
  | zero =>
    intro _ x y hy hxy
    simp only [Nat.add_zero, onAfter, mem_singleton, Prod.mk.injEq]
    constructor
    · intro hon
      have hnorm : B ≤ (fun (p : Site) => max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)) (x, (B : ℤ) + y) := by dsimp only; omega
      obtain ⟨c, hc, hd⟩ := corner_light_cone hk 0 _ hnorm hon
      dsimp only at hd
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hd <;> omega
    · rintro ⟨rfl, rfl⟩
      simpa using (axis_y_mem_onAfter B B).mpr le_rfl
  | succ s ih =>
    intro hs x y hy hxy
    by_cases hy0 : y = 0
    · subst hy0
      lift x to ℕ using (by omega)
      simp only [add_zero]
      rw [ray_y_iff hk hs, axis_x_mem_onAfter]
    · by_cases hxy0 : x + y = 0
      · rw [← refl1_mem_onAfter, ← refl1_mem_onAfter (s + 1)]
        lift y to ℕ using hy
        have hx : x = -(y : ℤ) := by omega
        subst hx
        simp only [neg_neg, neg_add_cancel]
        have hstep : ((y : ℤ), -(y : ℤ) + ((B : ℤ) + (y : ℤ))) = ((y : ℤ), (B : ℤ)) := by
          ext <;> omega
        rw [hstep, ray_y_iff hk hs, axis_x_mem_onAfter]
      · rw [show B + (s + 1) = (B + s) + 1 by omega]
        simp only [onAfter, mem_next_iff, ih (by omega) x y hy hxy]
        have hcard : (neighbors (x, (B : ℤ) + y) ∩ onAfter (B + s)).card =
            (neighbors (x, y) ∩ onAfter s).card := by
          refine Finset.card_bij (fun q _ => (q.1, q.2 - (B : ℤ))) ?_ ?_ ?_
          · intro ⟨a, b⟩ hq
            rw [mem_inter] at hq ⊢
            have hnb := hq.1
            rw [mem_neighbors_iff] at hnb ⊢
            simp only [Prod.mk.injEq] at hnb ⊢
            refine ⟨by rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, ?_⟩
            have h1 : 0 ≤ b - (B : ℤ) := by
              rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            have h2 : 0 ≤ a + (b - (B : ℤ)) := by
              rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            rw [← ih (by omega) a (b - (B : ℤ)) h1 h2]
            simpa [add_sub_cancel] using hq.2
          · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            ext <;> omega
          · intro ⟨a, b⟩ hq
            rw [mem_inter] at hq
            have hnb := hq.1
            rw [mem_neighbors_iff] at hnb
            simp only [Prod.mk.injEq] at hnb
            refine ⟨(a, (B : ℤ) + b), ?_, by ext <;> omega⟩
            rw [mem_inter]
            have h1 : 0 ≤ b := by
              rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            have h2 : 0 ≤ a + b := by
              rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            refine ⟨?_, (ih (by omega) a b h1 h2).mpr hq.2⟩
            rw [mem_neighbors_iff]
            simp only [Prod.mk.injEq]
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        rw [hcard]

lemma a_add_long {k r : ℕ} (hk : 1 ≤ k) (hrpos : 0 < r) (hrB : r ≤ 2 ^ k) :
    a (2 ^ k + r) = 2 * ((Finset.range r).filter (fun x => rowSite r x ∈ onAfter (2 ^ k - 1))).card + (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) (2 ^ k) r := by
  have hB : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hsg1 : sampleGeneration (2 ^ k + r) = 2 ^ (k + 1) :=
    sampleGeneration_eq_of_bounds (by omega) (by rw [pow_succ]; omega)
  have htime : 2 ^ (k + 1) - 1 = 2 * 2 ^ k - 1 := by rw [pow_succ]; omega
  unfold a
  dsimp only
  rw [hsg1, htime]
  have hsplit : Finset.range (2 ^ k + r) =
      (Finset.range r ∪ Finset.Ico r (2 ^ k)) ∪ Finset.Ico (2 ^ k) (2 ^ k + r) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range r) (Finset.Ico r (2 ^ k)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  have hdisj2 : Disjoint (Finset.range r ∪ Finset.Ico r (2 ^ k)) (Finset.Ico (2 ^ k) (2 ^ k + r)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hleft : ((Finset.range r).filter (fun x => rowSite (2 ^ k + r) x ∈ onAfter (2 * 2 ^ k - 1))).card =
      ((Finset.range r).filter (fun x => rowSite r x ∈ onAfter (2 ^ k - 1))).card := by
    congr 1; apply Finset.ext; intro x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
    simp only [rowSite]
    constructor <;> rintro ⟨hx, hon⟩ <;> refine ⟨hx, ?_⟩
    · have hsite : ((x : ℤ), ((2 ^ k + r : ℕ) : ℤ) - 1 - (x : ℤ)) =
          ((x : ℤ), ((2 ^ k : ℕ) : ℤ) + ((r : ℤ) - 1 - (x : ℤ))) := by apply Prod.ext <;> dsimp <;> omega
      rw [hsite, show 2 * 2 ^ k - 1 = 2 ^ k + (2 ^ k - 1) by omega] at hon
      exact (cone_sealing hk (2 ^ k - 1) (by omega) (x : ℤ) ((r : ℤ) - 1 - (x : ℤ))
        (by omega) (by omega)).mp hon
    · have hsite : ((x : ℤ), ((2 ^ k + r : ℕ) : ℤ) - 1 - (x : ℤ)) =
          ((x : ℤ), ((2 ^ k : ℕ) : ℤ) + ((r : ℤ) - 1 - (x : ℤ))) := by apply Prod.ext <;> dsimp <;> omega
      rw [hsite, show 2 * 2 ^ k - 1 = 2 ^ k + (2 ^ k - 1) by omega]
      exact (cone_sealing hk (2 ^ k - 1) (by omega) (x : ℤ) ((r : ℤ) - 1 - (x : ℤ))
        (by omega) (by omega)).mpr hon
  have hright : ((Finset.Ico (2 ^ k) (2 ^ k + r)).filter (fun x => rowSite (2 ^ k + r) x ∈ onAfter (2 * 2 ^ k - 1))).card =
      ((Finset.range r).filter (fun x => rowSite r x ∈ onAfter (2 ^ k - 1))).card := by
    set B := 2 ^ k
    refine Finset.card_bij (fun x _ => B + r - 1 - x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      simp only [rowSite] at hx ⊢
      refine ⟨by omega, ?_⟩
      rw [← swap_mem_onAfter] at hx
      have hsite : (((B + r : ℕ) : ℤ) - 1 - (x : ℤ), (x : ℤ)) =
          (((B + r - 1 - x : ℕ) : ℤ), (B : ℤ) + ((r : ℤ) - 1 - ((B + r - 1 - x : ℕ) : ℤ))) := by
        apply Prod.ext <;> (dsimp; omega)
      rw [hsite, show 2 * B - 1 = B + (B - 1) by omega] at hx
      exact (cone_sealing hk (B - 1) (by omega) _ _ (by omega) (by omega)).mp hx.2
    · intro x₁ hx₁ x₂ hx₂ h
      rw [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
      omega
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_range] at hy
      simp only [rowSite] at hy
      refine ⟨B + r - 1 - y, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      simp only [rowSite]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← swap_mem_onAfter]
      have hsite : (((B + r : ℕ) : ℤ) - 1 - ((B + r - 1 - y : ℕ) : ℤ), ((B + r - 1 - y : ℕ) : ℤ)) =
          ((y : ℤ), (B : ℤ) + ((r : ℤ) - 1 - (y : ℤ))) := by apply Prod.ext <;> (dsimp; omega)
      rw [hsite, show 2 * B - 1 = B + (B - 1) by omega]
      exact (cone_sealing hk (B - 1) (by omega) _ _ (by omega) (by omega)).mpr hy.2
  have hmid : ((Finset.Ico r (2 ^ k)).filter (fun x => rowSite (2 ^ k + r) x ∈ onAfter (2 * 2 ^ k - 1))).card =
      ((Finset.Ico r (2 ^ k)).filter (fun x : ℕ => ((x : ℤ), ((2 ^ k + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * 2 ^ k - 1))).card := by
    set B := 2 ^ k
    congr 1; apply Finset.ext; intro x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico]
    simp only [rowSite]
    constructor <;> rintro ⟨hx, hon⟩ <;> refine ⟨hx, ?_⟩
    · have hsite : ((x : ℤ), ((B + r : ℕ) : ℤ) - 1 - (x : ℤ)) =
          ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) := Prod.ext rfl (by omega)
      rwa [← hsite]
    · have hsite : ((x : ℤ), ((B + r : ℕ) : ℤ) - 1 - (x : ℤ)) =
          ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) := Prod.ext rfl (by omega)
      rwa [hsite]
  rw [hleft, hright, hmid]
  omega

lemma a_add_dyadic {k r : ℕ} (hk : 1 ≤ k) (hr1 : 2 ^ (k - 1) < r) (hrB : r ≤ 2 ^ k) :
    a (2 ^ k + r) = 2 * a r + (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) (2 ^ k) r := by
  have hsg2 : sampleGeneration r = 2 ^ k := by
    have hpow : 2 ^ (k - 1 + 1) = 2 ^ k := by rw [Nat.sub_add_cancel hk]
    exact hpow ▸ sampleGeneration_eq_of_bounds (k := k - 1) hr1 (by rw [hpow]; exact hrB)
  rw [a_add_long (r := r) hk (Nat.lt_of_le_of_lt (Nat.zero_le _) hr1) hrB]
  unfold a
  rw [hsg2]

/-! ### Section 3: Front Pascal mod 2 on `T_mid(B)` and sealed walls at `x = H`, `y = H` -/

lemma front_pascal {k : ℕ} (hk : 2 ≤ k) :
    ∀ s, 1 ≤ s → s ≤ 2 ^ (k - 1) → ∀ d < s,
      (((s : ℤ), ((2 ^ k - d : ℕ) : ℤ)) ∈ onAfter (2 ^ k + s) ↔ Odd ((s - 1).choose d)) := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hH2 : 2 ≤ H := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk1 : 1 ≤ k := by omega
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro _ hs d hd
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.sub_zero, Nat.choose_zero_right, odd_one, iff_true]
      exact (ray_y_iff hk1 (by omega : s + 1 < 2 ^ k)).mpr le_rfl
    · have hs1 : 1 ≤ s := by omega
      have hoff : (((s + 1 : ℕ) : ℤ), ((B - d : ℕ) : ℤ)) ∉ onAfter (B + s) := by
        intro hon
        have hdel := middle_triangle_delay hk1 (by omega : s < 2 ^ k)
          (by omega) (by show ((s + 1 : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
          (by omega) (by show ((B - d : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
          (by show ((2 ^ k : ℕ) : ℤ) < ((s + 1 : ℕ) : ℤ) + ((B - d : ℕ) : ℤ); omega) hon
        omega
      rw [show B + (s + 1) = (B + s) + 1 by omega,
        show onAfter (B + s + 1) = next (onAfter (B + s)) from rfl,
        mem_next_iff, or_iff_right hoff]
      have hsub : neighbors (((s + 1 : ℕ) : ℤ), ((B - d : ℕ) : ℤ)) ∩ onAfter (B + s) =
          {((s : ℤ), ((B - d : ℕ) : ℤ)), ((s : ℤ), ((B - (d - 1) : ℕ) : ℤ))} ∩ onAfter (B + s) := by
        ext ⟨a, b⟩
        simp only [mem_inter, mem_neighbors_iff, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hnb, hon⟩
          refine ⟨?_, hon⟩
          rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exfalso
            have := middle_triangle_delay hk1 (by omega : s < 2 ^ k)
              (by omega) (by show ((s + 1 : ℕ) : ℤ) + 1 < ((2 ^ k : ℕ) : ℤ); omega)
              (by omega) (by show ((B - d : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
              (by show ((2 ^ k : ℕ) : ℤ) < ((s + 1 : ℕ) : ℤ) + 1 + ((B - d : ℕ) : ℤ); omega) hon
            omega
          · left; omega
          · exfalso
            by_cases hd1 : d = 1
            · subst hd1
              have hsite : (((s + 1 : ℕ) : ℤ), ((B - 1 : ℕ) : ℤ) + 1) = (((s + 1 : ℕ) : ℤ), (B : ℤ)) :=
                Prod.ext rfl (by omega)
              rw [hsite, ray_y_iff hk1 (by omega : s < 2 ^ k)] at hon
              omega
            · have := middle_triangle_delay hk1 (by omega : s < 2 ^ k)
                (by omega) (by show ((s + 1 : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
                (by omega) (by show ((B - d : ℕ) : ℤ) + 1 < ((2 ^ k : ℕ) : ℤ); omega)
                (by show ((2 ^ k : ℕ) : ℤ) < ((s + 1 : ℕ) : ℤ) + (((B - d : ℕ) : ℤ) + 1); omega) hon
              omega
          · exfalso
            by_cases hds : d = s
            · rw [hds] at hon
              have hsite : (((s + 1 : ℕ) : ℤ), ((B - s : ℕ) : ℤ) - 1) = (((s + 1 : ℕ) : ℤ), ((B - s - 1 : ℕ) : ℤ)) :=
                Prod.ext rfl (by omega)
              rw [hsite] at hon
              exact dyadic_noncorner_off_first_quad hk1 (by omega) (by omega) (by show s + 1 + (B - s - 1) = 2 ^ k; omega) _ hon
            · have := middle_triangle_delay hk1 (by omega : s < 2 ^ k)
                (by omega) (by show ((s + 1 : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
                (by omega) (by show ((B - d : ℕ) : ℤ) - 1 < ((2 ^ k : ℕ) : ℤ); omega)
                (by show ((2 ^ k : ℕ) : ℤ) < ((s + 1 : ℕ) : ℤ) + (((B - d : ℕ) : ℤ) - 1); omega) hon
              omega
          · exfalso
            have := middle_triangle_delay hk1 (by omega : s < 2 ^ k)
              (by omega) (by show ((s + 1 : ℕ) : ℤ) + 1 < ((2 ^ k : ℕ) : ℤ); omega)
              (by omega) (by show ((B - d : ℕ) : ℤ) - 1 < ((2 ^ k : ℕ) : ℤ); omega)
              (by show ((2 ^ k : ℕ) : ℤ) < ((s + 1 : ℕ) : ℤ) + 1 + (((B - d : ℕ) : ℤ) - 1); omega) hon
            omega
          · right; omega
        · rintro ⟨hpair, hon⟩
          refine ⟨?_, hon⟩
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · right; left; omega
          · right; right; right; right; right; omega
      rw [hsub, card_pair_inter_eq_one (by intro h; simp at h; omega)]
      have h2 := ih hs1 (by omega) (d - 1) (by omega)
      by_cases hds : d = s
      · rw [hds] at h2 ⊢
        have h1 : ((s : ℤ), ((B - s : ℕ) : ℤ)) ∉ onAfter (B + s) :=
          dyadic_noncorner_off_first_quad hk1 (by omega) (by omega) (by show s + (B - s) = 2 ^ k; omega) _
        have h2' : ((s : ℤ), ((B - (s - 1) : ℕ) : ℤ)) ∈ onAfter (B + s) := by
          rw [h2]; simp
        simp [h1, h2']
      · have h1 := ih hs1 (by omega) d (by omega)
        rw [h1, h2]
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.odd_add, ← Nat.not_odd_iff_even]
        tauto

lemma wall_x_on {k : ℕ} (hk : 2 ≤ k) {y : ℕ} (hlo : 2 ^ (k - 1) < y) (hhi : y ≤ 2 ^ k) :
    (((2 ^ (k - 1) : ℕ) : ℤ), (y : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1)) := by
  have hBH : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hH1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hfp := front_pascal hk (2 ^ (k - 1)) hH1 le_rfl (2 ^ k - y) (by omega)
  have heq : 2 ^ k - (2 ^ k - y) = y := by omega
  rw [heq] at hfp
  exact hfp.mpr (odd_choose_two_pow_sub_one (k - 1) (2 ^ k - y) (by omega))

lemma wall_y_on {k : ℕ} (hk : 2 ≤ k) {x : ℕ} (hlo : 2 ^ (k - 1) < x) (hhi : x ≤ 2 ^ k) :
    ((x : ℤ), ((2 ^ (k - 1) : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1)) := by
  rw [← swap_mem_onAfter]
  exact wall_x_on hk hlo hhi

lemma square_int_empty {k : ℕ} (hk : 2 ≤ k) {u v : ℕ}
    (hu1 : 1 ≤ u) (huH : u < 2 ^ (k - 1)) (hv1 : 1 ≤ v) (hvH : v < 2 ^ (k - 1)) :
    (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∉ onAfter (2 ^ k + 2 ^ (k - 1)) := by
  have hBH : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  intro hon
  have := middle_triangle_delay (by omega : 1 ≤ k) (by omega : 2 ^ (k - 1) < 2 ^ k)
    (by omega) (by show ((2 ^ (k - 1) + u : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
    (by omega) (by show ((2 ^ (k - 1) + v : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
    (by show ((2 ^ k : ℕ) : ℤ) < ((2 ^ (k - 1) + u : ℕ) : ℤ) + ((2 ^ (k - 1) + v : ℕ) : ℤ); omega) hon
  omega

lemma square_border_u1_off {k : ℕ} (hk : 2 ≤ k) {v : ℕ}
    (hv1 : 1 ≤ v) (hvH : v < 2 ^ (k - 1)) (t : ℕ) :
    (((2 ^ (k - 1) + 1 : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∉ onAfter t := by
  set H := 2 ^ (k - 1)
  have hBH : 2 ^ k = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hH2 : 2 ≤ H := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases ht : t < 2 ^ k + H
  · intro hon
    exact square_int_empty hk (by omega) (by omega) hv1 hvH (onAfter_mono (by omega) hon)
  · refine not_mem_onAfter_of_two_neighbors (t := 2 ^ k + H)
      (square_int_empty hk (by omega) (by omega) hv1 hvH) ?_ t (by omega)
    have hsub : {((H : ℤ), ((H + v : ℕ) : ℤ)), ((H : ℤ), ((H + v + 1 : ℕ) : ℤ))} ⊆
        neighbors (((H + 1 : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) ∩ onAfter (2 ^ k + H) := by
      intro q hq
      rw [mem_insert, mem_singleton] at hq
      rw [mem_inter]
      rcases hq with rfl | rfl
      · refine ⟨?_, wall_x_on hk (by omega) (by omega)⟩
        rw [mem_neighbors_iff]; right; left; exact Prod.ext (by omega) rfl
      · refine ⟨?_, wall_x_on hk (by omega) (by omega)⟩
        rw [mem_neighbors_iff]; right; right; right; right; right; exact Prod.ext (by omega) (by omega)
    have hne : ((H : ℤ), ((H + v : ℕ) : ℤ)) ≠ ((H : ℤ), ((H + v + 1 : ℕ) : ℤ)) := by
      intro h; simp at h
    calc 2 = ({((H : ℤ), ((H + v : ℕ) : ℤ)), ((H : ℤ), ((H + v + 1 : ℕ) : ℤ))} : Finset Site).card :=
            (card_pair hne).symm
      _ ≤ _ := card_le_card hsub

lemma square_border_v1_off {k : ℕ} (hk : 2 ≤ k) {u : ℕ}
    (hu1 : 1 ≤ u) (huH : u < 2 ^ (k - 1)) (t : ℕ) :
    (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + 1 : ℕ) : ℤ)) ∉ onAfter t := by
  rw [← swap_mem_onAfter]
  exact square_border_u1_off hk hu1 huH t

/-! ### Section 4: Sealed square `Q_B`, bottom-half sealing, and Theorem 2 -/

lemma square_delay {k : ℕ} (hk : 2 ≤ k) :
    ∀ s < 2 ^ (k - 1), ∀ u v : ℕ, 1 ≤ u → u < 2 ^ (k - 1) → 1 ≤ v → v < 2 ^ (k - 1) →
      max u v + s ≤ 2 ^ (k - 1) →
      (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∉ onAfter (2 ^ k + 2 ^ (k - 1) + s) := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hk1 : 1 ≤ k := by omega
  intro s
  induction s with
  | zero =>
    intro _ u v hu1 huH hv1 hvH _
    rw [Nat.add_zero]
    exact square_int_empty hk hu1 huH hv1 hvH
  | succ s ih =>
    intro hs u v hu1 huH hv1 hvH hmax
    by_cases hu : u = 1
    · subst hu; exact square_border_u1_off hk hv1 hvH _
    by_cases hv : v = 1
    · subst hv; exact square_border_v1_off hk hu1 huH _
    intro hon
    rw [show B + H + (s + 1) = (B + H + s) + 1 by omega,
      show onAfter (B + H + s + 1) = next (onAfter (B + H + s)) from rfl,
      mem_next_iff] at hon
    rcases hon with hon' | hcard
    · exact ih (by omega) u v hu1 huH hv1 hvH (by omega) hon'
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
      rw [mem_inter] at hq
      rcases q with ⟨a, b⟩
      have hnb := hq.1
      rw [mem_neighbors_iff] at hnb
      simp only [Prod.mk.injEq] at hnb
      have check_pt : ∀ u' v' : ℕ, 1 ≤ u' → u' ≤ H → 1 ≤ v' → v' ≤ H →
          max u' v' + s ≤ H →
          (((H + u' : ℕ) : ℤ), ((H + v' : ℕ) : ℤ)) ∉ onAfter (B + H + s) := by
        intro u' v' hu'1 hu'H hv'1 hv'H hm
        by_cases hu'eq : u' = H
        · subst hu'eq
          have hs0 : s = 0 := by omega
          subst hs0
          have hsite : (((H + H : ℕ) : ℤ), ((H + v' : ℕ) : ℤ)) = ((B : ℤ), ((H + v' : ℕ) : ℤ)) :=
            Prod.ext (by omega) rfl
          rw [hsite, Nat.add_zero, ray_x_iff hk1 (by omega : H < 2 ^ k)]
          omega
        · by_cases hv'eq : v' = H
          · subst hv'eq
            have hs0 : s = 0 := by omega
            subst hs0
            have hsite : (((H + u' : ℕ) : ℤ), ((H + H : ℕ) : ℤ)) = (((H + u' : ℕ) : ℤ), (B : ℤ)) :=
              Prod.ext rfl (by omega)
            rw [hsite, Nat.add_zero, ray_y_iff hk1 (by omega : H < 2 ^ k)]
            omega
          · exact ih (by omega) u' v' hu'1 (by omega) hv'1 (by omega) hm
      rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact check_pt (u + 1) v (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (u + 1) : ℕ) : ℤ) = ((H + u : ℕ) : ℤ) + 1 by omega] using hq.2)
      · exact check_pt (u - 1) v (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (u - 1) : ℕ) : ℤ) = ((H + u : ℕ) : ℤ) - 1 by omega] using hq.2)
      · exact check_pt u (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (v + 1) : ℕ) : ℤ) = ((H + v : ℕ) : ℤ) + 1 by omega] using hq.2)
      · exact check_pt u (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (v - 1) : ℕ) : ℤ) = ((H + v : ℕ) : ℤ) - 1 by omega] using hq.2)
      · exact check_pt (u + 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (u + 1) : ℕ) : ℤ) = ((H + u : ℕ) : ℤ) + 1 by omega,
                     show ((H + (v - 1) : ℕ) : ℤ) = ((H + v : ℕ) : ℤ) - 1 by omega] using hq.2)
      · exact check_pt (u - 1) (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa [show ((H + (u - 1) : ℕ) : ℤ) = ((H + u : ℕ) : ℤ) - 1 by omega,
                     show ((H + (v + 1) : ℕ) : ℤ) = ((H + v : ℕ) : ℤ) + 1 by omega] using hq.2)

lemma tmid_wave {k : ℕ} (hk : 2 ≤ k) {s u v : ℕ}
    (hs : s < 2 ^ k) (hu1 : 1 ≤ u) (huB : u < 2 ^ k) (hv1 : 1 ≤ v) (hvB : v < 2 ^ k)
    (huv : u + v = 2 ^ k + 1) :
    ((u : ℤ), (v : ℤ)) ∈ onAfter (2 ^ k + s) ↔ min u v ≤ s := by
  have hk1 : 1 ≤ k := by omega
  have hBH : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
  constructor
  · intro hon
    have hdel := middle_triangle_delay hk1 hs
      (by omega) (by show (u : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
      (by omega) (by show (v : ℤ) < ((2 ^ k : ℕ) : ℤ); omega)
      (by show ((2 ^ k : ℕ) : ℤ) < (u : ℤ) + (v : ℤ); omega) hon
    omega
  · intro hmin
    by_cases huvle : u ≤ v
    · have huH : u ≤ 2 ^ (k - 1) := by omega
      have hfp := front_pascal hk u hu1 huH (u - 1) (by omega)
      have heq : 2 ^ k - (u - 1) = v := by omega
      rw [heq, Nat.choose_self] at hfp
      exact onAfter_mono (by omega) (hfp.mpr odd_one)
    · rw [← swap_mem_onAfter]
      have hvH : v ≤ 2 ^ (k - 1) := by omega
      have hfp := front_pascal hk v hv1 hvH (v - 1) (by omega)
      have heq : 2 ^ k - (v - 1) = u := by omega
      rw [heq, Nat.choose_self] at hfp
      exact onAfter_mono (by omega) (hfp.mpr odd_one)

lemma square_bot_sealing {k : ℕ} (hk : 2 ≤ k) :
    ∀ s < 2 ^ (k - 1), ∀ u v : ℕ, 1 ≤ u → u < 2 ^ (k - 1) → 1 ≤ v → v < 2 ^ (k - 1) →
      2 ^ (k - 1) + 1 ≤ u + v →
      ((((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1) + s) ↔
        ((u : ℤ), (v : ℤ)) ∈ onAfter (2 ^ (k - 1) + s)) := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  intro s
  induction s with
  | zero =>
    intro _ u v hu1 huH hv1 hvH huv
    simp only [Nat.add_zero]
    have hL := square_int_empty hk hu1 huH hv1 hvH
    have hR : ((u : ℤ), (v : ℤ)) ∉ onAfter H := by
      intro hon
      have hdel := middle_triangle_delay hkm1 (by omega : 0 < 2 ^ (k - 1))
        (x := (u : ℤ)) (y := (v : ℤ))
        (by omega) (by show (u : ℤ) < (H : ℤ); omega)
        (by omega) (by show (v : ℤ) < (H : ℤ); omega)
        (by show (H : ℤ) < (u : ℤ) + (v : ℤ); omega)
        (by simpa using hon)
      omega
    exact iff_of_false hL hR
  | succ s ih =>
    intro hs u v hu1 huH hv1 hvH huv
    have hu2 : 2 ≤ u := by omega
    have hv2 : 2 ≤ v := by omega
    have hk3 : 2 ≤ k - 1 := by
      by_contra h
      have : k - 1 = 1 := by omega
      have : H = 2 := by show 2 ^ (k - 1) = 2; rw [this]; norm_num
      omega
    by_cases hwave_on : u + v = H + 1 ∧ min u v ≤ s
    · have hR_prev : ((u : ℤ), (v : ℤ)) ∈ onAfter (H + s) :=
        (tmid_wave hk3 (by omega : s < 2 ^ (k - 1)) hu1 huH hv1 hvH hwave_on.1).mpr hwave_on.2
      have hL_prev : (((H + u : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) ∈ onAfter (B + H + s) :=
        (ih (by omega) u v hu1 huH hv1 hvH huv).mpr hR_prev
      have hL_now : (((H + u : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) ∈ onAfter (B + H + (s + 1)) :=
        onAfter_mono (by omega) hL_prev
      have hR_now : ((u : ℤ), (v : ℤ)) ∈ onAfter (H + (s + 1)) :=
        onAfter_mono (by omega) hR_prev
      exact iff_of_true hL_now hR_now
    · rw [show B + H + (s + 1) = (B + H + s) + 1 by omega,
        show H + (s + 1) = (H + s) + 1 by omega,
        show onAfter (B + H + s + 1) = next (onAfter (B + H + s)) from rfl,
        show onAfter (H + s + 1) = next (onAfter (H + s)) from rfl,
        mem_next_iff, mem_next_iff, ih (by omega) u v hu1 huH hv1 hvH huv]
      have hcard : (neighbors (((H + u : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) ∩ onAfter (B + H + s)).card =
          (neighbors ((u : ℤ), (v : ℤ)) ∩ onAfter (H + s)).card := by
        have hpt : ∀ u' v' : ℕ, 1 ≤ u' → u' ≤ H → 1 ≤ v' → v' ≤ H →
            u' + v' < 2 * H → H ≤ u' + v' → (u' + v' = H → max u' v' + s ≤ H) →
            ((((H + u' : ℕ) : ℤ), ((H + v' : ℕ) : ℤ)) ∈ onAfter (B + H + s) ↔
              ((u' : ℤ), (v' : ℤ)) ∈ onAfter (H + s)) := by
          intro u' v' hu'1 hu'H hv'1 hv'H hlt2H huv' hdiag
          by_cases hu'eq : u' = H
          · subst hu'eq
            have hsite : (((H + H : ℕ) : ℤ), ((H + v' : ℕ) : ℤ)) = ((B : ℤ), ((H + v' : ℕ) : ℤ)) :=
              Prod.ext (by omega) rfl
            rw [hsite, show B + H + s = B + (H + s) by omega,
              ray_x_iff hk1 (by omega : H + s < 2 ^ k),
              ray_x_iff hkm1 (by omega : s < 2 ^ (k - 1))]
            omega
          · by_cases hv'eq : v' = H
            · subst hv'eq
              have hsite : (((H + u' : ℕ) : ℤ), ((H + H : ℕ) : ℤ)) = (((H + u' : ℕ) : ℤ), (B : ℤ)) :=
                Prod.ext rfl (by omega)
              rw [hsite, show B + H + s = B + (H + s) by omega,
                ray_y_iff hk1 (by omega : H + s < 2 ^ k),
                ray_y_iff hkm1 (by omega : s < 2 ^ (k - 1))]
              omega
            · by_cases hsum : u' + v' = H
              · have hL := square_delay hk s (by omega) u' v' hu'1 (by omega) hv'1 (by omega) (hdiag hsum)
                have hR := dyadic_noncorner_off_first_quad hkm1 (by omega) (by omega) hsum (H + s)
                exact iff_of_false hL hR
              · exact ih (by omega) u' v' hu'1 (by omega) hv'1 (by omega) (by omega)
        refine Finset.card_bij (fun q _ => (q.1 - (H : ℤ), q.2 - (H : ℤ))) ?_ ?_ ?_
        · intro ⟨a, b⟩ hq
          rw [mem_inter] at hq ⊢
          have hnb := hq.1
          rw [mem_neighbors_iff] at hnb ⊢
          simp only [Prod.mk.injEq] at hnb ⊢
          refine ⟨by rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, ?_⟩
          rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have heq := hpt (u + 1) v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : (((H + u : ℕ) : ℤ) + 1 - (H : ℤ), ((H + v : ℕ) : ℤ) - (H : ℤ)) = (((u + 1 : ℕ) : ℤ), (v : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ) + 1, ((H + v : ℕ) : ℤ)) = (((H + (u + 1) : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) :=
              Prod.ext (by omega) rfl
            rw [h1, ← heq, ← h2]; exact hq.2
          · have heq := hpt (u - 1) v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; omega)
            have h1 : (((H + u : ℕ) : ℤ) - 1 - (H : ℤ), ((H + v : ℕ) : ℤ) - (H : ℤ)) = (((u - 1 : ℕ) : ℤ), (v : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ) - 1, ((H + v : ℕ) : ℤ)) = (((H + (u - 1) : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) :=
              Prod.ext (by omega) rfl
            rw [h1, ← heq, ← h2]; exact hq.2
          · have heq := hpt u (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : (((H + u : ℕ) : ℤ) - (H : ℤ), ((H + v : ℕ) : ℤ) + 1 - (H : ℤ)) = ((u : ℤ), ((v + 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ), ((H + v : ℕ) : ℤ) + 1) = (((H + u : ℕ) : ℤ), ((H + (v + 1) : ℕ) : ℤ)) :=
              Prod.ext rfl (by omega)
            rw [h1, ← heq, ← h2]; exact hq.2
          · have heq := hpt u (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; omega)
            have h1 : (((H + u : ℕ) : ℤ) - (H : ℤ), ((H + v : ℕ) : ℤ) - 1 - (H : ℤ)) = ((u : ℤ), ((v - 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ), ((H + v : ℕ) : ℤ) - 1) = (((H + u : ℕ) : ℤ), ((H + (v - 1) : ℕ) : ℤ)) :=
              Prod.ext rfl (by omega)
            rw [h1, ← heq, ← h2]; exact hq.2
          · have heq := hpt (u + 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : (((H + u : ℕ) : ℤ) + 1 - (H : ℤ), ((H + v : ℕ) : ℤ) - 1 - (H : ℤ)) = (((u + 1 : ℕ) : ℤ), ((v - 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ) + 1, ((H + v : ℕ) : ℤ) - 1) = (((H + (u + 1) : ℕ) : ℤ), ((H + (v - 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            rw [h1, ← heq, ← h2]; exact hq.2
          · have heq := hpt (u - 1) (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : (((H + u : ℕ) : ℤ) - 1 - (H : ℤ), ((H + v : ℕ) : ℤ) + 1 - (H : ℤ)) = (((u - 1 : ℕ) : ℤ), ((v + 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : (((H + u : ℕ) : ℤ) - 1, ((H + v : ℕ) : ℤ) + 1) = (((H + (u - 1) : ℕ) : ℤ), ((H + (v + 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            rw [h1, ← heq, ← h2]; exact hq.2
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (by omega) (by omega)
        · intro ⟨a, b⟩ hq
          rw [mem_inter] at hq
          have hnb := hq.1
          rw [mem_neighbors_iff] at hnb
          simp only [Prod.mk.injEq] at hnb
          refine ⟨(a + (H : ℤ), b + (H : ℤ)), ?_, Prod.ext (by omega) (by omega)⟩
          rw [mem_inter]
          refine ⟨by rw [mem_neighbors_iff]; simp only [Prod.mk.injEq]; rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, ?_⟩
          rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have heq := hpt (u + 1) v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : ((u : ℤ) + 1 + (H : ℤ), (v : ℤ) + (H : ℤ)) = (((H + (u + 1) : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ) + 1, (v : ℤ)) = (((u + 1 : ℕ) : ℤ), (v : ℤ)) :=
              Prod.ext (by omega) rfl
            rw [h1, heq, ← h2]; exact hq.2
          · have heq := hpt (u - 1) v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; omega)
            have h1 : ((u : ℤ) - 1 + (H : ℤ), (v : ℤ) + (H : ℤ)) = (((H + (u - 1) : ℕ) : ℤ), ((H + v : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ) - 1, (v : ℤ)) = (((u - 1 : ℕ) : ℤ), (v : ℤ)) :=
              Prod.ext (by omega) rfl
            rw [h1, heq, ← h2]; exact hq.2
          · have heq := hpt u (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : ((u : ℤ) + (H : ℤ), (v : ℤ) + 1 + (H : ℤ)) = (((H + u : ℕ) : ℤ), ((H + (v + 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ), (v : ℤ) + 1) = ((u : ℤ), ((v + 1 : ℕ) : ℤ)) :=
              Prod.ext rfl (by omega)
            rw [h1, heq, ← h2]; exact hq.2
          · have heq := hpt u (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; omega)
            have h1 : ((u : ℤ) + (H : ℤ), (v : ℤ) - 1 + (H : ℤ)) = (((H + u : ℕ) : ℤ), ((H + (v - 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ), (v : ℤ) - 1) = ((u : ℤ), ((v - 1 : ℕ) : ℤ)) :=
              Prod.ext rfl (by omega)
            rw [h1, heq, ← h2]; exact hq.2
          · have heq := hpt (u + 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : ((u : ℤ) + 1 + (H : ℤ), (v : ℤ) - 1 + (H : ℤ)) = (((H + (u + 1) : ℕ) : ℤ), ((H + (v - 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ) + 1, (v : ℤ) - 1) = (((u + 1 : ℕ) : ℤ), ((v - 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            rw [h1, heq, ← h2]; exact hq.2
          · have heq := hpt (u - 1) (v + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have h1 : ((u : ℤ) - 1 + (H : ℤ), (v : ℤ) + 1 + (H : ℤ)) = (((H + (u - 1) : ℕ) : ℤ), ((H + (v + 1) : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have h2 : ((u : ℤ) - 1, (v : ℤ) + 1) = (((u - 1 : ℕ) : ℤ), ((v + 1 : ℕ) : ℤ)) :=
              Prod.ext (by omega) (by omega)
            rw [h1, heq, ← h2]; exact hq.2
      rw [hcard]

lemma square_wave {k : ℕ} (hk : 3 ≤ k) {s u v : ℕ}
    (hs : s < 2 ^ (k - 1)) (hu1 : 1 ≤ u) (huH : u < 2 ^ (k - 1)) (hv1 : 1 ≤ v) (hvH : v < 2 ^ (k - 1))
    (huv : u + v = 2 ^ (k - 1) + 1) :
    (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + v : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1) + s) ↔
      min u v ≤ s := by
  rw [square_bot_sealing (by omega) s hs u v hu1 huH hv1 hvH (by omega)]
  exact tmid_wave (by omega) hs hu1 huH hv1 hvH huv

lemma midCount_half {k r' : ℕ} (hk : 2 ≤ k) (hr1 : 2 ≤ r') (hrH : r' < 2 ^ (k - 1)) :
    (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) (2 ^ k) (2 ^ (k - 1) + r') = (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) (2 ^ (k - 1)) r' := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  dsimp only
  refine Finset.card_bij (fun x _ => x - H) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hseal := square_bot_sealing hk (H - 1) (by omega) (x - H) (H + r' - 1 - (x - H))
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h1 : (((H + (x - H) : ℕ) : ℤ), ((H + (H + r' - 1 - (x - H)) : ℕ) : ℤ)) =
        ((x : ℤ), ((B + (H + r') - 1 - x : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
    have h2 : B + H + (H - 1) = 2 * B - 1 := by omega
    have h3 : H + (H - 1) = 2 * H - 1 := by omega
    rw [h1, h2, h3] at hseal
    exact hseal.mp hx.2
  · intro x₁ hx₁ x₂ hx₂ h
    rw [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
    omega
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_Ico] at hu
    refine ⟨H + u, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hseal := square_bot_sealing hk (H - 1) (by omega) u (H + r' - 1 - u)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h1 : (((H + u : ℕ) : ℤ), ((H + (H + r' - 1 - u) : ℕ) : ℤ)) =
        (((H + u : ℕ) : ℤ), ((B + (H + r') - 1 - (H + u) : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
    have h2 : B + H + (H - 1) = 2 * B - 1 := by omega
    have h3 : H + (H - 1) = 2 * H - 1 := by omega
    rw [h1, h2, h3] at hseal
    exact hseal.mpr hu.2

lemma square_diag_left {k : ℕ} (hk : 3 ≤ k) :
    ∀ u : ℕ, 1 ≤ u → u < 2 ^ (k - 2) →
      (Even u → (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + (2 ^ (k - 1) - u) : ℕ) : ℤ)) ∈ onAfter (2 ^ k + 2 ^ (k - 1) + (u + 1))) ∧
      (Odd u → ∀ t, (((2 ^ (k - 1) + u : ℕ) : ℤ), ((2 ^ (k - 1) + (2 ^ (k - 1) - u) : ℕ) : ℤ)) ∉ onAfter t) := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  set Q := 2 ^ (k - 2)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1); rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hHQ : H = 2 * Q := by
    show 2 ^ (k - 1) = 2 * 2 ^ (k - 2); rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hQ2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  intro u
  induction u with
  | zero => intro h; omega
  | succ u ih =>
    intro _ huQ
    by_cases hu0 : u = 0
    · subst hu0
      refine ⟨by intro h; exfalso; exact Nat.not_even_one h, ?_⟩
      intro _ t
      exact square_border_u1_off (by omega) (by omega) (by omega) t
    · have hu1 : 1 ≤ u := by omega
      have hprev := ih hu1 (by omega)
      -- At time B + H + (u + 1), examine all 6 neighbors of (H + u + 1, H + (H - u - 1))!
      have hoff_at : (((H + (u + 1) : ℕ) : ℤ), ((H + (H - (u + 1)) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) :=
        square_delay (by omega) (u + 1) (by omega) (u + 1) (H - (u + 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hnb_up : (((H + (u + 1) : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) ∈ onAfter (B + H + (u + 1)) :=
        (square_wave hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by omega)
      have hnb_right : (((H + (u + 2) : ℕ) : ℤ), ((H + (H - (u + 1)) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) := by
        rw [square_wave hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        omega
      have hnb_left : (((H + u : ℕ) : ℤ), ((H + (H - (u + 1)) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) :=
        square_delay (by omega) (u + 1) (by omega) u (H - (u + 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hnb_down : (((H + (u + 1) : ℕ) : ℤ), ((H + (H - (u + 2)) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) :=
        square_delay (by omega) (u + 1) (by omega) (u + 1) (H - (u + 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hnb_dr : (((H + (u + 2) : ℕ) : ℤ), ((H + (H - (u + 2)) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) :=
        square_delay (by omega) (u + 1) (by omega) (u + 2) (H - (u + 2)) (by omega) (by omega) (by omega) (by omega) (by omega)
      constructor
      · intro heven
        have hodd_u : Odd u := by
          rw [Nat.even_add_one, Nat.not_even_iff_odd] at heven; exact heven
        have hnb_ul : (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) ∉ onAfter (B + H + (u + 1)) :=
          hprev.2 hodd_u _
        rw [show B + H + (u + 1 + 1) = (B + H + (u + 1)) + 1 by omega,
          show onAfter (B + H + (u + 1) + 1) = next (onAfter (B + H + (u + 1))) from rfl,
          mem_next_iff]
        right
        have hsub : neighbors (((H + (u + 1) : ℕ) : ℤ), ((H + (H - (u + 1)) : ℕ) : ℤ)) ∩ onAfter (B + H + (u + 1)) =
            {(((H + (u + 1) : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ))} := by
          ext ⟨a, b⟩
          simp only [mem_inter, mem_neighbors_iff, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hnb, hon⟩
            rcases hnb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (by simpa [show ((H + (u + 2) : ℕ) : ℤ) = ((H + (u + 1) : ℕ) : ℤ) + 1 by omega] using hon) hnb_right
            · exact absurd (by simpa [show ((H + u : ℕ) : ℤ) = ((H + (u + 1) : ℕ) : ℤ) - 1 by omega] using hon) hnb_left
            · omega
            · exact absurd (by simpa [show ((H + (H - (u + 2)) : ℕ) : ℤ) = ((H + (H - (u + 1)) : ℕ) : ℤ) - 1 by omega] using hon) hnb_down
            · exact absurd (by simpa [show ((H + (u + 2) : ℕ) : ℤ) = ((H + (u + 1) : ℕ) : ℤ) + 1 by omega,
                                      show ((H + (H - (u + 2)) : ℕ) : ℤ) = ((H + (H - (u + 1)) : ℕ) : ℤ) - 1 by omega] using hon) hnb_dr
            · exact absurd (by simpa [show ((H + u : ℕ) : ℤ) = ((H + (u + 1) : ℕ) : ℤ) - 1 by omega,
                                      show ((H + (H - u) : ℕ) : ℤ) = ((H + (H - (u + 1)) : ℕ) : ℤ) + 1 by omega] using hon) hnb_ul
          · rintro ⟨rfl, rfl⟩
            exact ⟨by right; right; left; omega, hnb_up⟩
        rw [hsub]; simp
      · intro hodd t
        have heven_u : Even u := by
          rw [Nat.odd_add_one, Nat.not_odd_iff_even] at hodd; exact hodd
        have hnb_ul : (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) ∈ onAfter (B + H + (u + 1)) :=
          hprev.1 heven_u
        by_cases ht : t < B + H + (u + 1)
        · intro hon; exact hoff_at (onAfter_mono (by omega) hon)
        · refine not_mem_onAfter_of_two_neighbors hoff_at ?_ t (by omega)
          have hsub : {(((H + (u + 1) : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)),
              (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ))} ⊆
              neighbors (((H + (u + 1) : ℕ) : ℤ), ((H + (H - (u + 1)) : ℕ) : ℤ)) ∩ onAfter (B + H + (u + 1)) := by
            intro q hq
            rw [mem_insert, mem_singleton] at hq
            rw [mem_inter]
            rcases hq with rfl | rfl
            · exact ⟨by rw [mem_neighbors_iff]; right; right; left; apply Prod.ext <;> dsimp <;> omega, hnb_up⟩
            · exact ⟨by rw [mem_neighbors_iff]; right; right; right; right; right; apply Prod.ext <;> dsimp <;> omega, hnb_ul⟩
          have hne : (((H + (u + 1) : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) ≠
              (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) := by
            intro h; simp at h
          calc 2 = ({(((H + (u + 1) : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)),
                (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ))} : Finset Site).card := (card_pair hne).symm
            _ ≤ _ := card_le_card hsub

lemma square_diag_mid_off {k : ℕ} (hk : 3 ≤ k) (t : ℕ) :
    (((2 ^ (k - 1) + 2 ^ (k - 2) : ℕ) : ℤ), ((2 ^ (k - 1) + 2 ^ (k - 2) : ℕ) : ℤ)) ∉ onAfter t := by
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  set Q := 2 ^ (k - 2)
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1); rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hHQ : H = 2 * Q := by
    show 2 ^ (k - 1) = 2 * 2 ^ (k - 2); rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hQ2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hoff : (((H + Q : ℕ) : ℤ), ((H + Q : ℕ) : ℤ)) ∉ onAfter (B + H + Q) :=
    square_delay (by omega) Q (by omega) Q Q (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases ht : t < B + H + Q
  · intro hon; exact hoff (onAfter_mono (by omega) hon)
  · refine not_mem_onAfter_of_two_neighbors hoff ?_ t (by omega)
    have hup : (((H + Q : ℕ) : ℤ), ((H + (Q + 1) : ℕ) : ℤ)) ∈ onAfter (B + H + Q) :=
      (square_wave hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by omega)
    have hrt : (((H + (Q + 1) : ℕ) : ℤ), ((H + Q : ℕ) : ℤ)) ∈ onAfter (B + H + Q) :=
      (square_wave hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (by omega)
    have hsub : {(((H + Q : ℕ) : ℤ), ((H + (Q + 1) : ℕ) : ℤ)),
        (((H + (Q + 1) : ℕ) : ℤ), ((H + Q : ℕ) : ℤ))} ⊆
        neighbors (((H + Q : ℕ) : ℤ), ((H + Q : ℕ) : ℤ)) ∩ onAfter (B + H + Q) := by
      intro q hq
      rw [mem_insert, mem_singleton] at hq
      rw [mem_inter]
      rcases hq with rfl | rfl
      · exact ⟨by rw [mem_neighbors_iff]; right; right; left; apply Prod.ext <;> dsimp <;> omega, hup⟩
      · exact ⟨by rw [mem_neighbors_iff]; left; apply Prod.ext <;> dsimp <;> omega, hrt⟩
    have hne : (((H + Q : ℕ) : ℤ), ((H + (Q + 1) : ℕ) : ℤ)) ≠
        (((H + (Q + 1) : ℕ) : ℤ), ((H + Q : ℕ) : ℤ)) := by
      intro h; simp at h
    calc 2 = ({(((H + Q : ℕ) : ℤ), ((H + (Q + 1) : ℕ) : ℤ)),
          (((H + (Q + 1) : ℕ) : ℤ), ((H + Q : ℕ) : ℤ))} : Finset Site).card := (card_pair hne).symm
      _ ≤ _ := card_le_card hsub

theorem a_odd_contact (n : ℕ) (hn : 1 ≤ n) : a (3 * 2 ^ (n + 1) + 1) = 2 ^ n + 2 := by
  set k := n + 2
  set B := 2 ^ k
  set H := 2 ^ (k - 1)
  set Q := 2 ^ (k - 2)
  have hk3 : 3 ≤ k := by omega
  have hH_eq : H = 2 ^ (n + 1) := by show 2 ^ (n + 2 - 1) = 2 ^ (n + 1); congr 1
  have hQ_eq : Q = 2 ^ n := by show 2 ^ (n + 2 - 2) = 2 ^ n; congr 1
  have hBH : B = 2 * H := by
    show 2 ^ k = 2 * 2 ^ (k - 1); rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hHQ : H = 2 * Q := by
    show 2 ^ (k - 1) = 2 * 2 ^ (k - 2); rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hQ2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hrow : 3 * 2 ^ (n + 1) + 1 = B + (H + 1) := by omega
  rw [hrow, a_add_dyadic (k := k) (r := H + 1) (by omega) (by omega) (by omega)]
  rw [show H + 1 = 2 ^ (n + 1) + 1 by omega, a_two_pow_add_one (n + 1) (by omega)]
  have hmid : (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) B (H + 1) = Q - 2 := by
    dsimp only
    have hbij : ((Finset.Ico (H + 1) B).filter (fun x : ℕ => ((x : ℤ), ((B + (H + 1) - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card =
        ((Finset.Ico 1 H).filter (fun u : ℕ => Even u ∧ u ≠ Q)).card := by
      refine Finset.card_bij (fun x _ => x - H) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
        set u := x - H
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hsite : ((x : ℤ), ((B + (H + 1) - 1 - x : ℕ) : ℤ)) =
            (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
        rw [hsite] at hx
        by_cases hlt : u < Q
        · refine ⟨?_, by omega⟩
          by_contra hne
          rw [Nat.not_even_iff_odd] at hne
          exact (square_diag_left hk3 u (by omega) hlt).2 hne _ hx.2
        · by_cases heq : u = Q
          · exfalso
            have hsite2 : (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) =
                (((H + Q : ℕ) : ℤ), ((H + Q : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
            rw [hsite2] at hx
            exact square_diag_mid_off hk3 _ hx.2
          · refine ⟨?_, heq⟩
            rw [← swap_mem_onAfter] at hx
            by_contra hne
            rw [Nat.not_even_iff_odd] at hne
            have hodd' : Odd (H - u) := by
              have hE : Even H := ⟨Q, by omega⟩
              rcases hE with ⟨q, hq⟩
              rcases hne with ⟨m, hm⟩
              exact ⟨q - m - 1, by omega⟩
            have hsite2 : (((H + (H - u) : ℕ) : ℤ), ((H + u : ℕ) : ℤ)) =
                (((H + (H - u) : ℕ) : ℤ), ((H + (H - (H - u)) : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
            rw [hsite2] at hx
            exact (square_diag_left hk3 (H - u) (by omega) (by omega)).2 hodd' _ hx.2
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
        omega
      · intro u hu
        rw [Finset.mem_filter, Finset.mem_Ico] at hu
        refine ⟨H + u, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hsite : (((H + u : ℕ) : ℤ), ((B + (H + 1) - 1 - (H + u) : ℕ) : ℤ)) =
            (((H + u : ℕ) : ℤ), ((H + (H - u) : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
        rw [hsite]
        by_cases hlt : u < Q
        · exact onAfter_mono (by omega) ((square_diag_left hk3 u (by omega) hlt).1 hu.2.1)
        · rw [← swap_mem_onAfter]
          have hsite2 : (((H + (H - u) : ℕ) : ℤ), ((H + u : ℕ) : ℤ)) =
              (((H + (H - u) : ℕ) : ℤ), ((H + (H - (H - u)) : ℕ) : ℤ)) := by apply Prod.ext <;> dsimp <;> omega
          rw [hsite2]
          have hev' : Even (H - u) := by
            rcases hu.2.1 with ⟨m, hm⟩
            exact ⟨Q - m, by omega⟩
          exact onAfter_mono (by omega) ((square_diag_left hk3 (H - u) (by omega) (by omega)).1 hev')
    rw [hbij]
    -- Count even u in [1, 2Q) with u ≠ Q: bijection with (Ico 1 Q).erase (Q / 2) via t ↦ 2 * t
    have hcount : ((Finset.Ico 1 H).filter (fun u : ℕ => Even u ∧ u ≠ Q)).card =
        ((Finset.Ico 1 Q).filter (fun t : ℕ => 2 * t ≠ Q)).card := by
      refine Finset.card_bij (fun u _ => u / 2) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter, Finset.mem_Ico] at hu ⊢
        rcases hu.2.1 with ⟨m, hm⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro u₁ hu₁ u₂ hu₂ h
        rw [Finset.mem_filter, Finset.mem_Ico] at hu₁ hu₂
        rcases hu₁.2.1 with ⟨m₁, hm₁⟩
        rcases hu₂.2.1 with ⟨m₂, hm₂⟩
        omega
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_Ico] at ht
        refine ⟨2 * t, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, ⟨⟨t, by omega⟩, ht.2⟩⟩
    rw [hcount]
    have herase : (Finset.Ico 1 Q).filter (fun t : ℕ => 2 * t ≠ Q) = (Finset.Ico 1 Q).erase (Q / 2) := by
      apply Finset.ext; intro t
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico]
      have hQeven : 2 ∣ Q := by
        rw [hQ_eq]; exact dvd_pow_self 2 (by omega)
      rcases hQeven with ⟨q, hq⟩
      omega
    rw [herase, Finset.card_erase_of_mem (by rw [Finset.mem_Ico]; omega), Nat.card_Ico]
    omega
  rw [← hH_eq, hmid]
  omega


/-! ### A lateral triangle inside the middle wedge -/

lemma wedge_step (B : ℤ) (s t : ℕ) (p : Site)
    (ih : ∀ q ∈ neighbors p,
      (q.1 + q.2 + 1, B - q.2) ∈ onAfter t ↔ q ∈ onAfter s)
    (h : (p.1 + p.2 + 1, B - p.2) ∈ onAfter t ↔ p ∈ onAfter s) :
    (p.1 + p.2 + 1, B - p.2) ∈ onAfter (t + 1) ↔ p ∈ onAfter (s + 1) := by
  let e : Site ≃ Site :=
    { toFun := fun q => (q.1 + q.2 + 1, B - q.2)
      invFun := fun q => (q.1 + q.2 - B - 1, B - q.2)
      left_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> omega }
  have hn (q : Site) : e q ∈ neighbors (e p) ↔ q ∈ neighbors p := by
    rcases p with ⟨x,y⟩
    rcases q with ⟨a,b⟩
    simp only [e, Equiv.coe_fn_mk, mem_neighbors_iff, Prod.mk.injEq]
    omega
  have hc : (neighbors p ∩ onAfter s).card = (neighbors (e p) ∩ onAfter t).card := by
    apply Finset.card_bij (fun q _ => e q)
    · intro q hq
      rw [mem_inter] at hq ⊢
      exact ⟨(hn q).mpr hq.1, (ih q hq.1).mpr hq.2⟩
    · exact fun _ _ _ _ he => e.injective he
    · intro q hq
      obtain ⟨r,rfl⟩ := e.surjective q
      rw [mem_inter, hn] at hq
      exact ⟨r, mem_inter.mpr ⟨hq.1, (ih r hq.1).mp hq.2⟩, rfl⟩
  simp only [onAfter, mem_next_iff]
  rw [h, hc]
  rfl

set_option maxHeartbeats 1300000 in
lemma wedge_copy {k : ℕ} (hk : 2 ≤ k) :
    ∀ s : ℕ, s < 2 ^ (k - 1) → ∀ u v : ℤ, 0 ≤ u → 0 ≤ v → u + v ≤ 2 ^ (k-1) →
    v + s < ((2:ℤ)^k - 1) →
    ((u + v + 1, ((2 ^ k : ℕ) : ℤ) - v) ∈ onAfter (2 ^ k + 1 + s) ↔
      (u,v) ∈ onAfter s) := by
  let B := 2 ^ k
  let H := 2 ^ (k-1)
  have he : B = 2 * H := by unfold B H; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have he' : ((2 : ℤ) ^ (k-1)) = (H : ℤ) := by simp [H]
  have he2 : ((2 : ℤ)^k) = (B : ℤ) := by simp [B]
  have bd (s : ℕ) (hs : s < H) (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (hm : u+v ≤ (H : ℤ)) (hw : v + s < (B:ℤ)-1) (hr : u + v > s) :
      ((u + v + 1, (B : ℤ) - v) ∈ onAfter (B + 1 + s) ↔ (u,v) ∈ onAfter s) := by
    have hz : (u,v) ∉ onAfter s := by
      intro hx
      have hh := hexNorm_le_of_mem_onAfter hx
      dsimp only at hh
      omega
    refine iff_of_false ?_ hz
    intro hy
    rw [show B + 1 + s = B + (s+1) by omega] at hy
    by_cases h : v = 0
    · subst v
      lift u to ℕ using hu
      rw [show (u : ℤ) + 0 + 1 = ((u+1 : ℕ) : ℤ) by omega, sub_zero] at hy
      have := (ray_y_iff (k := k) (s := s+1) (x := u+1) (by omega) (by omega)).mp hy
      omega
    · have hH : 2 ≤ H := by
        exact (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have ht := middle_triangle_delay (k := k) (s := s+1) (x := u+v+1) (y := B-v)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy
      omega
  have edge (s : ℕ) (hs : s < H) (v : ℕ) (hv : v ≤ s) :
      (((v : ℤ) + 1, (B : ℤ) - v) ∈ onAfter (B+1+s)) := by
    rw [show B+1+s = B+(s+1) by omega]
    by_cases h : v = 0
    · subst v
      norm_num
      exact (ray_y_iff (k := k) (x := 1) (s := s+1) (by omega) (by omega)).mpr (by omega)
    · have hh := (tmid_wave (s := s+1) (u := v+1) (v := B-v) hk
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr
          (by omega)
      push_cast [show v ≤ B by omega] at hh
      exact hh
  intro s
  induction s with
  | zero =>
    intro hs u v hu hv hm hw
    by_cases h : u+v > (0:ℕ)
    · exact bd 0 hs u v hu hv (by omega) (by omega) h
    · have : u = 0 := by omega
      have : v = 0 := by omega
      subst u; subst v
      exact iff_of_true (by simpa only [Nat.cast_zero, add_zero] using edge 0 hs 0 le_rfl)
        (by simp [onAfter])
  | succ s ih =>
    intro hs u v hu hv hm hw
    by_cases h : u+v > (s.succ : ℤ)
    · exact bd _ hs u v hu hv (by omega) (by omega) h
    by_cases hu0 : u = 0
    · subst u; lift v to ℕ using hv
      rw [zero_add, axis_y_mem_onAfter]
      exact iff_of_true (edge _ hs v (by omega)) (by omega)
    by_cases hv0 : v = 0
    · subst v; lift u to ℕ using hu
      rw [add_zero, sub_zero, show (u : ℤ) + 1 = ((u+1 : ℕ) : ℤ) by omega,
        axis_x_mem_onAfter, show 2^k + 1 + s.succ = 2^k + (s.succ+1) by omega,
        ray_y_iff (by omega) (by omega)]
      omega
    rw [show 2^k + 1 + s.succ = (2^k + 1 + s) + 1 by omega]
    refine wedge_step (2^k : ℕ) s (2^k + 1+s) (u,v) ?_ (ih (by omega) u v hu hv hm (by omega))
    rintro ⟨a,b⟩ hq
    simp only [mem_neighbors_iff, Prod.mk.injEq] at hq
    apply ih (by omega) a b <;> omega

lemma penultimate_odd (j i : ℕ) (hj : 1 ≤ j) (hi : i ≤ 2^j - 2) :
    Odd ((2^j-2).choose i) ↔ Even i := by
  have hh : 2 ≤ 2^j := (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) hj)
  induction i with
  | zero => simp
  | succ i ih =>
    have hp := odd_choose_two_pow_sub_one j (i+1) (by omega)
    rw [show 2^j - 1 = 2^j - 2 + 1 by omega, Nat.choose_succ_succ] at hp
    specialize ih (by omega)
    rw [Nat.odd_iff, Nat.even_iff] at ih ⊢
    rw [Nat.odd_iff, Nat.succ_eq_add_one i] at hp
    omega

/- The layer next to a dyadic boundary alternates at its first possible time. -/
set_option maxHeartbeats 1300000 in
lemma stripe {j : ℕ} (hj : 1 ≤ j) :
    ∀ x : ℕ, 1 ≤ x → x+2 ≤ 2^j →
    ((((2^j-1 : ℕ) : ℤ), (x : ℤ)) ∈ onAfter (2^j + x) ↔ Even x) := by
  let D := 2 ^ j
  intro x
  induction x with
  | zero => omega
  | succ x ih =>
    intro hx hu
    by_cases hz : x = 0
    · subst x
      have h := dyadic_noncorner_off_first_quad hj (x := D-1) (y := 1)
        (by omega) (by omega) (by omega) (D+1)
      exact iff_of_false h (show ¬Even (1:ℕ) by decide)
    have ih' := ih (by omega) (by omega)
    have quiet (a b : ℤ) (ha : x < a) (hb : x < b)
        (hla : a < D) (hlb : b < D) (hab : (D : ℤ) ≤ a+b) :
        (a,b) ∉ onAfter (D+x) := by
      by_cases he : (D : ℤ) = a+b
      · lift a to ℕ using (by omega)
        lift b to ℕ using (by omega)
        exact dyadic_noncorner_off_first_quad hj (by omega) (by omega) (by omega) _
      · intro hm
        have := middle_triangle_delay (k := j) (s := x) (x := a) (y := b) hj
          (by omega) (by omega) hla (by omega) hlb (by omega) hm
        omega
    let p : Site := (((D-1 : ℕ) : ℤ), (x.succ : ℤ))
    let l : Site := (((D-1 : ℕ) : ℤ), (x : ℤ))
    let r : Site := ((D : ℤ), (x : ℤ))
    have no : p ∉ onAfter (D+x) := quiet _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have hr : r ∈ onAfter (D+x) := (ray_x_iff hj (by omega)).mpr le_rfl
    have heq : neighbors p ∩ onAfter (D+x) = ({l,r} : Finset Site) ∩ onAfter (D+x) := by
      ext ⟨a,b⟩
      simp only [mem_inter, mem_neighbors_iff, mem_insert, mem_singleton, p, l, r,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hm,hact⟩
        refine ⟨?_,hact⟩
        by_contra hn
        by_cases ha : a = (D : ℤ)
        · have hb : b = (x.succ : ℤ) := by omega
          subst a; subst b
          have := (ray_x_iff (s := x) (y := x.succ) hj (by omega)).mp hact
          omega
        · exact quiet a b (by omega) (by omega) (by omega) (by omega) (by omega) hact
      · rintro ⟨hm,hact⟩
        exact ⟨by omega,hact⟩
    change p ∈ onAfter ((D+x)+1) ↔ Even (x+1)
    rw [onAfter, mem_next_iff, heq, card_pair_inter_eq_one (by
      show l ≠ r
      simp only [l, r, Ne, Prod.mk.injEq]
      omega)]
    have hl : l ∈ onAfter (D+x) ↔ Even x := ih'
    simp [no, hr, hl, Nat.even_add_one]

/-- In a completed triangle, every other site on this whole line is on. -/
lemma dyadic_stripe (j : ℕ) (hj : 1 ≤ j) :
    ∀ k x : ℕ, 2^j + x ≤ 2^k → Even x →
    (((2^j-1 : ℕ) : ℤ), (x : ℤ)) ∈ onAfter (2^k-1) := by
  have hd : 2 ≤ 2^j := (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) hj)
  have he (m : ℕ) (hm : 1 ≤ m) : Even ((2:ℕ)^m) := by
    exact Even.pow_of_ne_zero (by decide) (by omega)
  intro k
  induction k with
  | zero =>
    intro x h
    rw [pow_zero] at h
    omega
  | succ k ih =>
    intro x hx ex
    rw [pow_succ] at hx ⊢
    by_cases hz : x = 0
    · subst x
      exact (axis_x_mem_onAfter _ _).mpr (by omega)
    have hk : 1 ≤ k := by
      by_contra!
      have : k = 0 := by omega
      subst k
      norm_num at hx; omega
    have hjk : j ≤ k := by
      by_contra!
      have h := Nat.pow_le_pow_right (n := 2) (by decide) (show k+1 ≤ j by omega)
      rw [pow_succ] at h
      omega
    by_cases hl : 2^j + x ≤ 2^k
    · exact onAfter_mono (by omega) (ih x hl ex)
    by_cases hr : 2^k ≤ x
    · have hp : Even (x-2^k) := by
        have hpar := he k hk
        rw [Nat.even_iff] at hpar ex ⊢
        omega
      have t := ih (x-2^k) (by omega) hp
      have hh := (cone_sealing hk (2^k-1) (by omega)
        ((2^j-1 : ℕ) : ℤ) ((x-2^k : ℕ) : ℤ) (by omega) (by omega)).mpr t
      rw [show (2^k:ℕ)+(2^k-1) = 2^k*2-1 by omega,
        show ((2^k:ℕ) : ℤ)+((x-2^k:ℕ):ℤ) = (x:ℤ) by omega] at hh
      exact hh
    by_cases heq : j = k
    · subst j
      have h1 := he k hk
      rw [Nat.even_iff] at h1 ex
      have ht := (stripe hk x (by omega) (by omega)).mpr (Nat.even_iff.mpr ex)
      exact onAfter_mono (by omega) ht
    · have hjk' : 2^j ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hjk
      have he1 : 2^j ≤ (2:ℕ)^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
      have he2 := he k hk
      have he3 := he j hj
      rw [Nat.even_iff] at he2 he3 ex
      have hp := (penultimate_odd j (2^k-x) hj (by omega)).mpr
        (Nat.even_iff.mpr (by omega))
      have ht := (front_pascal (k := k) (by omega) (2^j-1)
        (by omega) (by omega) (2^k-x) (by omega))
      rw [show (2^k:ℕ)-(2^k-x) = x by omega, Nat.sub_sub] at ht
      exact onAfter_mono (t₁ := 2^k+(2^j-1)) (by omega) (ht.mpr hp)

/-! ### Two local estimates -/

/-- A lateral segment at odd coordinate d-1 in the completed triangle. -/
def H1 : Prop :=
  ∀ k d : ℕ, 1 ≤ k → 2 ≤ d → Even d → d < 2^k →
    2^k - d ≤ 6 * ((Icc 1 (2^k-d)).filter (fun i : ℕ =>
      (((d-1 : ℕ) : ℤ), (i : ℤ)) ∈ onAfter (2^k-1))).card

/-- The diagonal of length d-1 cut off by the two walls of the central square. -/
def H2 : Prop :=
  ∀ k d : ℕ, 1 ≤ k → 2 ≤ d → Even d → d < 2^k →
    d ≤ 6 * ((Ico 1 d).filter (fun i : ℕ =>
      (((2^k+i : ℕ) : ℤ), ((2^k+(d-i) : ℕ) : ℤ)) ∈
        onAfter (2 * 2^(k+1)-1))).card + 12

lemma stripe_count (k j : ℕ) (hj : 1 ≤ j) (hlt : 2^j < (2:ℕ)^k) :
    2^k - 2^j ≤ 2 * ((Icc 1 (2^k-2^j)).filter (fun i : ℕ =>
      (((2^j-1 : ℕ) : ℤ), (i : ℤ)) ∈ onAfter (2^k-1))).card := by
  let L := (2^k-2^j)/2
  have hk : 1 ≤ k := by
    by_contra!
    have : k = 0 := by omega
    subst k; rw [pow_zero] at hlt
    have := Nat.one_le_two_pow (n := j)
    omega
  have he : 2^k - 2^j = 2*L := by
    have h1 : Even ((2:ℕ)^j) := Even.pow_of_ne_zero (by decide) (by omega)
    have h2 : Even ((2:ℕ)^k) := Even.pow_of_ne_zero (by decide) (by omega)
    rw [Nat.even_iff] at h1 h2
    omega
  rw [he]
  apply Nat.mul_le_mul_left
  conv_lhs => rw [← card_range L]
  apply card_le_card_of_injOn (fun i => 2*(i+1))
  · intro i hi
    rw [mem_coe, mem_range] at hi
    simp only [mem_coe, mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, dyadic_stripe j hj k _ (by omega) (even_two_mul _)⟩
  · intro i _ j _ h
    dsimp only at h
    omega

set_option maxHeartbeats 1200000 in
lemma middle_lower (k d : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) (hlt : d < 2^k) :
    2 * ((Icc 1 (2^k-d)).filter (fun i : ℕ =>
      (((d-1 : ℕ) : ℤ), (i : ℤ)) ∈ onAfter (2^k-1))).card +
    ((Ico 1 d).filter (fun i : ℕ =>
      (((2^k+i : ℕ) : ℤ), ((2^k+(d-i) : ℕ) : ℤ)) ∈
        onAfter (2 * 2^(k+1)-1))).card ≤
    (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) (2^(k+1)) (d+1) := by
  let K := 2^k
  let B := 2^(k+1)
  have he : B = 2*K := by unfold B K; rw [pow_succ']
  let T := 2*B-1
  let P (x : ℕ) := ((x : ℤ), ((B+(d+1)-1-x : ℕ) : ℤ)) ∈ onAfter T
  let decP : DecidablePred P := fun x => inferInstanceAs (Decidable (((x : ℤ), ((B+(d+1)-1-x : ℕ) : ℤ)) ∈ onAfter T))
  let left := (Ico (d+1) (K+1)).filter P
  let right := (Ico (K+d) B).filter P
  let center := (Ico (K+1) (K+d)).filter P
  have total : left.card + right.card + center.card ≤ (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) B (d+1) := by
    have h1 : Disjoint left right := by
      simp only [disjoint_left, left, right, mem_filter, mem_Ico]
      intro x a b; omega
    have h2 : Disjoint (left ∪ right) center := by
      simp only [disjoint_left, left, right, center, mem_union, mem_filter, mem_Ico]
      intro x a b; rcases a with a|a <;> omega
    rw [← card_union_of_disjoint h1, ← card_union_of_disjoint h2]
    apply card_le_card
    intro x hx
    simp only [left, right, center, mem_union, mem_filter, mem_Ico] at hx
    rw [mem_filter, mem_Ico]
    rcases hx with (⟨a,h⟩ | ⟨a,h⟩) | ⟨a,h⟩ <;> exact ⟨⟨by omega, by omega⟩,h⟩
  have sym : left.card ≤ right.card := by
    apply card_le_card_of_injOn (fun x => B+d-x)
    · intro x hx
      simp only [mem_coe, left, right, mem_filter, mem_Ico, P] at hx ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hh := (swap_mem_onAfter T _).mpr hx.2
      dsimp only at hh
      rw [show B+(d+1)-1-(B+d-x) = x by omega, show B+d-x = B+(d+1)-1-x by omega]
      exact hh
    · intro x hx y hy h
      simp only [mem_coe, left, mem_filter, mem_Ico] at hx hy
      dsimp only at h
      omega
  have side : ((Icc 1 (K-d)).filter (fun i : ℕ =>
      (((d-1 : ℕ) : ℤ), (i : ℤ)) ∈ onAfter (K-1))).card ≤ left.card := by
    apply card_le_card_of_injOn (fun i => d+i)
    · intro i hi
      simp only [mem_coe, left, mem_filter, mem_Icc, mem_Ico, P] at hi ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have powk : (2 : ℤ)^k = K := by simp [K]
      have powb : (2 : ℤ)^(k+1) = B := by simp [B]
      have hh := (wedge_copy (k := k+1) (by omega) (K-1) (by simp only [Nat.add_sub_cancel]; omega)
        ((d-1 : ℕ):ℤ) (i:ℤ) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]; omega) (by omega)).mpr hi.2
      rw [show ((d-1:ℕ):ℤ) + (i:ℤ) + 1 = ((d+i:ℕ):ℤ) by omega,
          show ((2^(k+1):ℕ):ℤ) - (i:ℤ) = ((B+(d+1)-1-(d+i):ℕ):ℤ) by omega] at hh
      exact onAfter_mono (by unfold T; omega) hh
    · intro _ _ _ _ h
      dsimp only at h
      omega
  apply le_trans _ total
  rw [two_mul]
  refine Nat.add_le_add (Nat.add_le_add side (side.trans sym)) ?_
  apply card_le_card_of_injOn (fun i => K+i)
  · intro i hi
    simp only [mem_coe, center, mem_filter, mem_Ico, P] at hi ⊢
    rw [show B+(d+1)-1-(K+i) = K+(d-i) by omega]
    exact ⟨⟨by omega,by omega⟩,hi.2⟩
  · intro _ _ _ _ h
    dsimp only at h
    omega

lemma a_add_lower {k r : ℕ} (hk : 1 ≤ k) (hrpos : 0 < r) (hrB : r ≤ 2^k) :
    2 * a r + (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) (2^k) r ≤ a (2^k+r) := by
  rw [a_add_long hk hrpos hrB]
  refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 (card_le_card ?_)) _
  intro i hi
  rw [mem_filter] at hi ⊢
  have hl : sampleGeneration r ≤ 2^k :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow hrB)
  exact ⟨hi.1, onAfter_mono (Nat.sub_le_sub_right hl 1) hi.2⟩

/-! ### Uniform control of the middle interval, and an unconditional family -/

lemma contact_info (k : ℕ) (hk : 1 ≤ k) :
    2^(k+1) + 2^k + 12 ≤ 6*a (2^(k+1)+(2^k+1)) ∧
    2^(k+1) ≤ 6 * (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) (2^(k+1)) (2^k+1) + 2^k + 12 := by
  have hp : 2^(k+1) = 2*2^k := pow_succ' _ _
  have hx : 2 ≤ 2^k := (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
  have hc := a_add_dyadic (k := k+1) (r := 2^k+1)
    (by omega) (by rw [Nat.add_sub_cancel]; omega) (by omega)
  rw [a_two_pow_add_one k hk] at hc
  by_cases hv : k = 1
  · have h2 : (2:ℕ)^k = 2 := by rw [hv]; decide
    omega
  · have hh : 2^k = 2*2^(k-1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have h := a_odd_contact (k-1) (by omega)
    rw [Nat.sub_add_cancel hk, show 3*2^k + 1 = 2^(k+1) + (2^k+1) by omega] at h
    omega

/-- All indices with exactly two bits in their predecessor satisfy the
stronger integer bound unconditionally, with no density input. -/
theorem two_bits (r j : ℕ) (hj : 1 ≤ j) (hlt : j < r) :
    2^r + 2^j + 12 ≤ 6*a (2^r+(2^j+1)) := by
  cases r with
  | zero => omega
  | succ k =>
    by_cases h : j = k
    · subst j
      exact (contact_info k hj).1
    have hh : (2:ℕ)^j * 2 ≤ 2^k := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hd : 2 ≤ 2^j := (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) hj)
    have hp : 2^(k+1) = 2*2^k := pow_succ' _ _
    have ht := middle_lower k (2^j) (by omega) hd (by omega)
    have hv := stripe_count k j hj (by omega)
    have ha := a_add_lower (k := k+1) (r := 2^j+1) (by omega) (by omega) (by omega)
    rw [a_two_pow_add_one j hj] at ha
    omega

lemma uniform_middle (hs : H1) (hc : H2) :
    ∀ k d : ℕ, 1 ≤ k → 2 ≤ d → Even d → d < 2^k →
      2^k ≤ 6 * (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) (2^k) (d+1) + d + 12 := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro d _ hd he hlt
    have hp : 2^(k+1) = 2*2^k := pow_succ' _ _
    have hk : 1 ≤ k := by
      by_contra!
      have : k = 0 := by omega
      subst k; norm_num at hlt; omega
    rcases lt_trichotomy d (2^k) with h|h|h
    · have h1 := hs k d hk hd he h
      have h2 := hc k d hk hd he h
      have hm := middle_lower k d hk hd h
      omega
    · subst d
      exact (contact_info k hk).2
    · have hp2 : Even ((2:ℕ)^k) := Even.pow_of_ne_zero (by decide) (by omega)
      rw [Nat.even_iff] at hp2 he
      let e := d-2^k
      have hi := ih e hk (by omega) (Nat.even_iff.mpr (by omega)) (by omega)
      have hm := midCount_half (k := k+1) (r' := e+1) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]; omega)
      rw [Nat.add_sub_cancel, show 2^k+(e+1) = d+1 by omega] at hm
      omega

/-- The diagonal length and its count are unchanged under halving as
long as the same power-of-two gap fits in the smaller middle interval. -/
lemma dyadic_gap (j : ℕ) (hj : 2 ≤ j) :
    ∀ k : ℕ, j < k →
    2 * (fun (B r : ℕ) => ((Finset.Ico r B).filter (fun x : ℕ => ((x : ℤ), ((B + r - 1 - x : ℕ) : ℤ)) ∈ onAfter (2 * B - 1))).card) (2^k) (2^k-2^j+1) + 4 = 2^j := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hlt
    have hu : 4 ≤ 2^j := (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) hj)
    have hp : 2^(k+1) = 2*2^k := pow_succ' _ _
    by_cases h : k = j
    · subst k
      have hh : 2^j = 2*2^(j-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hc := a_add_dyadic (k := j+1) (r := 2^j+1)
        (by omega) (by rw [Nat.add_sub_cancel]; omega) (by omega)
      rw [a_two_pow_add_one j (by omega)] at hc
      have ha := a_odd_contact (j-1) (by omega)
      rw [Nat.sub_add_cancel (by omega), show 3*2^j + 1 = 2^(j+1)+(2^j+1) by omega] at ha
      rw [show 2^(j+1)-2^j+1 = 2^j+1 by omega]
      omega
    · have hlt' : 2^j < (2:ℕ)^k := Nat.pow_lt_pow_right (by decide) (by omega)
      have hm := midCount_half (k := k+1) (r' := 2^k-2^j+1) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]; omega)
      rw [Nat.add_sub_cancel, show 2^k+(2^k-2^j+1) = 2^(k+1)-2^j+1 by omega] at hm
      rw [hm]
      exact ih (by omega)

/-- Exact counts for all predecessors consisting of one run of ones
followed by at least two zeros, including arbitrarily long runs. -/
theorem one_run (j : ℕ) (hj : 2 ≤ j) :
    ∀ k : ℕ, j < k →
    4 * a (2^k - 2^j + 1) + 2 * 2^j = 2^k + 8 := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hlt
    have hp : 2^(k+1) = 2*2^k := pow_succ' _ _
    by_cases h : k = j
    · subst k
      rw [show 2^(j+1)-2^j+1 = 2^j+1 by omega, a_two_pow_add_one j (by omega)]
      omega
    · have hh : 2^k = 2*2^(k-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hl : 2^j ≤ (2:ℕ)^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hm := dyadic_gap j hj k (by omega)
      have hi := ih (by omega)
      have h1 := Nat.one_le_two_pow (n := j)
      rw [show 2^(k+1)-2^j+1 = 2^k+(2^k-2^j+1) by omega, a_add_dyadic (k := k)
        (r := 2^k-2^j+1) (by omega) (by omega) (by omega)]
      omega

/-- The positive excess is uniform. In particular it need not depend on
which of the increasing contact lengths first contains the odd index. -/
theorem odd_excess (hs : H1) (hc : H2) :
    ∀ x : ℕ, 2 ≤ x → Even x → (∀ j : ℕ, 1 ≤ j → x ≠ 2^j) →
      x + 12 ≤ 6*a (x+1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx he hne
    let k := Nat.log 2 x
    have hu : x < 2^k * 2 := by
      rw [← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) x
    have hk : 1 ≤ k := by
      by_contra!
      have : k = 0 := by omega
      rw [this, pow_zero] at hu
      omega
    have hl : 2^k ≤ x := Nat.pow_log_le_self _ (by omega)
    have hlt : 2^k < x := lt_of_le_of_ne hl (hne k hk).symm
    let d := x - 2^k
    have he2 : Even ((2:ℕ)^k) := Even.pow_of_ne_zero (by decide) (by omega)
    rw [Nat.even_iff] at he2 he
    have hd : 2 ≤ d := by omega
    have hd' : d < 2^k := by omega
    have ed : Even d := Nat.even_iff.mpr (by omega)
    have ex : x+1 = 2^k + (d+1) := by omega
    rw [ex]
    by_cases hn : ∀ j : ℕ, 1 ≤ j → d ≠ 2^j
    · have hrec := ih d (by omega) hd ed hn
      have hm := uniform_middle hs hc k d hk hd ed hd'
      have ha := a_add_lower (k := k) (r := d+1) hk (by omega) (by omega)
      omega
    · push Not at hn
      obtain ⟨j,hj,hjd⟩ := hn
      have hjk : j < k := by
        by_contra!
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ j by omega)
        omega
      rw [hjd]
      have := two_bits k j hj hjk
      omega

theorem main : H1 → H2 → OMA.R_oeis_a334164_R1.H2 := by
  intro hs hc
  unfold OMA.R_oeis_a334164_R1.H2
  dsimp only
  intro n m hn hm hne hle hloc hsmall
  by_cases h : m = 1
  · subst m
    have ha : a 1 = 1 := by decide +kernel
    rw [ha]
    have := Nat.one_le_two_pow (n := n+1)
    omega
  · obtain ⟨i,hi⟩ := hm
    have h0 : ∀ j : ℕ, 1 ≤ j → 2*i ≠ 2^j := by
      intro j hj he
      exact hne j hj (by omega)
    have ha := odd_excess hs hc (2*i) (by omega) (even_two_mul i) h0
    rw [hi] at hsmall
    omega


end OMA.R_oeis_a334164_R1_H2_R1
