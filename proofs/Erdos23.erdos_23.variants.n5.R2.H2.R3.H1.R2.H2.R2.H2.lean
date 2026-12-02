import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2

-- Step Erdos23.erdos_23.variants.n5.R2.H2.R3.H1.R2.H2.R2.H2: degree-11 case of Erdos 23 (n = 5)
-- Credit: @M3F1570

namespace Erdos23DegreeEleven

open Finset SimpleGraph
open scoped BigOperators

/-! Proof of the degree-eleven case of Erdos 23 (n = 5). -/

/- ### Part 1: Bitmask primitives, Good10, and weighted coloring bridge -/

def bit10 (m i : ℕ) : Bool := (m / 2 ^ i) % 2 == 1

def gEdge (g i j : ℕ) : Bool := (g / 2 ^ (10 * i + j)) % 2 == 1

def bval (b : Bool) : ℕ := if b then 1 else 0

def mask10 (p : Fin 10 → Bool) : ℕ :=
  bval (p 0) + 2 * bval (p 1) + 4 * bval (p 2) + 8 * bval (p 3) + 16 * bval (p 4) +
  32 * bval (p 5) + 64 * bval (p 6) + 128 * bval (p 7) + 256 * bval (p 8) + 512 * bval (p 9)

def sumFin10 (h : ℕ → ℕ) : ℕ :=
  h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9

def countTrue10 (f s : ℕ) : ℕ :=
  sumFin10 fun i => if bit10 s i && bit10 f i then 1 else 0

def countFalse10 (f s : ℕ) : ℕ :=
  sumFin10 fun i => if bit10 s i && !bit10 f i then 1 else 0

def cost10 (f : ℕ) (bv : Bool) (s : ℕ) : ℕ :=
  min (countFalse10 f s + if bv then 0 else 1) (countTrue10 f s + if bv then 1 else 0)

def mono10 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj] (f : ℕ) : ℕ :=
  ∑ i : Fin 10, ∑ j : Fin 10,
    if i.val < j.val ∧ H0.Adj i j ∧ bit10 f i.val = bit10 f j.val then 1 else 0

def Good10 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj] : Prop :=
  ∃ mix : List (ℕ × ℕ × Bool),
    ∀ s : Fin 1024,
      (∀ i j : Fin 10, bit10 s.val i.val = true → bit10 s.val j.val = true → ¬ H0.Adj i j) →
      (mix.map fun t => t.1 * mono10 H0 t.2.1).sum
        + 11 * (mix.map fun t => t.1 * cost10 t.2.1 t.2.2 s.val).sum
        < 18 * (mix.map Prod.fst).sum

private lemma bval_le_one (b : Bool) : bval b ≤ 1 := by
  cases b <;> decide

private lemma mask10_lt (p : Fin 10 → Bool) : mask10 p < 1024 := by
  have h0 := bval_le_one (p 0); have h1 := bval_le_one (p 1); have h2 := bval_le_one (p 2)
  have h3 := bval_le_one (p 3); have h4 := bval_le_one (p 4); have h5 := bval_le_one (p 5)
  have h6 := bval_le_one (p 6); have h7 := bval_le_one (p 7); have h8 := bval_le_one (p 8)
  have h9 := bval_le_one (p 9)
  unfold mask10
  omega

private lemma bit10_div_mod (a b c k : ℕ) (ha : a < 2 ^ k) (hb : b ≤ 1) :
    bit10 (a + 2 ^ k * b + 2 ^ (k + 1) * c) k = (b == 1) := by
  unfold bit10
  have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have heq : a + 2 ^ k * b + 2 ^ (k + 1) * c = 2 ^ k * (b + 2 * c) + a := by
    rw [Nat.pow_succ]; ring
  rw [heq, Nat.mul_add_div hpow, Nat.div_eq_of_lt ha, add_zero, Nat.add_mul_mod_self_left]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> rfl

private lemma bval_beq_one (b : Bool) : (bval b == 1) = b := by
  cases b <;> rfl

private lemma bit10_mask10 (p : Fin 10 → Bool) (i : Fin 10) :
    bit10 (mask10 p) i.val = p i := by
  have h0 := bval_le_one (p 0); have h1 := bval_le_one (p 1); have h2 := bval_le_one (p 2)
  have h3 := bval_le_one (p 3); have h4 := bval_le_one (p 4); have h5 := bval_le_one (p 5)
  have h6 := bval_le_one (p 6); have h7 := bval_le_one (p 7); have h8 := bval_le_one (p 8)
  have h9 := bval_le_one (p 9)
  fin_cases i
  · dsimp only; change bit10 (mask10 p) 0 = p 0
    rw [
      show mask10 p = 0 + 2 ^ 0 * bval (p 0) + 2 ^ (0 + 1) * (bval (p 1) + 2 * bval (p 2) + 4 * bval (p 3) + 8 * bval (p 4) + 16 * bval (p 5) + 32 * bval (p 6) + 64 * bval (p 7) + 128 * bval (p 8) + 256 * bval (p 9)) by unfold mask10; ring,
      bit10_div_mod _ _ _ 0 (by omega) h0, bval_beq_one]
  · dsimp only; change bit10 (mask10 p) 1 = p 1
    rw [
      show mask10 p = bval (p 0) + 2 ^ 1 * bval (p 1) + 2 ^ (1 + 1) * (bval (p 2) + 2 * bval (p 3) + 4 * bval (p 4) + 8 * bval (p 5) + 16 * bval (p 6) + 32 * bval (p 7) + 64 * bval (p 8) + 128 * bval (p 9)) by unfold mask10; ring,
      bit10_div_mod _ _ _ 1 (by omega) h1, bval_beq_one]
  · dsimp only; change bit10 (mask10 p) 2 = p 2
    rw [
      show mask10 p = (bval (p 0) + 2 * bval (p 1)) + 2 ^ 2 * bval (p 2) + 2 ^ (2 + 1) * (bval (p 3) + 2 * bval (p 4) + 4 * bval (p 5) + 8 * bval (p 6) + 16 * bval (p 7) + 32 * bval (p 8) + 64 * bval (p 9)) by unfold mask10; ring,
      bit10_div_mod _ _ _ 2 (by omega) h2, bval_beq_one]
  · dsimp only; change bit10 (mask10 p) 3 = p 3
    rw [
      show mask10 p = (bval (p 0) + 2 * bval (p 1) + 4 * bval (p 2)) + 2 ^ 3 * bval (p 3) + 2 ^ (3 + 1) * (bval (p 4) + 2 * bval (p 5) + 4 * bval (p 6) + 8 * bval (p 7) + 16 * bval (p 8) + 32 * bval (p 9)) by unfold mask10; ring,
      bit10_div_mod _ _ _ 3 (by omega) h3, bval_beq_one]
  · dsimp only; change bit10 (mask10 p) 4 = p 4
    rw [
      show mask10 p = (bval (p 0) + 2 * bval (p 1) + 4 * bval (p 2) + 8 * bval (p 3)) + 2 ^ 4 * bval (p 4) + 2 ^ (4 + 1) * (bval (p 5) + 2 * bval (p 6) + 4 * bval (p 7) + 8 * bval (p 8) + 16 * bval (p 9)) by unfold mask10; ring,
      bit10_div_mod _ _ _ 4 (by omega) h4, bval_beq_one]
  · dsimp only; change bit10 (mask10 p) 5 = p 5
    rw [
      show mask10 p = (bval (p 0) + 2 * bval (p 1) + 4 * bval (p 2) + 8 * bval (p 3) + 16 * bval (p 4)) + 2 ^ 5 * bval (p 5) + 2 ^ (5 + 1) * (bval (p 6) + 2 * bval (p 7) + 4 * bval (p 8) + 8 * bval (p 9)) by unfold mask10; ring,
      bit10_div_mod _ _ _ 5 (by omega) h5, bval_beq_one]
  · dsimp only; change bit10 (mask10 p) 6 = p 6
    rw [
      show mask10 p = (bval (p 0) + 2 * bval (p 1) + 4 * bval (p 2) + 8 * bval (p 3) + 16 * bval (p 4) + 32 * bval (p 5)) + 2 ^ 6 * bval (p 6) + 2 ^ (6 + 1) * (bval (p 7) + 2 * bval (p 8) + 4 * bval (p 9)) by unfold mask10; ring,
      bit10_div_mod _ _ _ 6 (by omega) h6, bval_beq_one]
  · dsimp only; change bit10 (mask10 p) 7 = p 7
    rw [
      show mask10 p = (bval (p 0) + 2 * bval (p 1) + 4 * bval (p 2) + 8 * bval (p 3) + 16 * bval (p 4) + 32 * bval (p 5) + 64 * bval (p 6)) + 2 ^ 7 * bval (p 7) + 2 ^ (7 + 1) * (bval (p 8) + 2 * bval (p 9)) by unfold mask10; ring,
      bit10_div_mod _ _ _ 7 (by omega) h7, bval_beq_one]
  · dsimp only; change bit10 (mask10 p) 8 = p 8
    rw [
      show mask10 p = (bval (p 0) + 2 * bval (p 1) + 4 * bval (p 2) + 8 * bval (p 3) + 16 * bval (p 4) + 32 * bval (p 5) + 64 * bval (p 6) + 128 * bval (p 7)) + 2 ^ 8 * bval (p 8) + 2 ^ (8 + 1) * bval (p 9) by unfold mask10; ring,
      bit10_div_mod _ _ _ 8 (by omega) h8, bval_beq_one]
  · dsimp only; change bit10 (mask10 p) 9 = p 9
    rw [
      show mask10 p = (bval (p 0) + 2 * bval (p 1) + 4 * bval (p 2) + 8 * bval (p 3) + 16 * bval (p 4) + 32 * bval (p 5) + 64 * bval (p 6) + 128 * bval (p 7) + 256 * bval (p 8)) + 2 ^ 9 * bval (p 9) + 2 ^ (9 + 1) * 0 by unfold mask10; ring,
      bit10_div_mod _ _ _ 9 (by omega) h9, bval_beq_one]

private lemma sumFin10_eq (h : ℕ → ℕ) :
    sumFin10 h = ∑ i : Fin 10, h i.val := by
  simp [sumFin10, Fin.sum_univ_succ, Nat.add_assoc]

private lemma countTrue10_eq (f s : ℕ) :
    countTrue10 f s = ∑ i : Fin 10, if bit10 s i.val = true ∧ bit10 f i.val = true then 1 else 0 := by
  unfold countTrue10
  rw [sumFin10_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases bit10 s i.val <;> cases bit10 f i.val <;> rfl

private lemma countFalse10_eq (f s : ℕ) :
    countFalse10 f s = ∑ i : Fin 10, if bit10 s i.val = true ∧ bit10 f i.val = false then 1 else 0 := by
  unfold countFalse10
  rw [sumFin10_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases bit10 s i.val <;> cases bit10 f i.val <;> rfl

private lemma two_mul_mono10 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj] (f : ℕ) :
    2 * mono10 H0 f =
      ∑ i : Fin 10, ∑ j : Fin 10, if H0.Adj i j ∧ bit10 f i.val = bit10 f j.val then 1 else 0 := by
  let P (i j : Fin 10) : Prop := H0.Adj i j ∧ bit10 f i.val = bit10 f j.val
  have hsym (i j : Fin 10) : P i j ↔ P j i :=
    ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  have hdiag (i : Fin 10) : ¬ P i i := fun h => H0.irrefl h.1
  have hsplit (i j : Fin 10) :
      (if P i j then (1 : ℕ) else 0) =
        (if i.val < j.val ∧ P i j then 1 else 0) + (if j.val < i.val ∧ P i j then 1 else 0) := by
    by_cases hij : i.val < j.val
    · have hji : ¬ j.val < i.val := by omega
      by_cases hp : P i j <;> simp [hij, hji, hp]
    · by_cases hji : j.val < i.val
      · by_cases hp : P i j <;> simp [hij, hji, hp]
      · have heq : i = j := Fin.ext (by omega)
        subst heq
        simp [hdiag]
  have hswap :
      (∑ i : Fin 10, ∑ j : Fin 10, if j.val < i.val ∧ P i j then (1 : ℕ) else 0) =
      (∑ i : Fin 10, ∑ j : Fin 10, if i.val < j.val ∧ P i j then (1 : ℕ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact if_congr (and_congr Iff.rfl (hsym j i)) rfl rfl
  change 2 * (∑ i : Fin 10, ∑ j : Fin 10, if i.val < j.val ∧ P i j then 1 else 0) =
    ∑ i : Fin 10, ∑ j : Fin 10, if P i j then 1 else 0
  simp_rw [hsplit, Finset.sum_add_distrib, hswap]
  omega

private lemma good10_of_iso {H0 H1 : SimpleGraph (Fin 10)} [DecidableRel H0.Adj] [DecidableRel H1.Adj]
    (σ : Equiv.Perm (Fin 10)) (hiso : ∀ i j : Fin 10, H0.Adj i j ↔ H1.Adj (σ i) (σ j))
    (h1 : Good10 H1) : Good10 H0 := by
  rcases h1 with ⟨mix, hmix⟩
  let pullF (f : ℕ) : ℕ := mask10 (fun i => bit10 f (σ i).val)
  refine ⟨mix.map (fun t => (t.1, pullF t.2.1, t.2.2)), ?_⟩
  intro s hs
  let s1 : Fin 1024 := ⟨mask10 (fun i => bit10 s.val (σ.symm i).val), mask10_lt _⟩
  have hs1 : ∀ i j : Fin 10, bit10 s1.val i.val = true → bit10 s1.val j.val = true → ¬ H1.Adj i j := by
    intro i j hi hj hadj
    have hi' : bit10 s.val (σ.symm i).val = true := by
      simpa [s1, bit10_mask10] using hi
    have hj' : bit10 s.val (σ.symm j).val = true := by
      simpa [s1, bit10_mask10] using hj
    have hadj0 : H0.Adj (σ.symm i) (σ.symm j) := by
      rw [hiso, σ.apply_symm_apply, σ.apply_symm_apply]
      exact hadj
    exact hs (σ.symm i) (σ.symm j) hi' hj' hadj0
  have hmono (f : ℕ) : mono10 H0 (pullF f) = mono10 H1 f := by
    have h2 : 2 * mono10 H0 (pullF f) = 2 * mono10 H1 f := by
      rw [two_mul_mono10, two_mul_mono10]
      have hrew :
          (∑ i : Fin 10, ∑ j : Fin 10,
            if H0.Adj i j ∧ bit10 (pullF f) i.val = bit10 (pullF f) j.val then (1 : ℕ) else 0) =
          (∑ i : Fin 10, ∑ j : Fin 10,
            if H1.Adj (σ i) (σ j) ∧ bit10 f (σ i).val = bit10 f (σ j).val then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact if_congr (and_congr (hiso i j) (by simp [pullF, bit10_mask10])) rfl rfl
      rw [hrew]
      rw [Equiv.sum_comp σ (fun a => ∑ j : Fin 10, if H1.Adj a (σ j) ∧ bit10 f a.val = bit10 f (σ j).val then (1 : ℕ) else 0)]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Equiv.sum_comp σ (fun b => if H1.Adj a b ∧ bit10 f a.val = bit10 f b.val then (1 : ℕ) else 0)
    omega
  have hcost (f : ℕ) (bv : Bool) : cost10 (pullF f) bv s.val = cost10 f bv s1.val := by
    have hct : countTrue10 (pullF f) s.val = countTrue10 f s1.val := by
      rw [countTrue10_eq, countTrue10_eq]
      rw [← Equiv.sum_comp σ.symm (fun i => if bit10 s.val i.val = true ∧ bit10 (pullF f) i.val = true then (1 : ℕ) else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [pullF, s1, bit10_mask10]
    have hcf : countFalse10 (pullF f) s.val = countFalse10 f s1.val := by
      rw [countFalse10_eq, countFalse10_eq]
      rw [← Equiv.sum_comp σ.symm (fun i => if bit10 s.val i.val = true ∧ bit10 (pullF f) i.val = false then (1 : ℕ) else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [pullF, s1, bit10_mask10]
    simp only [cost10, hct, hcf]
  have hbound := hmix s1 hs1
  simp only [List.map_map, Function.comp_def, hmono, hcost] at hbound ⊢
  exact hbound

private lemma nonproper_extension {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V)
    (indep : ∀ i ∈ N, ∀ j ∈ N, ¬ G.Adj i j) (base : V → Bool) :
    let charge (i : V) (b : Bool) := ∑ j ∈ Nᶜ, if G.Adj i j ∧ b = base j then (1 : ℕ) else 0
    ∃ c : V → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        (∑ i ∈ Nᶜ, ∑ j ∈ Nᶜ, if G.Adj i j ∧ base i = base j then (1 : ℕ) else 0)
        + 2 * (∑ i ∈ N, min (charge i false) (charge i true)) := by
  classical
  intro charge
  let selected (i : V) := if charge i false ≤ charge i true then false else true
  let c (i : V) := if i ∈ N then selected i else base i
  let terms (i j : V) := if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0
  have chargeMin (i : V) : charge i (selected i) = min (charge i false) (charge i true) := by
    unfold selected
    split
    · rw [min_eq_left (by assumption)]
    · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge (by assumption)))]
  have noNN {i j : V} (hi : i ∈ N) (hj : j ∈ N) : terms i j = 0 :=
    if_neg fun e => indep i hi j hj e.1
  have cross (i : V) (hi : i ∈ N) :
      (∑ j ∈ Nᶜ, terms i j) = min (charge i false) (charge i true) := by
    rw [← chargeMin]
    unfold charge
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [terms, c, if_pos hi, if_neg (mem_compl.mp hj)]
  have ccEq :
      (∑ i ∈ Nᶜ, ∑ j ∈ Nᶜ, terms i j) =
        ∑ i ∈ Nᶜ, ∑ j ∈ Nᶜ, if G.Adj i j ∧ base i = base j then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [terms, c, if_neg (mem_compl.mp hi), if_neg (mem_compl.mp hj)]
  have symmetry (i j : V) : terms i j = terms j i := by
    unfold terms
    exact if_congr ⟨fun e => ⟨e.1.symm, e.2.symm⟩, fun e => ⟨e.1.symm, e.2.symm⟩⟩ rfl rfl
  refine ⟨c, ?_⟩
  change (∑ i, ∑ j, terms i j) = _
  rw [← sum_add_sum_compl N]
  have row_split (i : V) : (∑ j, terms i j) = (∑ j ∈ N, terms i j) + ∑ j ∈ Nᶜ, terms i j :=
    (sum_add_sum_compl N (terms i)).symm
  simp_rw [row_split, sum_add_distrib]
  have nn : (∑ i ∈ N, ∑ j ∈ N, terms i j) = 0 := by
    calc
      _ = ∑ i ∈ N, ∑ j ∈ N, (0 : ℕ) :=
        Finset.sum_congr rfl fun _ hi => Finset.sum_congr rfl fun _ hj => noNN hi hj
      _ = 0 := by simp
  rw [nn, zero_add, ccEq]
  have hflip : (∑ i ∈ Nᶜ, ∑ j ∈ N, terms i j) = ∑ i ∈ N, ∑ j ∈ Nᶜ, terms i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => symmetry j i
  rw [hflip]
  have hcross : (∑ i ∈ N, ∑ j ∈ Nᶜ, terms i j) = ∑ i ∈ N, min (charge i false) (charge i true) :=
    Finset.sum_congr rfl cross
  rw [hcross]
  omega

private lemma exists_lt_of_weighted_sum_lt {α : Type*} (L : List (ℕ × α)) (g : α → ℕ) (B : ℕ)
    (hlt : (L.map fun t => t.1 * g t.2).sum < B * (L.map Prod.fst).sum) :
    ∃ t ∈ L, g t.2 < B := by
  induction L with
  | nil => simp at hlt
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add] at hlt
    by_cases h1 : hd.1 * g hd.2 < B * hd.1
    · refine ⟨hd, List.mem_cons_self, ?_⟩
      by_contra hge
      push Not at hge
      have : B * hd.1 ≤ hd.1 * g hd.2 := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left hd.1 hge
      omega
    · have h2 : (tl.map fun t => t.1 * g t.2).sum < B * (tl.map Prod.fst).sum := by omega
      obtain ⟨t, ht, hgt⟩ := ih h2
      exact ⟨t, List.mem_cons_of_mem hd ht, hgt⟩

private lemma list_sum_map_add {α : Type*} (L : List α) (f₁ f₂ : α → ℕ) :
    (L.map fun x => f₁ x + f₂ x).sum = (L.map f₁).sum + (L.map f₂).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private lemma list_sum_map_finset_sum {α β : Type*} (L : List α) (s : Finset β) (f : α → β → ℕ) :
    (L.map fun x => ∑ y ∈ s, f x y).sum = ∑ y ∈ s, (L.map fun x => f x y).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma cut_of_good10 (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 22) (deg : G.degree v = 11)
    (e : Fin 10 ≃ ↥((insert v (G.neighborFinset v))ᶜ : Finset (Fin 22)))
    (hgood : Good10 (G.comap fun i : Fin 10 => (e i).val)) :
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 := by
  classical
  let N := G.neighborFinset v
  let W := (insert v N)ᶜ
  let H0 : SimpleGraph (Fin 10) := G.comap fun i : Fin 10 => (e i).val
  have hNcard : N.card = 11 := by
    rw [show N = G.neighborFinset v from rfl, card_neighborFinset_eq_degree, deg]
  have hindepN : ∀ x ∈ N, ∀ y ∈ N, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact tri _ (is3Clique_triple_iff.mpr ⟨(mem_neighborFinset G v x).mp hx,
      (mem_neighborFinset G v y).mp hy, hxy⟩)
  have hvnotW : v ∉ W := by simp [W]
  have hNc : Nᶜ = insert v W := by
    ext x
    simp only [mem_compl, mem_insert, W, N]
    by_cases h : x = v <;> simp [h, G.notMem_neighborFinset_self v]
  let nbrMask (u : Fin 22) : ℕ := mask10 (fun i : Fin 10 => decide (G.Adj u (e i).val))
  have hnbr_indep (u : Fin 22) (hu : u ∈ N) :
      ∀ i j : Fin 10, bit10 (nbrMask u) i.val = true → bit10 (nbrMask u) j.val = true → ¬ H0.Adj i j := by
    intro i j hi hj hadj
    have hui : G.Adj u (e i).val := by
      have h1 : decide (G.Adj u (e i).val) = true := by simpa [nbrMask, bit10_mask10] using hi
      exact of_decide_eq_true h1
    have huj : G.Adj u (e j).val := by
      have h2 : decide (G.Adj u (e j).val) = true := by simpa [nbrMask, bit10_mask10] using hj
      exact of_decide_eq_true h2
    exact tri _ (is3Clique_triple_iff.mpr ⟨hui, huj, hadj⟩)
  have hex_one (f : ℕ) (bv : Bool) :
      ∃ c : Fin 22 → Bool,
        (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
          2 * (mono10 H0 f + ∑ u ∈ N, cost10 f bv (nbrMask u)) := by
    let base (x : Fin 22) : Bool :=
      if hx : x ∈ W then bit10 f (e.symm ⟨x, hx⟩).val else bv
    obtain ⟨c, hc⟩ := nonproper_extension G N hindepN base
    refine ⟨c, ?_⟩
    have hinside :
        (∑ i ∈ Nᶜ, ∑ j ∈ Nᶜ, if G.Adj i j ∧ base i = base j then (1 : ℕ) else 0) =
          2 * mono10 H0 f := by
      have hnoV (x : Fin 22) (hx : x ∈ Nᶜ) : ¬ G.Adj v x := by
        intro hvx
        exact (mem_compl.mp hx) ((mem_neighborFinset G v x).mpr hvx)
      have hnoV' (x : Fin 22) (hx : x ∈ Nᶜ) : ¬ G.Adj x v := fun h => hnoV x hx h.symm
      rw [hNc, Finset.sum_insert hvnotW]
      have hvrow : (∑ j ∈ insert v W, if G.Adj v j ∧ base v = base j then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => if_neg fun h => hnoV j (hNc ▸ hj) h.1
      rw [hvrow, zero_add]
      have hWrow :
          (∑ i ∈ W, ∑ j ∈ insert v W, if G.Adj i j ∧ base i = base j then (1 : ℕ) else 0) =
          (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ base i = base j then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_insert hvnotW, if_neg (fun h => hnoV' i (hNc ▸ mem_insert_of_mem hi) h.1), zero_add]
      rw [hWrow, two_mul_mono10]
      rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiW : (e i).val ∈ W := (e i).property
      have hjW : (e j).val ∈ W := (e j).property
      have hbi : base (e i).val = bit10 f i.val := by
        simp [base, hiW]
      have hbj : base (e j).val = bit10 f j.val := by
        simp [base, hjW]
      exact if_congr (and_congr Iff.rfl (by rw [hbi, hbj])) rfl rfl
    have hcharge (u : Fin 22) (hu : u ∈ N) :
        min (∑ j ∈ Nᶜ, if G.Adj u j ∧ false = base j then (1 : ℕ) else 0)
            (∑ j ∈ Nᶜ, if G.Adj u j ∧ true = base j then (1 : ℕ) else 0) =
          cost10 f bv (nbrMask u) := by
      have huv : G.Adj u v := ((mem_neighborFinset G v u).mp hu).symm
      have hbv : base v = bv := by simp [base, hvnotW]
      have hsumB (b : Bool) :
          (∑ j ∈ Nᶜ, if G.Adj u j ∧ b = base j then (1 : ℕ) else 0) =
            (∑ i : Fin 10, if bit10 (nbrMask u) i.val = true ∧ bit10 f i.val = b then (1 : ℕ) else 0)
            + (if b = bv then 1 else 0) := by
        rw [hNc, Finset.sum_insert hvnotW, if_congr (show (G.Adj u v ∧ b = base v) ↔ b = bv by simp [huv, hbv]) rfl rfl]
        rw [Nat.add_comm]
        refine congrArg (· + if b = bv then (1 : ℕ) else 0) ?_
        rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiW : (e i).val ∈ W := (e i).property
        have hbi : base (e i).val = bit10 f i.val := by simp [base, hiW]
        have hbit : bit10 (nbrMask u) i.val = true ↔ G.Adj u (e i).val := by
          simp [nbrMask, bit10_mask10]
        exact if_congr (and_congr hbit.symm (by rw [hbi, eq_comm])) rfl rfl
      have hfalse := hsumB false
      have htrue := hsumB true
      rw [hfalse, htrue]
      unfold cost10
      rw [countFalse10_eq, countTrue10_eq]
      cases bv <;> simp
    rw [hc, hinside]
    have hsumC :
        (∑ u ∈ N, min (∑ j ∈ Nᶜ, if G.Adj u j ∧ false = base j then (1 : ℕ) else 0)
                      (∑ j ∈ Nᶜ, if G.Adj u j ∧ true = base j then (1 : ℕ) else 0)) =
        ∑ u ∈ N, cost10 f bv (nbrMask u) :=
      Finset.sum_congr rfl hcharge
    rw [hsumC]
    omega
  rcases hgood with ⟨mix, hmix⟩
  let M : ℕ := (mix.map fun t => t.1 * mono10 H0 t.2.1).sum
  let Wtot : ℕ := (mix.map Prod.fst).sum
  have hperU (u : Fin 22) (hu : u ∈ N) :
      M + 11 * (mix.map fun t => t.1 * cost10 t.2.1 t.2.2 (nbrMask u)).sum < 18 * Wtot :=
    hmix ⟨nbrMask u, mask10_lt _⟩ (hnbr_indep u hu)
  have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
  have hsumLt :
      (∑ u ∈ N, (M + 11 * (mix.map fun t => t.1 * cost10 t.2.1 t.2.2 (nbrMask u)).sum)) <
        ∑ _u ∈ N, (18 * Wtot) :=
    Finset.sum_lt_sum_of_nonempty hNne hperU
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hNcard, smul_eq_mul, smul_eq_mul,
    ← Finset.mul_sum] at hsumLt
  have hcomb :
      M + ∑ u ∈ N, (mix.map fun t => t.1 * cost10 t.2.1 t.2.2 (nbrMask u)).sum < 18 * Wtot := by
    omega
  have heq_sum :
      (mix.map fun t => t.1 * (mono10 H0 t.2.1 + ∑ u ∈ N, cost10 t.2.1 t.2.2 (nbrMask u))).sum =
        M + ∑ u ∈ N, (mix.map fun t => t.1 * cost10 t.2.1 t.2.2 (nbrMask u)).sum := by
    have hmul :
        (mix.map fun t => t.1 * (mono10 H0 t.2.1 + ∑ u ∈ N, cost10 t.2.1 t.2.2 (nbrMask u))) =
        (mix.map fun t => t.1 * mono10 H0 t.2.1 + ∑ u ∈ N, t.1 * cost10 t.2.1 t.2.2 (nbrMask u)) := by
      refine List.map_congr_left fun t _ => ?_
      rw [Nat.mul_add, Finset.mul_sum]
    rw [hmul, list_sum_map_add, list_sum_map_finset_sum]
  have hlt_mix :
      (mix.map fun t => t.1 * (mono10 H0 t.2.1 + ∑ u ∈ N, cost10 t.2.1 t.2.2 (nbrMask u))).sum <
        18 * (mix.map Prod.fst).sum := by
    rw [heq_sum]
    exact hcomb
  obtain ⟨⟨w, f, bv⟩, _, hgood_one⟩ :=
    exists_lt_of_weighted_sum_lt mix (fun p => mono10 H0 p.1 + ∑ u ∈ N, cost10 p.1 p.2 (nbrMask u)) 18 hlt_mix
  dsimp only at hgood_one
  obtain ⟨c, hc⟩ := hex_one f bv
  exact ⟨c, by omega⟩

/- ### Part 2: Pruned recursive certificate engine -/

def monoNat (g f : ℕ) : ℕ :=
  sumFin10 fun i => sumFin10 fun j =>
    if i < j && gEdge g i j && (bit10 f i == bit10 f j) then 1 else 0

def edgeCountNat (g : ℕ) : ℕ :=
  sumFin10 fun i => sumFin10 fun j => if i < j && gEdge g i j then 1 else 0

def edgesInNat (g s : ℕ) : ℕ :=
  sumFin10 fun i => sumFin10 fun j =>
    if i < j && bit10 s i && bit10 s j && gEdge g i j then 1 else 0

def countNbrsBelow (g v s : ℕ) : ℕ :=
  sumFin10 fun j => if j < v && bit10 s j && gEdge g j v then 1 else 0

def reqViolatedAt (req : List (ℕ × ℕ)) (v s : ℕ) : Bool :=
  req.any fun p => p.2 == v && p.1 < v && bit10 s p.1

def certGo (g maxMiss : ℕ) (req : List (ℕ × ℕ)) (mix : List (ℕ × ℕ × Bool))
    (ms lim : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, s, _ => decide (ms + 11 * (mix.map fun t => t.1 * cost10 t.2.1 t.2.2 s).sum < lim)
  | k + 1, v, s, eCnt =>
    if certGo g maxMiss req mix ms lim k (v + 1) s eCnt then
      let added := countNbrsBelow g v s
      if eCnt + added ≤ maxMiss && !reqViolatedAt req v s then
        certGo g maxMiss req mix ms lim k (v + 1) (s + 2 ^ v) (eCnt + added)
      else
        true
    else
      false

def certOk (g maxMiss : ℕ) (req : List (ℕ × ℕ)) (mix : List (ℕ × ℕ × Bool)) : Bool :=
  let ms := (mix.map fun t => t.1 * monoNat g t.2.1).sum
  let lim := 18 * (mix.map Prod.fst).sum
  certGo g maxMiss req mix ms lim 10 0 0 0

private def trunc10 (s v : ℕ) : ℕ := s % 2 ^ v

private def edgesBelow (g v s : ℕ) : ℕ :=
  sumFin10 fun j => sumFin10 fun i =>
    if i < j && j < v && bit10 s i && bit10 s j && gEdge g i j then 1 else 0

private lemma bit10_trunc10 (s v j : ℕ) :
    bit10 (trunc10 s v) j = if j < v then bit10 s j else false := by
  by_cases hj : j < v
  · simp only [hj, ↓reduceIte, bit10, trunc10]
    have hpow : 2 ^ v = 2 ^ j * (2 * 2 ^ (v - j - 1)) := by
      have h1 : v = j + (1 + (v - j - 1)) := by omega
      conv_lhs => rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hdiv : (s % 2 ^ v) / 2 ^ j % 2 = (s / 2 ^ j) % 2 := by
      have h2j : 0 < 2 ^ j := Nat.pow_pos (by decide)
      have hq : s = 2 ^ j * ((2 * 2 ^ (v - j - 1)) * (s / 2 ^ v)) + s % 2 ^ v := by
        calc s = 2 ^ v * (s / 2 ^ v) + s % 2 ^ v := (Nat.div_add_mod s (2 ^ v)).symm
          _ = 2 ^ j * ((2 * 2 ^ (v - j - 1)) * (s / 2 ^ v)) + s % 2 ^ v := by rw [hpow]; ring
      have hd : s / 2 ^ j = (2 * 2 ^ (v - j - 1)) * (s / 2 ^ v) + (s % 2 ^ v) / 2 ^ j := by
        have := congrArg (fun x => x / 2 ^ j) hq
        rw [Nat.mul_add_div h2j] at this
        exact this
      rw [hd]
      have heven : (2 * 2 ^ (v - j - 1)) * (s / 2 ^ v) = 2 * (2 ^ (v - j - 1) * (s / 2 ^ v)) := by ring
      rw [heven, Nat.mul_add_mod]
    rw [hdiv]
  · simp only [hj, ↓reduceIte, bit10, trunc10, beq_eq_false_iff_ne]
    have hle : 2 ^ v ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : s % 2 ^ v < 2 ^ j := lt_of_lt_of_le (Nat.mod_lt s (Nat.pow_pos (by decide))) hle
    rw [Nat.div_eq_of_lt hlt]
    decide

private lemma trunc10_succ (s v : ℕ) :
    trunc10 s (v + 1) = trunc10 s v + if bit10 s v then 2 ^ v else 0 := by
  unfold trunc10 bit10
  have h1 : 2 ^ (v + 1) = 2 ^ v * 2 := by rw [Nat.pow_succ]
  rw [h1, Nat.mod_mul]
  have hmod2 : (s / 2 ^ v) % 2 = 0 ∨ (s / 2 ^ v) % 2 = 1 := by omega
  rcases hmod2 with h0 | h1'
  · simp [h0]
  · simp [h1', Nat.add_comm]

private lemma edgesBelow_zero (g s : ℕ) : edgesBelow g 0 s = 0 := by
  simp [edgesBelow, sumFin10]

private lemma edgesBelow_ten (g s : ℕ) : edgesBelow g 10 s = edgesInNat g s := by
  unfold edgesBelow edgesInNat
  rw [sumFin10_eq, sumFin10_eq]
  simp_rw [sumFin10_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val < 10 := j.isLt
  simp [hj]

private lemma edgesBelow_le_edgesInNat (g v s : ℕ) : edgesBelow g v s ≤ edgesInNat g s := by
  rw [← edgesBelow_ten]
  unfold edgesBelow
  rw [sumFin10_eq, sumFin10_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sumFin10_eq, sumFin10_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : (decide (i.val < j.val) && decide (j.val < v) && bit10 s i.val && bit10 s j.val && gEdge g i.val j.val) = true
  · rw [if_pos h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hj10 : j.val < 10 := j.isLt
    rw [if_pos (by simp [h.1.1.1.1, hj10, h.1.1.2, h.1.2, h.2])]
  · rw [if_neg h]; exact Nat.zero_le _

private lemma edgesBelow_succ (g v s : ℕ) (hv : v < 10) :
    edgesBelow g (v + 1) s =
      edgesBelow g v s + if bit10 s v then countNbrsBelow g v (trunc10 s v) else 0 := by
  unfold edgesBelow countNbrsBelow
  rw [sumFin10_eq, sumFin10_eq]
  simp_rw [sumFin10_eq]
  have hv_fin : (⟨v, hv⟩ : Fin 10) ∈ (univ : Finset (Fin 10)) := mem_univ _
  have hterm (j : Fin 10) :
      (∑ i : Fin 10, if i.val < j.val && j.val < v + 1 && bit10 s i.val && bit10 s j.val && gEdge g i.val j.val then (1 : ℕ) else 0) =
      (∑ i : Fin 10, if i.val < j.val && j.val < v && bit10 s i.val && bit10 s j.val && gEdge g i.val j.val then (1 : ℕ) else 0) +
      if j.val = v then (if bit10 s v then ∑ i : Fin 10, if i.val < v && bit10 (trunc10 s v) i.val && gEdge g i.val v then (1 : ℕ) else 0 else 0) else 0 := by
    by_cases hjv : j.val = v
    · subst hjv
      have hzero : (∑ i : Fin 10, if i.val < j.val && j.val < j.val && bit10 s i.val && bit10 s j.val && gEdge g i.val j.val then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => by simp
      rw [hzero, zero_add, if_pos rfl]
      cases hb : bit10 s j.val
      · simp
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i.val < j.val
        · simp [hij, bit10_trunc10, hb]
        · simp [hij]
    · rw [if_neg hjv, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : (j.val < v + 1) ↔ (j.val < v) := by omega
      simp [heq]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨v, hv⟩]
  · simp
  · intro b _ hne
    have : b.val ≠ v := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact absurd (mem_univ _) h

private lemma certGo_sound (g maxMiss : ℕ) (req : List (ℕ × ℕ)) (mix : List (ℕ × ℕ × Bool))
    (ms lim : ℕ) (k v s : ℕ) (hkv : v + k = 10) (hs : s < 1024)
    (hmiss : edgesInNat g s ≤ maxMiss)
    (hreq : ∀ p ∈ req, p.1 < p.2 → ¬ (bit10 s p.1 = true ∧ bit10 s p.2 = true))
    (hok : certGo g maxMiss req mix ms lim k v (trunc10 s v) (edgesBelow g v s) = true) :
    ms + 11 * (mix.map fun t => t.1 * cost10 t.2.1 t.2.2 s).sum < lim := by
  induction k generalizing v with
  | zero =>
    have hv10 : v = 10 := by omega
    subst hv10
    have htr : trunc10 s 10 = s := Nat.mod_eq_of_lt hs
    rw [htr] at hok
    exact of_decide_eq_true hok
  | succ k ih =>
    unfold certGo at hok
    split at hok
    · rename_i hleft
      have hv10 : v < 10 := by omega
      cases hb : bit10 s v
      · have htr : trunc10 s (v + 1) = trunc10 s v := by rw [trunc10_succ, hb]; simp
        have heb : edgesBelow g (v + 1) s = edgesBelow g v s := by rw [edgesBelow_succ g v s hv10, hb]; simp
        exact ih (v + 1) (by omega) (by rw [htr, heb]; exact hleft)
      · have htr : trunc10 s (v + 1) = trunc10 s v + 2 ^ v := by rw [trunc10_succ, hb]; simp
        have heb : edgesBelow g (v + 1) s = edgesBelow g v s + countNbrsBelow g v (trunc10 s v) := by
          rw [edgesBelow_succ g v s hv10, hb]; simp
        have hle : edgesBelow g v s + countNbrsBelow g v (trunc10 s v) ≤ maxMiss := by
          rw [← heb]
          exact le_trans (edgesBelow_le_edgesInNat g (v + 1) s) hmiss
        have hreqv : reqViolatedAt req v (trunc10 s v) = false := by
          unfold reqViolatedAt
          rw [List.any_eq_false]
          intro p hp
          by_cases h2 : p.2 = v
          · by_cases h1 : p.1 < v
            · have hp12 : p.1 < p.2 := by omega
              have hforb : bit10 s p.1 = false := by
                cases hbi : bit10 s p.1
                · rfl
                · exfalso; exact hreq p hp hp12 ⟨hbi, h2 ▸ hb⟩
              simp [h2, h1, bit10_trunc10, hforb]
            · simp [h1]
          · simp [h2]
        have hcond : (decide (edgesBelow g v s + countNbrsBelow g v (trunc10 s v) ≤ maxMiss) &&
            !reqViolatedAt req v (trunc10 s v)) = true := by
          simp [hle, hreqv]
        rw [if_pos hcond] at hok
        exact ih (v + 1) (by omega) (by rw [htr, heb]; exact hok)
    · simp at hok

private lemma edgeFinset_card_eq_lt_sum (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj] :
    H0.edgeFinset.card =
      ∑ i : Fin 10, ∑ j : Fin 10, if i.val < j.val ∧ H0.Adj i j then 1 else 0 := by
  have h2 : 2 * H0.edgeFinset.card =
      ∑ i : Fin 10, ∑ j : Fin 10, if H0.Adj i j then 1 else 0 := by
    rw [← H0.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← H0.card_neighborFinset_eq_degree, H0.neighborFinset_eq_filter, Finset.card_filter]
  have hsplit (i j : Fin 10) :
      (if H0.Adj i j then (1 : ℕ) else 0) =
        (if i.val < j.val ∧ H0.Adj i j then 1 else 0) + (if j.val < i.val ∧ H0.Adj i j then 1 else 0) := by
    by_cases hij : i.val < j.val
    · have hji : ¬ j.val < i.val := by omega
      by_cases ha : H0.Adj i j <;> simp [hij, hji, ha]
    · by_cases hji : j.val < i.val
      · by_cases ha : H0.Adj i j <;> simp [hij, hji, ha]
      · have heq : i = j := Fin.ext (by omega)
        subst heq
        simp [H0.irrefl]
  have hswap :
      (∑ i : Fin 10, ∑ j : Fin 10, if j.val < i.val ∧ H0.Adj i j then (1 : ℕ) else 0) =
      (∑ i : Fin 10, ∑ j : Fin 10, if i.val < j.val ∧ H0.Adj i j then (1 : ℕ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact if_congr (and_congr Iff.rfl (H0.adj_comm j i)) rfl rfl
  simp_rw [hsplit, Finset.sum_add_distrib, hswap] at h2
  omega

private lemma mono10_le_monoNat (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (g : ℕ) (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge g i.val j.val = true)
    (f : ℕ) : mono10 H0 f ≤ monoNat g f := by
  unfold mono10 monoNat
  rw [sumFin10_eq]
  simp_rw [sumFin10_eq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : i.val < j.val ∧ H0.Adj i j ∧ bit10 f i.val = bit10 f j.val
  · have hge := hsub i j h.1 h.2.1
    simp [h.1, h.2.1, h.2.2, hge]
  · rw [if_neg h]; exact Nat.zero_le _

private lemma edgeFinset_le_edgeCountNat (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (g : ℕ) (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge g i.val j.val = true) :
    H0.edgeFinset.card ≤ edgeCountNat g := by
  rw [edgeFinset_card_eq_lt_sum]
  unfold edgeCountNat
  rw [sumFin10_eq]
  simp_rw [sumFin10_eq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : i.val < j.val ∧ H0.Adj i j
  · simp [h.1, h.2, hsub i j h.1 h.2]
  · rw [if_neg h]; exact Nat.zero_le _

private lemma edgesInNat_le_missing (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (g : ℕ) (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge g i.val j.val = true)
    (s : ℕ) (hindep : ∀ i j : Fin 10, bit10 s i.val = true → bit10 s j.val = true → ¬ H0.Adj i j) :
    edgesInNat g s + H0.edgeFinset.card ≤ edgeCountNat g := by
  rw [edgeFinset_card_eq_lt_sum]
  unfold edgesInNat edgeCountNat
  rw [sumFin10_eq, sumFin10_eq]
  simp_rw [sumFin10_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h1 : i.val < j.val ∧ H0.Adj i j
  · have hge := hsub i j h1.1 h1.2
    have hnot : ¬ (bit10 s i.val = true ∧ bit10 s j.val = true) :=
      fun ⟨hi, hj⟩ => hindep i j hi hj h1.2
    have hb : (decide (i.val < j.val) && bit10 s i.val && bit10 s j.val && gEdge g i.val j.val) = false := by
      cases hbi : bit10 s i.val <;> cases hbj : bit10 s j.val <;> simp_all
    rw [if_pos h1, hb, if_neg Bool.false_ne_true, if_pos (by simp [h1.1, hge])]
  · rw [if_neg h1, add_zero]
    by_cases h2 : (decide (i.val < j.val) && bit10 s i.val && bit10 s j.val && gEdge g i.val j.val) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.1.1.1, h2.1.1.2, h2.1.2, h2.2]
    · rw [if_neg h2]; exact Nat.zero_le _

private lemma list_sum_map_le {α : Type*} (L : List α) (f₁ f₂ : α → ℕ)
    (h : ∀ x ∈ L, f₁ x ≤ f₂ x) : (L.map f₁).sum ≤ (L.map f₂).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h hd List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem hd hx))

private lemma good10_of_certOk (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (g maxMiss : ℕ) (req : List (ℕ × ℕ)) (mix : List (ℕ × ℕ × Bool))
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge g i.val j.val = true)
    (hbudget : edgeCountNat g ≤ H0.edgeFinset.card + maxMiss)
    (hreq : ∀ p ∈ req, ∃ (hi : p.1 < 10) (hj : p.2 < 10), p.1 < p.2 ∧ H0.Adj ⟨p.1, hi⟩ ⟨p.2, hj⟩)
    (hok : certOk g maxMiss req mix = true) :
    Good10 H0 := by
  refine ⟨mix, fun s hs => ?_⟩
  have hmiss : edgesInNat g s.val ≤ maxMiss := by
    have h1 := edgesInNat_le_missing H0 g hsub s.val hs
    omega
  have hreqs : ∀ p ∈ req, p.1 < p.2 → ¬ (bit10 s.val p.1 = true ∧ bit10 s.val p.2 = true) := by
    intro p hp _ ⟨hbi, hbj⟩
    obtain ⟨hi, hj, _, hadj⟩ := hreq p hp
    exact hs ⟨p.1, hi⟩ ⟨p.2, hj⟩ hbi hbj hadj
  have hcert : certGo g maxMiss req mix
      ((mix.map fun t => t.1 * monoNat g t.2.1).sum) (18 * (mix.map Prod.fst).sum)
      10 0 (trunc10 s.val 0) (edgesBelow g 0 s.val) = true := by
    have htr0 : trunc10 s.val 0 = 0 := by unfold trunc10; simp [Nat.mod_one]
    rw [htr0, edgesBelow_zero]
    exact hok
  have hgt := certGo_sound g maxMiss req mix _ _ 10 0 s.val (by omega) s.isLt hmiss hreqs hcert
  have hmono : (mix.map fun t => t.1 * mono10 H0 t.2.1).sum ≤
      (mix.map fun t => t.1 * monoNat g t.2.1).sum :=
    list_sum_map_le mix _ _ fun t _ => Nat.mul_le_mul_left t.1 (mono10_le_monoNat H0 g hsub t.2.1)
  omega

def edgeMatch (g : ℕ) (rem : List (ℕ × ℕ)) (g' : ℕ) : Bool :=
  (List.finRange 10).all fun i =>
    (List.finRange 10).all fun j =>
      if i.val < j.val then
        gEdge g' i.val j.val == (gEdge g i.val j.val && !(rem.any fun p => i.val == p.1 && j.val == p.2))
      else
        true

def entryOk (g : ℕ) (e : List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool)) : Bool :=
  edgeMatch g e.1 e.2.1 &&
  (edgeCountNat e.2.1 + e.1.length == edgeCountNat g) &&
  certOk e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2

private lemma good10_of_entry (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (g : ℕ) (e : List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool))
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge g i.val j.val = true)
    (hmiss : ∀ p ∈ e.1, ∀ (hi : p.1 < 10) (hj : p.2 < 10), ¬ H0.Adj ⟨p.1, hi⟩ ⟨p.2, hj⟩)
    (hbudget : edgeCountNat g ≤ H0.edgeFinset.card + e.2.2.1 + e.1.length)
    (hreq : ∀ p ∈ e.2.2.2.1, ∃ (hi : p.1 < 10) (hj : p.2 < 10), p.1 < p.2 ∧ H0.Adj ⟨p.1, hi⟩ ⟨p.2, hj⟩)
    (hok : entryOk g e = true) :
    Good10 H0 := by
  unfold entryOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨hmatch, hcnt⟩, hcert⟩
  have hsub' : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge e.2.1 i.val j.val = true := by
    intro i j hij hadj
    unfold edgeMatch at hmatch
    rw [List.all_eq_true] at hmatch
    have hm1 := hmatch i (List.mem_finRange i)
    rw [List.all_eq_true] at hm1
    have hm2 := hm1 j (List.mem_finRange j)
    rw [if_pos hij, beq_iff_eq] at hm2
    rw [hm2]
    have hg := hsub i j hij hadj
    have hnotrem : (e.1.any fun p => i.val == p.1 && j.val == p.2) = false := by
      rw [List.any_eq_false]
      intro p hp
      by_cases h1 : i.val = p.1 ∧ j.val = p.2
      · exfalso
        have hi : p.1 < 10 := h1.1 ▸ i.isLt
        have hj : p.2 < 10 := h1.2 ▸ j.isLt
        have hi_eq : (⟨p.1, hi⟩ : Fin 10) = i := Fin.ext h1.1.symm
        have hj_eq : (⟨p.2, hj⟩ : Fin 10) = j := Fin.ext h1.2.symm
        exact hmiss p hp hi hj (by rw [hi_eq, hj_eq]; exact hadj)
      · cases h1' : (i.val == p.1) <;> cases h2' : (j.val == p.2) <;> simp_all
    simp [hg, hnotrem]
  exact good10_of_certOk H0 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 hsub' (by omega) hreq hcert

def nonMonoIncNat (g v f : ℕ) : ℕ :=
  sumFin10 fun u =>
    if (u < v && gEdge g u v && (bit10 f u != bit10 f v)) ||
       (v < u && gEdge g v u && (bit10 f v != bit10 f u)) then 1 else 0

def degNat (g v : ℕ) : ℕ :=
  sumFin10 fun u => if (u < v && gEdge g u v) || (v < u && gEdge g v u) then 1 else 0

set_option maxHeartbeats 600000 in
private lemma mono10_le_of_missing_at (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (g : ℕ) (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge g i.val j.val = true)
    (v : Fin 10) (f : ℕ)
    (hdel : 2 + H0.degree v ≤ degNat g v.val) :
    mono10 H0 f + (2 - nonMonoIncNat g v.val f) ≤ monoNat g f := by
  let mMono := ∑ u : Fin 10,
    if ((u.val < v.val ∧ gEdge g u.val v.val = true ∧ ¬ H0.Adj u v) ∨
        (v.val < u.val ∧ gEdge g v.val u.val = true ∧ ¬ H0.Adj v u)) ∧
       bit10 f u.val = bit10 f v.val then (1 : ℕ) else 0
  let mDiff := ∑ u : Fin 10,
    if ((u.val < v.val ∧ gEdge g u.val v.val = true ∧ ¬ H0.Adj u v) ∨
        (v.val < u.val ∧ gEdge g v.val u.val = true ∧ ¬ H0.Adj v u)) ∧
       bit10 f u.val ≠ bit10 f v.val then (1 : ℕ) else 0
  have hdeg_eq : H0.degree v = ∑ u : Fin 10, if H0.Adj u v then (1 : ℕ) else 0 := by
    rw [← H0.card_neighborFinset_eq_degree, H0.neighborFinset_eq_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ => if_congr (H0.adj_comm v u) rfl rfl
  have hsum_del : mMono + mDiff + H0.degree v = degNat g v.val := by
    rw [hdeg_eq]
    unfold degNat
    rw [sumFin10_eq]
    simp only [mMono, mDiff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases huv : u.val < v.val
    · have hvu : ¬ v.val < u.val := by omega
      by_cases hadj : H0.Adj u v
      · have hge := hsub u v huv hadj
        simp [huv, hvu, hadj, hge]
      · by_cases hge : gEdge g u.val v.val = true
        · by_cases hf : bit10 f u.val = bit10 f v.val <;> simp [huv, hvu, hadj, hge, hf]
        · simp [huv, hvu, hadj, hge]
    · by_cases hvu : v.val < u.val
      · by_cases hadj : H0.Adj u v
        · have hge := hsub v u hvu hadj.symm
          simp [huv, hvu, hadj, hadj.symm, hge]
        · have hadj' : ¬ H0.Adj v u := fun h => hadj h.symm
          by_cases hge : gEdge g v.val u.val = true
          · by_cases hf : bit10 f u.val = bit10 f v.val <;> simp [huv, hvu, hadj, hadj', hge, hf]
          · simp [huv, hvu, hadj, hadj', hge]
      · have heq : u = v := Fin.ext (by omega)
        subst heq
        simp [H0.irrefl]
  have hdiff_le : mDiff ≤ nonMonoIncNat g v.val f := by
    unfold nonMonoIncNat
    rw [sumFin10_eq]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h : ((u.val < v.val ∧ gEdge g u.val v.val = true ∧ ¬ H0.Adj u v) ∨
        (v.val < u.val ∧ gEdge g v.val u.val = true ∧ ¬ H0.Adj v u)) ∧
        bit10 f u.val ≠ bit10 f v.val
    · rcases h with ⟨h1 | h2, hf⟩
      · have hne : (bit10 f u.val != bit10 f v.val) = true := by simp [hf]
        simp [h1.1, h1.2.1, h1.2.2, hf, hne]
      · have hne : (bit10 f v.val != bit10 f u.val) = true := by simp [Ne.symm hf]
        simp [h2.1, h2.2.1, h2.2.2, hf, hne]
    · rw [if_neg h]; exact Nat.zero_le _
  have hmono_add : mono10 H0 f + mMono ≤ monoNat g f := by
    have hsplit_mMono :
        mMono = (∑ i : Fin 10, ∑ j : Fin 10,
          if (i = v ∨ j = v) ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j ∧
             bit10 f i.val = bit10 f j.val then (1 : ℕ) else 0) := by
      have h1 :
          (∑ u : Fin 10, if u.val < v.val ∧ gEdge g u.val v.val = true ∧ ¬ H0.Adj u v ∧ bit10 f u.val = bit10 f v.val then (1 : ℕ) else 0) +
          (∑ u : Fin 10, if v.val < u.val ∧ gEdge g v.val u.val = true ∧ ¬ H0.Adj v u ∧ bit10 f v.val = bit10 f u.val then (1 : ℕ) else 0) = mMono := by
        simp only [mMono, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases huv : u.val < v.val
        · have hvu : ¬ v.val < u.val := by omega
          by_cases hg : gEdge g u.val v.val = true <;> by_cases ha : H0.Adj u v <;>
            by_cases hf : bit10 f u.val = bit10 f v.val <;> simp [huv, hvu, hg, ha, hf]
        · by_cases hvu : v.val < u.val
          · by_cases hg : gEdge g v.val u.val = true <;> by_cases ha : H0.Adj v u <;>
              by_cases hf : bit10 f u.val = bit10 f v.val
            · simp [huv, hvu, hg, ha, hf]
            · simp [huv, hvu, hg, ha, hf]
            · rw [if_neg (by tauto), zero_add, if_pos ⟨hvu, hg, ha, hf.symm⟩, if_pos ⟨Or.inr ⟨hvu, hg, ha⟩, hf⟩]
            · rw [if_neg (by tauto), zero_add, if_neg (by intro hx; exact hf hx.2.2.2.symm), if_neg (by intro hx; exact hf hx.2)]
            · simp [huv, hvu, hg, ha]
            · simp [huv, hvu, hg, ha]
            · simp [huv, hvu, hg, ha]
            · simp [huv, hvu, hg, ha]
          · have heq : u = v := Fin.ext (by omega)
            subst heq
            simp
      rw [← h1]
      have hA :
          (∑ i : Fin 10, ∑ j : Fin 10,
            if (i = v ∨ j = v) ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j ∧
               bit10 f i.val = bit10 f j.val then (1 : ℕ) else 0) =
          (∑ i : Fin 10, ∑ j : Fin 10,
            ((if j = v ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j ∧ bit10 f i.val = bit10 f j.val then (1 : ℕ) else 0) +
             (if i = v ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j ∧ bit10 f i.val = bit10 f j.val then (1 : ℕ) else 0))) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : i = v <;> by_cases hj : j = v
        · subst hi; subst hj; simp
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      rw [hA]
      simp_rw [Finset.sum_add_distrib]
      have hP1 : (∑ i : Fin 10, ∑ j : Fin 10,
          if j = v ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j ∧ bit10 f i.val = bit10 f j.val then (1 : ℕ) else 0) =
          ∑ i : Fin 10, if i.val < v.val ∧ gEdge g i.val v.val = true ∧ ¬ H0.Adj i v ∧ bit10 f i.val = bit10 f v.val then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single v (fun b _ hne => if_neg fun h => hne h.1) (fun h => absurd (mem_univ v) h)]
        exact if_congr (by simp) rfl rfl
      have hP2 : (∑ i : Fin 10, ∑ j : Fin 10,
          if i = v ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j ∧ bit10 f i.val = bit10 f j.val then (1 : ℕ) else 0) =
          ∑ j : Fin 10, if v.val < j.val ∧ gEdge g v.val j.val = true ∧ ¬ H0.Adj v j ∧ bit10 f v.val = bit10 f j.val then (1 : ℕ) else 0 := by
        rw [Finset.sum_eq_single v
          (fun b _ hne => Finset.sum_eq_zero fun j _ => if_neg fun h => hne h.1)
          (fun h => absurd (mem_univ v) h)]
        refine Finset.sum_congr rfl fun j _ => if_congr (by simp) rfl rfl
      rw [hP1, hP2]
    rw [hsplit_mMono]
    unfold mono10 monoNat
    rw [sumFin10_eq]
    simp_rw [sumFin10_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : i.val < j.val ∧ H0.Adj i j ∧ bit10 f i.val = bit10 f j.val
    · have hge := hsub i j h1.1 h1.2.1
      simp [h1.1, h1.2.1, h1.2.2, hge]
    · rw [if_neg h1, zero_add]
      by_cases h2 : (i = v ∨ j = v) ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j ∧ bit10 f i.val = bit10 f j.val
      · rw [if_pos h2, if_pos (by simp [h2.2.1, h2.2.2.1, h2.2.2.2.2])]
      · rw [if_neg h2]; exact Nat.zero_le _
  omega

/- ### Part 3: Bipartite 10-vertex theorem (B0..B7) -/

private def maskSet (S : Finset (Fin 10)) : ℕ :=
  mask10 fun i => decide (i ∈ S)

private lemma bit10_maskSet (S : Finset (Fin 10)) (i : Fin 10) :
    bit10 (maskSet S) i.val = decide (i ∈ S) :=
  bit10_mask10 (fun i => decide (i ∈ S)) i

private lemma cost10_maskSet (X S : Finset (Fin 10)) (bv : Bool) :
    cost10 (maskSet X) bv (maskSet S) =
      min ((S \ X).card + if bv then 0 else 1) ((S ∩ X).card + if bv then 1 else 0) := by
  have hct : countTrue10 (maskSet X) (maskSet S) = (S ∩ X).card := by
    rw [countTrue10_eq, ← Finset.card_filter]
    congr 1
    ext i
    simp [bit10_maskSet]
  have hcf : countFalse10 (maskSet X) (maskSet S) = (S \ X).card := by
    rw [countFalse10_eq, ← Finset.card_filter]
    congr 1
    ext i
    simp [bit10_maskSet]
  simp only [cost10, hct, hcf]

private lemma mono10_bip_eq (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (A : Finset (Fin 10)) (hbip : ∀ i j : Fin 10, H0.Adj i j → (i ∈ A ↔ j ∉ A))
    (X : Finset (Fin 10)) :
    mono10 H0 (maskSet X) =
      ((A ×ˢ Aᶜ).filter fun p => H0.Adj p.1 p.2 ∧ (p.1 ∈ X ↔ p.2 ∈ X)).card := by
  have h2 : 2 * mono10 H0 (maskSet X) =
      2 * ((A ×ˢ Aᶜ).filter fun p => H0.Adj p.1 p.2 ∧ (p.1 ∈ X ↔ p.2 ∈ X)).card := by
    rw [two_mul_mono10]
    let Q (i j : Fin 10) : Prop := H0.Adj i j ∧ (i ∈ X ↔ j ∈ X)
    have hq_iff (i j : Fin 10) :
        (H0.Adj i j ∧ bit10 (maskSet X) i.val = bit10 (maskSet X) j.val) ↔ Q i j := by
      simp [Q, bit10_maskSet]
    have hsum_q :
        (∑ i : Fin 10, ∑ j : Fin 10, if H0.Adj i j ∧ bit10 (maskSet X) i.val = bit10 (maskSet X) j.val then (1 : ℕ) else 0) =
        (∑ i : Fin 10, ∑ j : Fin 10, if Q i j then (1 : ℕ) else 0) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => if_congr (hq_iff i j) rfl rfl
    rw [hsum_q]
    have hsplit (i : Fin 10) :
        (∑ j : Fin 10, if Q i j then (1 : ℕ) else 0) =
          (∑ j ∈ A, if Q i j then (1 : ℕ) else 0) + (∑ j ∈ Aᶜ, if Q i j then (1 : ℕ) else 0) :=
      (sum_add_sum_compl A _).symm
    rw [← sum_add_sum_compl A]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hAA : (∑ i ∈ A, ∑ j ∈ A, if Q i j then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
        if_neg fun h => ((hbip i j h.1).mp hi) hj
    have hBB : (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, if Q i j then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
        if_neg fun h => (mem_compl.mp hi) ((hbip i j h.1).mpr (mem_compl.mp hj))
    have hBA : (∑ i ∈ Aᶜ, ∑ j ∈ A, if Q i j then (1 : ℕ) else 0) =
        (∑ i ∈ A, ∑ j ∈ Aᶜ, if Q i j then (1 : ℕ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl
    rw [hAA, hBB, hBA, zero_add, add_zero]
    have hcard :
        ((A ×ˢ Aᶜ).filter fun p => Q p.1 p.2).card =
          ∑ i ∈ A, ∑ j ∈ Aᶜ, if Q i j then (1 : ℕ) else 0 := by
      rw [Finset.card_filter, Finset.sum_product]
    rw [hcard]
    omega
  omega

private lemma bip_card_edges (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (A : Finset (Fin 10)) (hbip : ∀ i j : Fin 10, H0.Adj i j → (i ∈ A ↔ j ∉ A)) :
    H0.edgeFinset.card = ((A ×ˢ Aᶜ).filter fun p => H0.Adj p.1 p.2).card := by
  have h1 := mono10_bip_eq H0 A hbip univ
  have h2 : mono10 H0 (maskSet univ) = H0.edgeFinset.card := by
    rw [edgeFinset_card_eq_lt_sum]
    unfold mono10
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [bit10_maskSet]
  rw [h2] at h1
  simpa using h1

private lemma bip_B1_arith_bool :
    ∀ a b a0 b0 : Fin 7,
      (decide (a.val ≤ 4) && decide (b.val ≤ 6) && decide (a0.val ≤ 2) && decide (b0.val ≤ 2) &&
       decide (a0.val ≤ a.val) && decide (b0.val ≤ b.val) &&
       decide (a.val * b.val ≤ a0.val * b0.val + 2) &&
       (!decide (a0.val = 2) || decide (b.val = b0.val)) &&
       (!decide (b0.val = 2) || decide (a.val = a0.val))) = true →
      4 + 11 * (2 * min (b.val + 1) a.val + min b.val (a.val + 1) + min (b.val - b0.val) (a.val + b0.val + 1)) < 72 := by
  decide +kernel

private lemma bip_B1_arith (a b a0 b0 : Fin 7)
    (h1 : a.val ≤ 4) (h2 : b.val ≤ 6) (h3 : a0.val ≤ 2) (h4 : b0.val ≤ 2)
    (h5 : a0.val ≤ a.val) (h6 : b0.val ≤ b.val)
    (h7 : a.val * b.val ≤ a0.val * b0.val + 2)
    (h8 : a0.val = 2 → b.val = b0.val) (h9 : b0.val = 2 → a.val = a0.val) :
    4 + 11 * (2 * min (b.val + 1) a.val + min b.val (a.val + 1) + min (b.val - b0.val) (a.val + b0.val + 1)) < 72 := by
  refine bip_B1_arith_bool a b a0 b0 ?_
  have hb8 : (!decide (a0.val = 2) || decide (b.val = b0.val)) = true := by
    by_cases h : a0.val = 2 <;> simp [h, h8]
  have hb9 : (!decide (b0.val = 2) || decide (a.val = a0.val)) = true := by
    by_cases h : b0.val = 2 <;> simp [h, h9]
  simp [h1, h2, h3, h4, h5, h6, h7, hb8, hb9]

private lemma bip_B2_arith :
    ∀ a b a0 b0 : Fin 7,
      a.val ≤ 4 → b.val ≤ 6 → a0.val ≤ 2 → b0.val ≤ 3 →
      a0.val ≤ a.val → b0.val ≤ b.val →
      a.val * b.val ≤ a0.val * b0.val →
      12 + 11 * (min (b.val + 1) a.val + min (b.val - b0.val) (a.val + b0.val + 1) + min (a.val - a0.val) (b.val + a0.val + 1)) < 54 := by
  decide +kernel

private lemma bip_B3_arith :
    ∀ a b a0 b0 : Fin 7,
      a.val ≤ 4 → b.val ≤ 6 → a0.val ≤ 3 → b0.val ≤ 2 →
      a0.val ≤ a.val → b0.val ≤ b.val →
      a.val * b.val ≤ a0.val * b0.val →
      12 + 11 * (min b.val (a.val + 1) + min (a.val - a0.val) (b.val + a0.val + 1)) < 36 := by
  decide +kernel

private lemma bip_B4_arith :
    ∀ a b a0 b0 : Fin 6,
      a0.val ≤ 2 → b0.val ≤ 3 →
      a0.val ≤ a.val → b0.val ≤ b.val →
      b.val - b0.val ≤ 2 →
      a.val * b.val ≤ 7 →
      a.val * b.val ≤ a0.val * b0.val + 1 →
      9 + 11 * (min (b.val + 1) a.val + min (b.val - b0.val) (a.val + b0.val + 1)) < 36 := by
  decide +kernel

private lemma bip_B5_arith :
    ∀ a b a0 b0 : Fin 6,
      a0.val ≤ 2 → b0.val ≤ 2 →
      a0.val ≤ a.val → b0.val ≤ b.val →
      a.val - a0.val ≤ 3 → b.val - b0.val ≤ 3 →
      a.val * b.val ≤ a0.val * b0.val + 3 →
      (2 ≤ a.val → 2 ≤ b.val → a.val = 2 ∧ b.val = 2 ∧ a0.val = 2 ∧ b0.val = 2) →
      11 + 11 * (3 * min (b.val + 1) a.val + 3 * min b.val (a.val + 1) +
        min (b.val - b0.val) (a.val + b0.val + 1) + min (a.val - a0.val) (b.val + a0.val + 1)) < 144 := by
  decide +kernel

private lemma bip_B6_arith :
    ∀ a b a0 b0 : Fin 6,
      a0.val ≤ 2 → b0.val ≤ 2 →
      a0.val ≤ a.val → b0.val ≤ b.val →
      (0 < a0.val → b.val = b0.val) →
      (0 < b0.val → a.val = a0.val) →
      (2 ≤ a.val → 2 ≤ b.val → a.val = 2 ∧ b.val = 2 ∧ a0.val = 2 ∧ b0.val = 2) →
      15 + 11 * (2 * min b.val (a.val + 1) + min (a.val - a0.val) (b.val + a0.val + 1) +
        min (a.val - a0.val + (b.val - b0.val) + 1) (a0.val + b0.val)) < 72 := by
  decide +kernel

private lemma bip_B7_arith :
    ∀ a b a0 b0 : Fin 6,
      a0.val ≤ 3 → b0.val ≤ 3 →
      a0.val ≤ a.val → b0.val ≤ b.val →
      a.val * b.val ≤ 7 →
      a.val * b.val ≤ a0.val * b0.val →
      16 + 11 * (min (b.val + 1) a.val + min b.val (a.val + 1) +
        min (b.val - b0.val) (a.val + b0.val + 1) + min (a.val - a0.val) (b.val + a0.val + 1)) < 72 := by
  decide +kernel

private lemma maskSet_of_fin1024 (s : Fin 1024) :
    s.val = maskSet (univ.filter fun i : Fin 10 => bit10 s.val i.val = true) := by
  have hbit (i : Fin 10) :
      bit10 (maskSet (univ.filter fun j : Fin 10 => bit10 s.val j.val = true)) i.val = bit10 s.val i.val := by
    rw [bit10_maskSet]
    cases hb : bit10 s.val i.val <;> simp [hb]
  have hsum : ∀ n : ℕ, n < 1024 →
      n = bval (bit10 n 0) + 2 * bval (bit10 n 1) + 4 * bval (bit10 n 2) +
          8 * bval (bit10 n 3) + 16 * bval (bit10 n 4) + 32 * bval (bit10 n 5) +
          64 * bval (bit10 n 6) + 128 * bval (bit10 n 7) + 256 * bval (bit10 n 8) +
          512 * bval (bit10 n 9) := by
    intro n hn
    have hb (k : ℕ) : bval (bit10 n k) = (n / 2 ^ k) % 2 := by
      unfold bval bit10
      have : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [hb]
    omega
  conv_lhs => rw [hsum s.val s.isLt]
  unfold maskSet mask10
  have hEq (i : Fin 10) :
      bval (decide (i ∈ univ.filter fun j : Fin 10 => bit10 s.val j.val = true)) = bval (bit10 s.val i.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases bit10 s.val i.val <;> rfl
  rw [hEq 0, hEq 1, hEq 2, hEq 3, hEq 4, hEq 5, hEq 6, hEq 7, hEq 8, hEq 9]
  rfl

private lemma sdiff_card_le_sub (X Y A : Finset (Fin 10)) (hXA : X ⊆ A) (hYA : Y ⊆ A) :
    (X \ Y).card ≤ A.card - Y.card := by
  have h1 : X \ Y ⊆ A \ Y := sdiff_subset_sdiff hXA Subset.rfl
  calc (X \ Y).card ≤ (A \ Y).card := card_le_card h1
    _ = A.card - Y.card := card_sdiff_of_subset hYA

private lemma card_sdiff_inter (S X : Finset (Fin 10)) :
    (S \ X).card = S.card - (S ∩ X).card := by
  have := card_sdiff_add_card_inter S X
  omega

private lemma prod_sdiff_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (SA A0 : Finset α) (SB B0 : Finset β) (M : Finset (α × β))
    (hsub : SA ×ˢ SB ⊆ M) (h0 : A0 ×ˢ B0 ⊆ M) :
    SA.card * SB.card ≤ (SA ∩ A0).card * (SB ∩ B0).card + (M.card - A0.card * B0.card) := by
  have hint : (SA ×ˢ SB) ∩ (A0 ×ˢ B0) = (SA ∩ A0) ×ˢ (SB ∩ B0) := by
    ext ⟨x, y⟩; simp [and_left_comm, and_assoc]
  have hsdiff_sub : (SA ×ˢ SB) \ (A0 ×ˢ B0) ⊆ M \ (A0 ×ˢ B0) :=
    sdiff_subset_sdiff hsub Subset.rfl
  have h1 : ((SA ×ˢ SB) \ (A0 ×ˢ B0)).card + ((SA ×ˢ SB) ∩ (A0 ×ˢ B0)).card = (SA ×ˢ SB).card :=
    card_sdiff_add_card_inter _ _
  have h2 : ((SA ×ˢ SB) \ (A0 ×ˢ B0)).card ≤ (M \ (A0 ×ˢ B0)).card := card_le_card hsdiff_sub
  have h3 : (M \ (A0 ×ˢ B0)).card = M.card - (A0 ×ˢ B0).card := card_sdiff_of_subset h0
  rw [hint, card_product, card_product] at h1
  rw [card_product] at h3
  omega

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  calc (∑ x ∈ s, ((if p x then (1 : ℕ) else 0) + if ¬ p x then 1 else 0))
      = ∑ _x ∈ s, (1 : ℕ) := Finset.sum_congr rfl fun x _ => by by_cases h : p x <;> simp [h]
    _ = s.card := by simp

set_option maxHeartbeats 1200000 in
private lemma bipartite_ten_cut_ordered (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (A : Finset (Fin 10)) (hbip : ∀ i j : Fin 10, H0.Adj i j → (i ∈ A ↔ j ∉ A))
    (hAB : A.card ≤ Aᶜ.card) : Good10 H0 := by
  classical
  let B := Aᶜ
  change A.card ≤ B.card at hAB
  have hAcardB : A.card + B.card = 10 := by
    have := card_add_card_compl A
    simpa [B] using this
  let M := (A ×ˢ B).filter fun p => ¬ H0.Adj p.1 p.2
  have hEdgeM : H0.edgeFinset.card + M.card = A.card * B.card := by
    rw [bip_card_edges H0 A hbip]
    have hsum := card_filter_add_not (s := A ×ˢ B) (p := fun p => H0.Adj p.1 p.2)
    simpa [M, B, card_product] using hsum
  have hMle : 18 + M.card ≤ A.card * B.card := by omega
  -- Helper: given s : Fin 1024 independent in H0, unpack S, SA, SB
  have hunpack : ∀ (s : Fin 1024),
      (∀ i j : Fin 10, bit10 s.val i.val = true → bit10 s.val j.val = true → ¬ H0.Adj i j) →
      let S := univ.filter fun i : Fin 10 => bit10 s.val i.val = true
      s.val = maskSet S ∧ (S ∩ A) ×ˢ (S ∩ B) ⊆ M ∧
      (S \ A) = S ∩ B ∧ (S \ B) = S ∩ A ∧
      ∀ (X : Finset (Fin 10)), X ⊆ B → (S ∩ (A ∪ X)).card = (S ∩ A).card + (S ∩ B ∩ X).card ∧
        (S \ (A ∪ X)).card = (S ∩ B).card - (S ∩ B ∩ X).card := by
    intro s hs S
    have hms := maskSet_of_fin1024 s
    have hprod : (S ∩ A) ×ˢ (S ∩ B) ⊆ M := by
      intro ⟨x, y⟩ hxy
      simp only [mem_product, mem_inter, mem_filter, mem_univ, true_and, S, M] at hxy ⊢
      exact ⟨⟨hxy.1.2, hxy.2.2⟩, hs x y hxy.1.1 hxy.2.1⟩
    have hsA : S \ A = S ∩ B := by ext x; simp [B]
    have hsB : S \ B = S ∩ A := by ext x; simp [B]
    refine ⟨hms, hprod, hsA, hsB, fun X hXB => ?_⟩
    have hdisj : Disjoint (S ∩ A) (S ∩ B ∩ X) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : x ∈ A := (mem_inter.mp hx1).2
      have h2 : x ∈ B := (mem_inter.mp (mem_inter.mp hx2).1).2
      exact (mem_compl.mp h2) h1
    have hinter : S ∩ (A ∪ X) = (S ∩ A) ∪ (S ∩ B ∩ X) := by
      ext x
      simp only [mem_inter, mem_union, B, mem_compl]
      constructor
      · rintro ⟨hxS, hxA | hxX⟩
        · exact Or.inl ⟨hxS, hxA⟩
        · exact Or.inr ⟨⟨hxS, mem_compl.mp (hXB hxX)⟩, hxX⟩
      · rintro (⟨hxS, hxA⟩ | ⟨⟨hxS, _⟩, hxX⟩)
        · exact ⟨hxS, Or.inl hxA⟩
        · exact ⟨hxS, Or.inr hxX⟩
    have hsdiff : S \ (A ∪ X) = (S ∩ B) \ X := by
      ext x
      simp only [mem_sdiff, mem_union, mem_inter, B, mem_compl]
      tauto
    refine ⟨by rw [hinter, card_union_of_disjoint hdisj], ?_⟩
    rw [hsdiff, card_sdiff_inter]
  have hBA_set (S : Finset (Fin 10)) (X : Finset (Fin 10)) (hXA : X ⊆ A) :
      (S ∩ (B ∪ X)).card = (S ∩ B).card + (S ∩ A ∩ X).card ∧
      (S \ (B ∪ X)).card = (S ∩ A).card - (S ∩ A ∩ X).card := by
    have hdisj : Disjoint (S ∩ B) (S ∩ A ∩ X) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : x ∈ B := (mem_inter.mp hx1).2
      have h2 : x ∈ A := (mem_inter.mp (mem_inter.mp hx2).1).2
      exact (mem_compl.mp h1) h2
    have hinter : S ∩ (B ∪ X) = (S ∩ B) ∪ (S ∩ A ∩ X) := by
      ext x
      simp only [mem_inter, mem_union, B, mem_compl]
      constructor
      · rintro ⟨hxS, hxB | hxX⟩
        · exact Or.inl ⟨hxS, hxB⟩
        · exact Or.inr ⟨⟨hxS, hXA hxX⟩, hxX⟩
      · rintro (⟨hxS, hxB⟩ | ⟨⟨hxS, _⟩, hxX⟩)
        · exact ⟨hxS, Or.inl hxB⟩
        · exact ⟨hxS, Or.inr hxX⟩
    have hsdiff : S \ (B ∪ X) = (S ∩ A) \ X := by
      ext x
      simp only [mem_sdiff, mem_union, mem_inter, B, mem_compl]
      tauto
    refine ⟨by rw [hinter, card_union_of_disjoint hdisj], ?_⟩
    rw [hsdiff, card_sdiff_inter]
  have hmonoA : mono10 H0 (maskSet A) = 0 := by
    rw [mono10_bip_eq H0 A hbip A]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p hp => ?_)
    have h1 := (mem_product.mp hp).1
    have h2 := mem_compl.mp (mem_product.mp hp).2
    intro h
    exact h2 (h.2.mp h1)
  have hmonoAu (Y : Finset (Fin 10)) (hYB : Y ⊆ B) :
      mono10 H0 (maskSet (A ∪ Y)) = ((A ×ˢ Y).filter fun p => H0.Adj p.1 p.2).card := by
    rw [mono10_bip_eq H0 A hbip (A ∪ Y)]
    refine congrArg Finset.card ?_
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_union, B, mem_compl]
    constructor
    · rintro ⟨⟨hxA, hyB⟩, hadj, hiff⟩
      have hyY : y ∈ Y := by
        have := hiff.mp (Or.inl hxA)
        rcases this with hyA | hyY
        · exact absurd hyA hyB
        · exact hyY
      exact ⟨⟨hxA, hyY⟩, hadj⟩
    · rintro ⟨⟨hxA, hyY⟩, hadj⟩
      exact ⟨⟨hxA, mem_compl.mp (hYB hyY)⟩, hadj, by simp [hxA, hyY]⟩
  have hmonoBu (X : Finset (Fin 10)) (hXA : X ⊆ A) :
      mono10 H0 (maskSet (B ∪ X)) = ((X ×ˢ B).filter fun p => H0.Adj p.1 p.2).card := by
    rw [mono10_bip_eq H0 A hbip (B ∪ X)]
    refine congrArg Finset.card ?_
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_union, B, mem_compl]
    constructor
    · rintro ⟨⟨hxA, hyB⟩, hadj, hiff⟩
      have hxX : x ∈ X := by
        have := hiff.mpr (Or.inl hyB)
        rcases this with hxB | hxX
        · exact absurd hxA hxB
        · exact hxX
      exact ⟨⟨hxX, hyB⟩, hadj⟩
    · rintro ⟨⟨hxX, hyB⟩, hadj⟩
      exact ⟨⟨hXA hxX, hyB⟩, hadj, by simp [hxX, hyB]⟩
  -- Case B0: no K_{2,2} in M
  by_cases hK22 : ∃ A0 ⊆ A, ∃ B0 ⊆ B, A0.card = 2 ∧ B0.card = 2 ∧ A0 ×ˢ B0 ⊆ M
  swap
  · refine ⟨[(1, maskSet A, false), (1, maskSet A, true)], fun s hs => ?_⟩
    obtain ⟨hms, hprod, hsA, hsB, _⟩ := hunpack s hs
    set S := univ.filter fun i : Fin 10 => bit10 s.val i.val = true
    have hnot22 : (S ∩ A).card ≤ 1 ∨ (S ∩ B).card ≤ 1 := by
      by_contra h
      push Not at h
      obtain ⟨A0, hA0sub, hA0card⟩ := exists_subset_card_eq h.1
      obtain ⟨B0, hB0sub, hB0card⟩ := exists_subset_card_eq h.2
      exact hK22 ⟨A0, hA0sub.trans inter_subset_right, B0, hB0sub.trans inter_subset_right,
        hA0card, hB0card, (product_subset_product hA0sub hB0sub).trans hprod⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, hmonoA,
      add_zero]
    rw [hms]
    simp only [cost10_maskSet, ↓reduceIte, Bool.false_eq_true, hsA]
    rcases hnot22 with ha | hb <;> omega
  -- Now M has a K_{2,2}, so M.card >= 4 -> (4,6) or (5,5)
  obtain ⟨A0, hA0A, B0, hB0B, hA0c, hB0c, hA0B0M⟩ := hK22
  have hMge4 : 4 ≤ M.card := by
    have := card_le_card hA0B0M
    rw [card_product, hA0c, hB0c] at this
    exact this
  have hsizes : (A.card = 4 ∧ B.card = 6) ∨ (A.card = 5 ∧ B.card = 5) := by
    have h1 : A.card ≤ 5 := by omega
    have h2 : A.card ≥ 4 := by
      by_contra hlt
      have : A.card ≤ 3 := by omega
      have : A.card * B.card ≤ 3 * 7 := by nlinarith
      omega
    omega
  rcases hsizes with ⟨hA4, hB6⟩ | ⟨hA5, hB5⟩
  · -- Case (4, 6): M.card <= 6
    have hMle6 : M.card ≤ 6 := by rw [hA4, hB6] at hMle; omega
    by_cases hB2 : ∃ y ∈ B \ B0, ∀ x ∈ A0, (x, y) ∈ M
    · -- B2: K_{2,3} = A0 x B0p, M = A0 x B0p
      obtain ⟨y, hy, hyM⟩ := hB2
      let B0p := insert y B0
      have hyB : y ∈ B := (mem_sdiff.mp hy).1
      have hynotB0 : y ∉ B0 := (mem_sdiff.mp hy).2
      have hB0pB : B0p ⊆ B := insert_subset hyB hB0B
      have hB0pc : B0p.card = 3 := by rw [card_insert_of_notMem hynotB0, hB0c]
      have hK23 : A0 ×ˢ B0p ⊆ M := by
        intro ⟨u, v⟩ huv
        rcases mem_insert.mp (mem_product.mp huv).2 with rfl | hvB0
        · exact hyM u (mem_product.mp huv).1
        · exact hA0B0M (mem_product.mpr ⟨(mem_product.mp huv).1, hvB0⟩)
      have hM6 : M.card = 6 := by
        have := card_le_card hK23
        rw [card_product, hA0c, hB0pc] at this
        omega
      have hmono1 : mono10 H0 (maskSet (A ∪ B0p)) ≤ 6 := by
        rw [hmonoAu B0p hB0pB]
        have hdisj := card_filter_add_not (s := A ×ˢ B0p) (p := fun p => H0.Adj p.1 p.2)
        have hmiss : A0 ×ˢ B0p ⊆ (A ×ˢ B0p).filter fun p => ¬ H0.Adj p.1 p.2 := by
          intro p hp
          exact mem_filter.mpr ⟨product_subset_product hA0A Subset.rfl hp, (mem_filter.mp (hK23 hp)).2⟩
        have hc := card_le_card hmiss
        rw [card_product, hA0c, hB0pc] at hc
        rw [card_product, hA4, hB0pc] at hdisj
        omega
      have hmono2 : mono10 H0 (maskSet (B ∪ A0)) ≤ 6 := by
        rw [hmonoBu A0 hA0A]
        have hdisj := card_filter_add_not (s := A0 ×ˢ B) (p := fun p => H0.Adj p.1 p.2)
        have hmiss : A0 ×ˢ B0p ⊆ (A0 ×ˢ B).filter fun p => ¬ H0.Adj p.1 p.2 := by
          intro p hp
          exact mem_filter.mpr ⟨product_subset_product Subset.rfl hB0pB hp, (mem_filter.mp (hK23 hp)).2⟩
        have hc := card_le_card hmiss
        rw [card_product, hA0c, hB0pc] at hc
        rw [card_product, hA0c, hB6] at hdisj
        omega
      refine ⟨[(1, maskSet A, false), (1, maskSet (A ∪ B0p), true), (1, maskSet (B ∪ A0), true)], fun s hs => ?_⟩
      obtain ⟨hms, hprod, hsA, hsB, hAu⟩ := hunpack s hs
      set S := univ.filter fun i : Fin 10 => bit10 s.val i.val = true
      have hAu' := hAu B0p hB0pB
      have hBu' := hBA_set S A0 hA0A
      have hps := prod_sdiff_card (S ∩ A) A0 (S ∩ B) B0p M hprod hK23
      rw [hA0c, hB0pc, hM6] at hps
      have ha4 : (S ∩ A).card ≤ 4 := (card_le_card inter_subset_right).trans hA4.le
      have hb6 : (S ∩ B).card ≤ 6 := (card_le_card inter_subset_right).trans hB6.le
      have ha0_2 : (S ∩ A ∩ A0).card ≤ 2 := (card_le_card inter_subset_right).trans hA0c.le
      have hb0_3 : (S ∩ B ∩ B0p).card ≤ 3 := (card_le_card inter_subset_right).trans hB0pc.le
      have ha0_a : (S ∩ A ∩ A0).card ≤ (S ∩ A).card := card_le_card inter_subset_left
      have hb0_b : (S ∩ B ∩ B0p).card ≤ (S ∩ B).card := card_le_card inter_subset_left
      have har := bip_B2_arith ⟨(S ∩ A).card, by omega⟩ ⟨(S ∩ B).card, by omega⟩ ⟨(S ∩ A ∩ A0).card, by omega⟩ ⟨(S ∩ B ∩ B0p).card, by omega⟩
        ha4 hb6 ha0_2 hb0_3 ha0_a hb0_b (by omega)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, hmonoA,
        add_zero, zero_add]
      rw [hms]
      simp only [cost10_maskSet, ↓reduceIte, Bool.false_eq_true, hsA, hAu'.1, hAu'.2, hBu'.1, hBu'.2]
      dsimp only at har
      omega
    · by_cases hB3 : ∃ x ∈ A \ A0, ∀ y ∈ B0, (x, y) ∈ M
      · -- B3: K_{3,2} = A0p x B0, M = A0p x B0
        obtain ⟨x, hx, hxM⟩ := hB3
        let A0p := insert x A0
        have hxA : x ∈ A := (mem_sdiff.mp hx).1
        have hxnotA0 : x ∉ A0 := (mem_sdiff.mp hx).2
        have hA0pA : A0p ⊆ A := insert_subset hxA hA0A
        have hA0pc : A0p.card = 3 := by rw [card_insert_of_notMem hxnotA0, hA0c]
        have hK32 : A0p ×ˢ B0 ⊆ M := by
          intro ⟨u, v⟩ huv
          rcases mem_insert.mp (mem_product.mp huv).1 with rfl | huA0
          · exact hxM v (mem_product.mp huv).2
          · exact hA0B0M (mem_product.mpr ⟨huA0, (mem_product.mp huv).2⟩)
        have hM6 : M.card = 6 := by
          have := card_le_card hK32
          rw [card_product, hA0pc, hB0c] at this
          omega
        have hmono2 : mono10 H0 (maskSet (B ∪ A0p)) ≤ 12 := by
          rw [hmonoBu A0p hA0pA]
          have hdisj := card_filter_add_not (s := A0p ×ˢ B) (p := fun p => H0.Adj p.1 p.2)
          have hmiss : A0p ×ˢ B0 ⊆ (A0p ×ˢ B).filter fun p => ¬ H0.Adj p.1 p.2 := by
            intro p hp
            exact mem_filter.mpr ⟨product_subset_product Subset.rfl hB0B hp, (mem_filter.mp (hK32 hp)).2⟩
          have hc := card_le_card hmiss
          rw [card_product, hA0pc, hB0c] at hc
          rw [card_product, hA0pc, hB6] at hdisj
          omega
        refine ⟨[(1, maskSet A, true), (1, maskSet (B ∪ A0p), true)], fun s hs => ?_⟩
        obtain ⟨hms, hprod, hsA, hsB, _⟩ := hunpack s hs
        set S := univ.filter fun i : Fin 10 => bit10 s.val i.val = true
        have hBu' := hBA_set S A0p hA0pA
        have hps := prod_sdiff_card (S ∩ A) A0p (S ∩ B) B0 M hprod hK32
        rw [hA0pc, hB0c, hM6] at hps
        have ha4 : (S ∩ A).card ≤ 4 := (card_le_card inter_subset_right).trans hA4.le
        have hb6 : (S ∩ B).card ≤ 6 := (card_le_card inter_subset_right).trans hB6.le
        have ha0_3 : (S ∩ A ∩ A0p).card ≤ 3 := (card_le_card inter_subset_right).trans hA0pc.le
        have hb0_2 : (S ∩ B ∩ B0).card ≤ 2 := (card_le_card inter_subset_right).trans hB0c.le
        have ha0_a : (S ∩ A ∩ A0p).card ≤ (S ∩ A).card := card_le_card inter_subset_left
        have hb0_b : (S ∩ B ∩ B0).card ≤ (S ∩ B).card := card_le_card inter_subset_left
        have har := bip_B3_arith ⟨(S ∩ A).card, by omega⟩ ⟨(S ∩ B).card, by omega⟩ ⟨(S ∩ A ∩ A0p).card, by omega⟩ ⟨(S ∩ B ∩ B0).card, by omega⟩
          ha4 hb6 ha0_3 hb0_2 ha0_a hb0_b (by omega)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, hmonoA,
          add_zero, zero_add]
        rw [hms]
        simp only [cost10_maskSet, ↓reduceIte, Bool.false_eq_true, hsA, hBu'.1, hBu'.2]
        dsimp only at har
        omega
      · -- B1: no K_{2,3} or K_{3,2} extending A0 x B0
        have hmono1 : mono10 H0 (maskSet (A ∪ B0)) ≤ 4 := by
          rw [hmonoAu B0 hB0B]
          have hdisj := card_filter_add_not (s := A ×ˢ B0) (p := fun p => H0.Adj p.1 p.2)
          have hmiss : A0 ×ˢ B0 ⊆ (A ×ˢ B0).filter fun p => ¬ H0.Adj p.1 p.2 := by
            intro p hp
            exact mem_filter.mpr ⟨product_subset_product hA0A Subset.rfl hp, (mem_filter.mp (hA0B0M hp)).2⟩
          have hc := card_le_card hmiss
          rw [card_product, hA0c, hB0c] at hc
          rw [card_product, hA4, hB0c] at hdisj
          omega
        refine ⟨[(2, maskSet A, false), (1, maskSet A, true), (1, maskSet (A ∪ B0), true)], fun s hs => ?_⟩
        obtain ⟨hms, hprod, hsA, hsB, hAu⟩ := hunpack s hs
        set S := univ.filter fun i : Fin 10 => bit10 s.val i.val = true
        have hAu' := hAu B0 hB0B
        have hps := prod_sdiff_card (S ∩ A) A0 (S ∩ B) B0 M hprod hA0B0M
        rw [hA0c, hB0c] at hps
        have ha4 : (S ∩ A).card ≤ 4 := (card_le_card inter_subset_right).trans hA4.le
        have hb6 : (S ∩ B).card ≤ 6 := (card_le_card inter_subset_right).trans hB6.le
        have ha0_2 : (S ∩ A ∩ A0).card ≤ 2 := (card_le_card inter_subset_right).trans hA0c.le
        have hb0_2 : (S ∩ B ∩ B0).card ≤ 2 := (card_le_card inter_subset_right).trans hB0c.le
        have ha0_a : (S ∩ A ∩ A0).card ≤ (S ∩ A).card := card_le_card inter_subset_left
        have hb0_b : (S ∩ B ∩ B0).card ≤ (S ∩ B).card := card_le_card inter_subset_left
        have hno_bext : (S ∩ A ∩ A0).card = 2 → (S ∩ B).card = (S ∩ B ∩ B0).card := by
          intro heq2
          have hA0sub : A0 ⊆ S ∩ A := by
            have := eq_of_subset_of_card_le inter_subset_right (by omega : A0.card ≤ (S ∩ A ∩ A0).card)
            rw [← this]; exact inter_subset_left
          by_contra hne
          have hne_sdiff : ((S ∩ B) \ B0).Nonempty := by
            rw [← card_pos, card_sdiff_inter]; omega
          obtain ⟨y, hy⟩ := hne_sdiff
          have hyB : y ∈ B \ B0 := mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hy).1).2, (mem_sdiff.mp hy).2⟩
          exact hB2 ⟨y, hyB, fun x hx => hprod (mem_product.mpr ⟨hA0sub hx, (mem_sdiff.mp hy).1⟩)⟩
        have hno_aext : (S ∩ B ∩ B0).card = 2 → (S ∩ A).card = (S ∩ A ∩ A0).card := by
          intro heq2
          have hB0sub : B0 ⊆ S ∩ B := by
            have := eq_of_subset_of_card_le inter_subset_right (by omega : B0.card ≤ (S ∩ B ∩ B0).card)
            rw [← this]; exact inter_subset_left
          by_contra hne
          have hne_sdiff : ((S ∩ A) \ A0).Nonempty := by
            rw [← card_pos, card_sdiff_inter]; omega
          obtain ⟨x, hx⟩ := hne_sdiff
          have hxA : x ∈ A \ A0 := mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, (mem_sdiff.mp hx).2⟩
          exact hB3 ⟨x, hxA, fun y hy => hprod (mem_product.mpr ⟨(mem_sdiff.mp hx).1, hB0sub hy⟩)⟩
        have har := bip_B1_arith ⟨(S ∩ A).card, by omega⟩ ⟨(S ∩ B).card, by omega⟩ ⟨(S ∩ A ∩ A0).card, by omega⟩ ⟨(S ∩ B ∩ B0).card, by omega⟩
          ha4 hb6 ha0_2 hb0_2 ha0_a hb0_b (by dsimp only; omega) hno_bext hno_aext
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, hmonoA,
          mul_zero, add_zero, zero_add]
        rw [hms]
        simp only [cost10_maskSet, ↓reduceIte, Bool.false_eq_true, hsA, hAu'.1, hAu'.2]
        dsimp only at har
        omega
  · -- Case (5, 5): M.card <= 7
    have hMle7 : M.card ≤ 7 := by rw [hA5, hB5] at hMle; omega
    by_cases hK23 : ∃ X ⊆ A, ∃ Y ⊆ B, X.card = 2 ∧ Y.card = 3 ∧ X ×ˢ Y ⊆ M
    · -- B4 (side B): K_{2,3} = X x Y
      obtain ⟨X, hXA, Y, hYB, hXc, hYc, hXYM⟩ := hK23
      have hmono1 : mono10 H0 (maskSet (A ∪ Y)) ≤ 9 := by
        rw [hmonoAu Y hYB]
        have hdisj := card_filter_add_not (s := A ×ˢ Y) (p := fun p => H0.Adj p.1 p.2)
        have hmiss : X ×ˢ Y ⊆ (A ×ˢ Y).filter fun p => ¬ H0.Adj p.1 p.2 := by
          intro p hp
          exact mem_filter.mpr ⟨product_subset_product hXA Subset.rfl hp, (mem_filter.mp (hXYM hp)).2⟩
        have hc := card_le_card hmiss
        rw [card_product, hXc, hYc] at hc
        rw [card_product, hA5, hYc] at hdisj
        omega
      refine ⟨[(1, maskSet A, false), (1, maskSet (A ∪ Y), true)], fun s hs => ?_⟩
      obtain ⟨hms, hprod, hsA, hsB, hAu⟩ := hunpack s hs
      set S := univ.filter fun i : Fin 10 => bit10 s.val i.val = true
      have hAu' := hAu Y hYB
      have hps := prod_sdiff_card (S ∩ A) X (S ∩ B) Y M hprod hXYM
      rw [hXc, hYc] at hps
      have hab7 : (S ∩ A).card * (S ∩ B).card ≤ 7 := by
        have := card_le_card hprod
        rw [card_product] at this
        omega
      have ha5 : (S ∩ A).card ≤ 5 := (card_le_card inter_subset_right).trans hA5.le
      have hb5 : (S ∩ B).card ≤ 5 := (card_le_card inter_subset_right).trans hB5.le
      have ha0_2 : (S ∩ A ∩ X).card ≤ 2 := (card_le_card inter_subset_right).trans hXc.le
      have hb0_3 : (S ∩ B ∩ Y).card ≤ 3 := (card_le_card inter_subset_right).trans hYc.le
      have ha0_a : (S ∩ A ∩ X).card ≤ (S ∩ A).card := card_le_card inter_subset_left
      have hb0_b : (S ∩ B ∩ Y).card ≤ (S ∩ B).card := card_le_card inter_subset_left
      have hdiff2 : (S ∩ B).card - (S ∩ B ∩ Y).card ≤ 2 := by
        rw [← card_sdiff_inter]
        have := sdiff_card_le_sub (S ∩ B) Y B inter_subset_right hYB
        rw [hB5, hYc] at this; omega
      have har := bip_B4_arith ⟨(S ∩ A).card, by omega⟩ ⟨(S ∩ B).card, by omega⟩ ⟨(S ∩ A ∩ X).card, by omega⟩ ⟨(S ∩ B ∩ Y).card, by omega⟩
        ha0_2 hb0_3 ha0_a hb0_b hdiff2 hab7 (by dsimp only; omega)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, hmonoA,
        add_zero, zero_add]
      rw [hms]
      simp only [cost10_maskSet, ↓reduceIte, Bool.false_eq_true, hsA, hAu'.1, hAu'.2]
      dsimp only at har
      omega
    · by_cases hK32 : ∃ X ⊆ A, ∃ Y ⊆ B, X.card = 3 ∧ Y.card = 2 ∧ X ×ˢ Y ⊆ M
      · -- B4 (side A, symmetric): K_{3,2} = X x Y
        obtain ⟨X, hXA, Y, hYB, hXc, hYc, hXYM⟩ := hK32
        have hmonoB : mono10 H0 (maskSet B) = 0 := by
          rw [mono10_bip_eq H0 A hbip B]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p hp => ?_)
          have h1 := (mem_product.mp hp).1
          have h2 := (mem_product.mp hp).2
          intro h
          exact (mem_compl.mp (h.2.mpr h2)) h1
        have hmono1 : mono10 H0 (maskSet (B ∪ X)) ≤ 9 := by
          rw [hmonoBu X hXA]
          have hdisj := card_filter_add_not (s := X ×ˢ B) (p := fun p => H0.Adj p.1 p.2)
          have hmiss : X ×ˢ Y ⊆ (X ×ˢ B).filter fun p => ¬ H0.Adj p.1 p.2 := by
            intro p hp
            exact mem_filter.mpr ⟨product_subset_product Subset.rfl hYB hp, (mem_filter.mp (hXYM hp)).2⟩
          have hc := card_le_card hmiss
          rw [card_product, hXc, hYc] at hc
          rw [card_product, hXc, hB5] at hdisj
          omega
        refine ⟨[(1, maskSet B, false), (1, maskSet (B ∪ X), true)], fun s hs => ?_⟩
        obtain ⟨hms, hprod, hsA, hsB, _⟩ := hunpack s hs
        set S := univ.filter fun i : Fin 10 => bit10 s.val i.val = true
        have hBu' := hBA_set S X hXA
        have hps := prod_sdiff_card (S ∩ A) X (S ∩ B) Y M hprod hXYM
        rw [hXc, hYc] at hps
        have hab7 : (S ∩ B).card * (S ∩ A).card ≤ 7 := by
          have := card_le_card hprod
          rw [card_product, Nat.mul_comm] at this
          omega
        have ha5 : (S ∩ A).card ≤ 5 := (card_le_card inter_subset_right).trans hA5.le
        have hb5 : (S ∩ B).card ≤ 5 := (card_le_card inter_subset_right).trans hB5.le
        have ha0_3 : (S ∩ A ∩ X).card ≤ 3 := (card_le_card inter_subset_right).trans hXc.le
        have hb0_2 : (S ∩ B ∩ Y).card ≤ 2 := (card_le_card inter_subset_right).trans hYc.le
        have ha0_a : (S ∩ A ∩ X).card ≤ (S ∩ A).card := card_le_card inter_subset_left
        have hb0_b : (S ∩ B ∩ Y).card ≤ (S ∩ B).card := card_le_card inter_subset_left
        have hdiff2 : (S ∩ A).card - (S ∩ A ∩ X).card ≤ 2 := by
          rw [← card_sdiff_inter]
          have := sdiff_card_le_sub (S ∩ A) X A inter_subset_right hXA
          rw [hA5, hXc] at this; omega
        have hps' : (S ∩ B).card * (S ∩ A).card ≤ (S ∩ B ∩ Y).card * (S ∩ A ∩ X).card + 1 := by
          rw [Nat.mul_comm, Nat.mul_comm (S ∩ B ∩ Y).card]
          omega
        have har := bip_B4_arith ⟨(S ∩ B).card, by omega⟩ ⟨(S ∩ A).card, by omega⟩ ⟨(S ∩ B ∩ Y).card, by omega⟩ ⟨(S ∩ A ∩ X).card, by omega⟩
          hb0_2 ha0_3 hb0_b ha0_a hdiff2 hab7 hps'
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, hmonoB,
          add_zero, zero_add]
        rw [hms]
        simp only [cost10_maskSet, ↓reduceIte, Bool.false_eq_true, hsB, hBu'.1, hBu'.2]
        dsimp only at har
        omega
      · -- Neither K_{2,3} nor K_{3,2} in M! Check if there is a second K_{2,2}
        by_cases hTwo : ∃ A1 ⊆ A, ∃ B1 ⊆ B, A1.card = 2 ∧ B1.card = 2 ∧ A1 ×ˢ B1 ⊆ M ∧ (A1 ≠ A0 ∨ B1 ≠ B0)
        · -- B7: two K_{2,2}s share 1 edge, |M| = 7, M subset A0p x B0p
          obtain ⟨A1, hA1A, B1, hB1B, hA1c, hB1c, hA1B1M, hne⟩ := hTwo
          have hunion_sub : (A0 ×ˢ B0) ∪ (A1 ×ˢ B1) ⊆ M := union_subset hA0B0M hA1B1M
          have hint_eq : (A0 ×ˢ B0) ∩ (A1 ×ˢ B1) = (A0 ∩ A1) ×ˢ (B0 ∩ B1) := by
            ext ⟨x, y⟩; simp [and_left_comm, and_assoc]
          have huc := card_union_add_card_inter (A0 ×ˢ B0) (A1 ×ˢ B1)
          rw [hint_eq, card_product, card_product, card_product, hA0c, hB0c, hA1c, hB1c] at huc
          have hule : ((A0 ×ˢ B0) ∪ (A1 ×ˢ B1)).card ≤ 7 := (card_le_card hunion_sub).trans hMle7
          have hp_le : (A0 ∩ A1).card ≤ 2 := (card_le_card inter_subset_left).trans hA0c.le
          have hq_le : (B0 ∩ B1).card ≤ 2 := (card_le_card inter_subset_left).trans hB0c.le
          have hnot_p2 : (A0 ∩ A1).card ≠ 2 := by
            intro hp2
            have hAeq : A0 = A1 := by
              have h1 := eq_of_subset_of_card_le inter_subset_left (by omega : A0.card ≤ (A0 ∩ A1).card)
              have h2 := eq_of_subset_of_card_le inter_subset_right (by omega : A1.card ≤ (A0 ∩ A1).card)
              exact h1.symm.trans h2
            have hq_ne2 : (B0 ∩ B1).card ≠ 2 := by
              intro hq2
              have hBeq : B0 = B1 := by
                have h1 := eq_of_subset_of_card_le inter_subset_left (by omega : B0.card ≤ (B0 ∩ B1).card)
                have h2 := eq_of_subset_of_card_le inter_subset_right (by omega : B1.card ≤ (B0 ∩ B1).card)
                exact h1.symm.trans h2
              rcases hne with hneA | hneB
              · exact hneA hAeq.symm
              · exact hneB hBeq.symm
            have hq_le1 : (B0 ∩ B1).card ≤ 1 := by omega
            have hq_ge1 : 1 ≤ (B0 ∩ B1).card := by nlinarith
            have hq1 : (B0 ∩ B1).card = 1 := by omega
            have hBunion_c : (B0 ∪ B1).card = 3 := by
              have := card_union_add_card_inter B0 B1; omega
            have hK : A0 ×ˢ (B0 ∪ B1) ⊆ M := by
              intro ⟨u, v⟩ huv
              rcases mem_union.mp (mem_product.mp huv).2 with hv | hv
              · exact hA0B0M (mem_product.mpr ⟨(mem_product.mp huv).1, hv⟩)
              · exact hA1B1M (mem_product.mpr ⟨hAeq ▸ (mem_product.mp huv).1, hv⟩)
            exact hK23 ⟨A0, hA0A, B0 ∪ B1, union_subset hB0B hB1B, hA0c, hBunion_c, hK⟩
          have hnot_q2 : (B0 ∩ B1).card ≠ 2 := by
            intro hq2
            have hBeq : B0 = B1 := by
              have h1 := eq_of_subset_of_card_le inter_subset_left (by omega : B0.card ≤ (B0 ∩ B1).card)
              have h2 := eq_of_subset_of_card_le inter_subset_right (by omega : B1.card ≤ (B0 ∩ B1).card)
              exact h1.symm.trans h2
            have hp_le1 : (A0 ∩ A1).card ≤ 1 := by omega
            have hp_ge1 : 1 ≤ (A0 ∩ A1).card := by nlinarith
            have hp1 : (A0 ∩ A1).card = 1 := by omega
            have hAunion_c : (A0 ∪ A1).card = 3 := by
              have := card_union_add_card_inter A0 A1; omega
            have hK : (A0 ∪ A1) ×ˢ B0 ⊆ M := by
              intro ⟨u, v⟩ huv
              rcases mem_union.mp (mem_product.mp huv).1 with hu | hu
              · exact hA0B0M (mem_product.mpr ⟨hu, (mem_product.mp huv).2⟩)
              · exact hA1B1M (mem_product.mpr ⟨hu, hBeq ▸ (mem_product.mp huv).2⟩)
            exact hK32 ⟨A0 ∪ A1, union_subset hA0A hA1A, B0, hB0B, hAunion_c, hB0c, hK⟩
          have hp_le1 : (A0 ∩ A1).card ≤ 1 := by omega
          have hq_le1 : (B0 ∩ B1).card ≤ 1 := by omega
          have hmul_ge1 : 1 ≤ (A0 ∩ A1).card * (B0 ∩ B1).card := by omega
          have hp1 : (A0 ∩ A1).card = 1 := by nlinarith
          have hq1 : (B0 ∩ B1).card = 1 := by nlinarith
          rw [hp1, hq1] at huc
          have hMeq : (A0 ×ˢ B0) ∪ (A1 ×ˢ B1) = M :=
            eq_of_subset_of_card_le hunion_sub (by omega)
          have hM7 : M.card = 7 := by rw [← hMeq]; omega
          let A0p := A0 ∪ A1
          let B0p := B0 ∪ B1
          have hA0pA : A0p ⊆ A := union_subset hA0A hA1A
          have hB0pB : B0p ⊆ B := union_subset hB0B hB1B
          have hA0pc : A0p.card = 3 := by change (A0 ∪ A1).card = 3; have := card_union_add_card_inter A0 A1; omega
          have hB0pc : B0p.card = 3 := by change (B0 ∪ B1).card = 3; have := card_union_add_card_inter B0 B1; omega
          have hMsub : M ⊆ A0p ×ˢ B0p := by
            rw [← hMeq]
            exact union_subset (product_subset_product subset_union_left subset_union_left)
              (product_subset_product subset_union_right subset_union_right)
          have hmono1 : mono10 H0 (maskSet (A ∪ B0p)) ≤ 8 := by
            rw [hmonoAu B0p hB0pB]
            have hdisj := card_filter_add_not (s := A ×ˢ B0p) (p := fun p => H0.Adj p.1 p.2)
            have hmiss : M ⊆ (A ×ˢ B0p).filter fun p => ¬ H0.Adj p.1 p.2 := by
              intro p hp
              exact mem_filter.mpr ⟨product_subset_product hA0pA Subset.rfl (hMsub hp), (mem_filter.mp hp).2⟩
            have hc := card_le_card hmiss
            rw [card_product, hA5, hB0pc] at hdisj
            omega
          have hmono2 : mono10 H0 (maskSet (B ∪ A0p)) ≤ 8 := by
            rw [hmonoBu A0p hA0pA]
            have hdisj := card_filter_add_not (s := A0p ×ˢ B) (p := fun p => H0.Adj p.1 p.2)
            have hmiss : M ⊆ (A0p ×ˢ B).filter fun p => ¬ H0.Adj p.1 p.2 := by
              intro p hp
              exact mem_filter.mpr ⟨product_subset_product Subset.rfl hB0pB (hMsub hp), (mem_filter.mp hp).2⟩
            have hc := card_le_card hmiss
            rw [card_product, hA0pc, hB5] at hdisj
            omega
          refine ⟨[(1, maskSet A, false), (1, maskSet A, true),
            (1, maskSet (A ∪ B0p), true), (1, maskSet (B ∪ A0p), true)], fun s hs => ?_⟩
          obtain ⟨hms, hprod, hsA, hsB, hAu⟩ := hunpack s hs
          set S := univ.filter fun i : Fin 10 => bit10 s.val i.val = true
          have hAu' := hAu B0p hB0pB
          have hBu' := hBA_set S A0p hA0pA
          have hab7 : (S ∩ A).card * (S ∩ B).card ≤ 7 := by
            have := card_le_card hprod; rw [card_product] at this; omega
          have hprod_sub : (S ∩ A) ×ˢ (S ∩ B) ⊆ (S ∩ A ∩ A0p) ×ˢ (S ∩ B ∩ B0p) := by
            intro ⟨u, v⟩ huv
            have hMuv := hMsub (hprod huv)
            exact mem_product.mpr ⟨mem_inter.mpr ⟨(mem_product.mp huv).1, (mem_product.mp hMuv).1⟩,
              mem_inter.mpr ⟨(mem_product.mp huv).2, (mem_product.mp hMuv).2⟩⟩
          have hab_le : (S ∩ A).card * (S ∩ B).card ≤ (S ∩ A ∩ A0p).card * (S ∩ B ∩ B0p).card := by
            have := card_le_card hprod_sub; rwa [card_product, card_product] at this
          have ha5 : (S ∩ A).card ≤ 5 := (card_le_card inter_subset_right).trans hA5.le
          have hb5 : (S ∩ B).card ≤ 5 := (card_le_card inter_subset_right).trans hB5.le
          have ha0_3 : (S ∩ A ∩ A0p).card ≤ 3 := (card_le_card inter_subset_right).trans hA0pc.le
          have hb0_3 : (S ∩ B ∩ B0p).card ≤ 3 := (card_le_card inter_subset_right).trans hB0pc.le
          have ha0_a : (S ∩ A ∩ A0p).card ≤ (S ∩ A).card := card_le_card inter_subset_left
          have hb0_b : (S ∩ B ∩ B0p).card ≤ (S ∩ B).card := card_le_card inter_subset_left
          have har := bip_B7_arith ⟨(S ∩ A).card, by omega⟩ ⟨(S ∩ B).card, by omega⟩ ⟨(S ∩ A ∩ A0p).card, by omega⟩ ⟨(S ∩ B ∩ B0p).card, by omega⟩
            ha0_3 hb0_3 ha0_a hb0_b hab7 hab_le
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, hmonoA,
            add_zero, zero_add]
          rw [hms]
          simp only [cost10_maskSet, ↓reduceIte, Bool.false_eq_true, hsA, hAu'.1, hAu'.2, hBu'.1, hBu'.2]
          dsimp only at har
          omega
        · -- Unique K_{2,2} = A0 x B0!
          have huniq (S : Finset (Fin 10)) (hprod : (S ∩ A) ×ˢ (S ∩ B) ⊆ M) :
              2 ≤ (S ∩ A).card → 2 ≤ (S ∩ B).card →
              (S ∩ A).card = 2 ∧ (S ∩ B).card = 2 ∧ (S ∩ A ∩ A0).card = 2 ∧ (S ∩ B ∩ B0).card = 2 := by
            intro ha2 hb2
            have heqA : S ∩ A = A0 := by
              obtain ⟨X, hXsub, hXc⟩ := exists_subset_card_eq ha2
              obtain ⟨Y, hYsub, hYc⟩ := exists_subset_card_eq hb2
              have hXYM : X ×ˢ Y ⊆ M := (product_subset_product hXsub hYsub).trans hprod
              have hXA0 : X = A0 := by
                by_contra hne
                exact hTwo ⟨X, hXsub.trans inter_subset_right, Y, hYsub.trans inter_subset_right,
                  hXc, hYc, hXYM, Or.inl hne⟩
              have hYB0 : Y = B0 := by
                by_contra hne
                exact hTwo ⟨X, hXsub.trans inter_subset_right, Y, hYsub.trans inter_subset_right,
                  hXc, hYc, hXYM, Or.inr hne⟩
              have hA0sub : A0 ⊆ S ∩ A := hXA0 ▸ hXsub
              have hB0sub : B0 ⊆ S ∩ B := hYB0 ▸ hYsub
              by_contra hneS
              have hlt : A0.card < (S ∩ A).card :=
                card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA0sub, Ne.symm hneS⟩)
              obtain ⟨x, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
              have hxnotA0 : x ∉ A0 := hx.2
              have hX3 : (insert x A0).card = 3 := by rw [card_insert_of_notMem hxnotA0, hA0c]
              have hsub3 : insert x A0 ⊆ S ∩ A := insert_subset hx.1 hA0sub
              exact hK32 ⟨insert x A0, hsub3.trans inter_subset_right, B0, hB0B, hX3, hB0c,
                (product_subset_product hsub3 hB0sub).trans hprod⟩
            have heqB : S ∩ B = B0 := by
              obtain ⟨Y, hYsub, hYc⟩ := exists_subset_card_eq hb2
              have hXYM : A0 ×ˢ Y ⊆ M := (product_subset_product (heqA ▸ Subset.rfl) hYsub).trans hprod
              have hYB0 : Y = B0 := by
                by_contra hne
                exact hTwo ⟨A0, hA0A, Y, hYsub.trans inter_subset_right, hA0c, hYc, hXYM, Or.inr hne⟩
              have hB0sub : B0 ⊆ S ∩ B := hYB0 ▸ hYsub
              by_contra hneS
              have hlt : B0.card < (S ∩ B).card :=
                card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB0sub, Ne.symm hneS⟩)
              obtain ⟨y, hy⟩ := exists_mem_notMem_of_card_lt_card hlt
              have hY3 : (insert y B0).card = 3 := by rw [card_insert_of_notMem hy.2, hB0c]
              have hsub3 : insert y B0 ⊆ S ∩ B := insert_subset hy.1 hB0sub
              exact hK23 ⟨A0, hA0A, insert y B0, hsub3.trans inter_subset_right, hA0c, hY3,
                (product_subset_product (heqA ▸ Subset.rfl) hsub3).trans hprod⟩
            rw [heqA, heqB, inter_self, inter_self]
            exact ⟨hA0c, hB0c, hA0c, hB0c⟩
          by_cases htouch : ∃ p ∈ M \ (A0 ×ˢ B0), p.1 ∈ A0 ∨ p.2 ∈ B0
          · -- B5: some extra missing edge touches A0 or B0 -> mono(AuB0) + mono(BuA0) <= 11
            obtain ⟨p, hp, hptouch⟩ := htouch
            have hpM : p ∈ M := (mem_sdiff.mp hp).1
            have hpnot : p ∉ A0 ×ˢ B0 := (mem_sdiff.mp hp).2
            have hmono_AB0 : mono10 H0 (maskSet (A ∪ B0)) ≤ 6 := by
              rw [hmonoAu B0 hB0B]
              have hdisj := card_filter_add_not (s := A ×ˢ B0) (p := fun q => H0.Adj q.1 q.2)
              have hmiss : A0 ×ˢ B0 ⊆ (A ×ˢ B0).filter fun q => ¬ H0.Adj q.1 q.2 :=
                fun q hq => mem_filter.mpr ⟨product_subset_product hA0A Subset.rfl hq, (mem_filter.mp (hA0B0M hq)).2⟩
              have hc := card_le_card hmiss
              rw [card_product, hA0c, hB0c] at hc; rw [card_product, hA5, hB0c] at hdisj; omega
            have hmono_BA0 : mono10 H0 (maskSet (B ∪ A0)) ≤ 6 := by
              rw [hmonoBu A0 hA0A]
              have hdisj := card_filter_add_not (s := A0 ×ˢ B) (p := fun q => H0.Adj q.1 q.2)
              have hmiss : A0 ×ˢ B0 ⊆ (A0 ×ˢ B).filter fun q => ¬ H0.Adj q.1 q.2 :=
                fun q hq => mem_filter.mpr ⟨product_subset_product Subset.rfl hB0B hq, (mem_filter.mp (hA0B0M hq)).2⟩
              have hc := card_le_card hmiss
              rw [card_product, hA0c, hB0c] at hc; rw [card_product, hA0c, hB5] at hdisj; omega
            have hmono_sum : mono10 H0 (maskSet (A ∪ B0)) + mono10 H0 (maskSet (B ∪ A0)) ≤ 11 := by
              rcases hptouch with hpA0 | hpB0
              · have hmono2 : mono10 H0 (maskSet (B ∪ A0)) ≤ 5 := by
                  rw [hmonoBu A0 hA0A]
                  have hdisj := card_filter_add_not (s := A0 ×ˢ B) (p := fun q => H0.Adj q.1 q.2)
                  have hmiss : insert p (A0 ×ˢ B0) ⊆ (A0 ×ˢ B).filter fun q => ¬ H0.Adj q.1 q.2 := by
                    intro q hq
                    rcases mem_insert.mp hq with rfl | hq0
                    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hpA0, (mem_product.mp (mem_filter.mp hpM).1).2⟩, (mem_filter.mp hpM).2⟩
                    · exact mem_filter.mpr ⟨product_subset_product Subset.rfl hB0B hq0, (mem_filter.mp (hA0B0M hq0)).2⟩
                  have hc := card_le_card hmiss
                  rw [card_insert_of_notMem hpnot, card_product, hA0c, hB0c] at hc
                  rw [card_product, hA0c, hB5] at hdisj
                  omega
                omega
              · have hmono1 : mono10 H0 (maskSet (A ∪ B0)) ≤ 5 := by
                  rw [hmonoAu B0 hB0B]
                  have hdisj := card_filter_add_not (s := A ×ˢ B0) (p := fun q => H0.Adj q.1 q.2)
                  have hmiss : insert p (A0 ×ˢ B0) ⊆ (A ×ˢ B0).filter fun q => ¬ H0.Adj q.1 q.2 := by
                    intro q hq
                    rcases mem_insert.mp hq with rfl | hq0
                    · exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hpM).1).1, hpB0⟩, (mem_filter.mp hpM).2⟩
                    · exact mem_filter.mpr ⟨product_subset_product hA0A Subset.rfl hq0, (mem_filter.mp (hA0B0M hq0)).2⟩
                  have hc := card_le_card hmiss
                  rw [card_insert_of_notMem hpnot, card_product, hA0c, hB0c] at hc
                  rw [card_product, hA5, hB0c] at hdisj
                  omega
                omega
            refine ⟨[(3, maskSet A, false), (3, maskSet A, true),
              (1, maskSet (A ∪ B0), true), (1, maskSet (B ∪ A0), true)], fun s hs => ?_⟩
            obtain ⟨hms, hprod, hsA, hsB, hAu⟩ := hunpack s hs
            set S := univ.filter fun i : Fin 10 => bit10 s.val i.val = true
            have hAu' := hAu B0 hB0B
            have hBu' := hBA_set S A0 hA0A
            have hps := prod_sdiff_card (S ∩ A) A0 (S ∩ B) B0 M hprod hA0B0M
            rw [hA0c, hB0c] at hps
            have ha5 : (S ∩ A).card ≤ 5 := (card_le_card inter_subset_right).trans hA5.le
            have hb5 : (S ∩ B).card ≤ 5 := (card_le_card inter_subset_right).trans hB5.le
            have ha0_2 : (S ∩ A ∩ A0).card ≤ 2 := (card_le_card inter_subset_right).trans hA0c.le
            have hb0_2 : (S ∩ B ∩ B0).card ≤ 2 := (card_le_card inter_subset_right).trans hB0c.le
            have ha0_a : (S ∩ A ∩ A0).card ≤ (S ∩ A).card := card_le_card inter_subset_left
            have hb0_b : (S ∩ B ∩ B0).card ≤ (S ∩ B).card := card_le_card inter_subset_left
            have hda3 : (S ∩ A).card - (S ∩ A ∩ A0).card ≤ 3 := by
              rw [← card_sdiff_inter]; have := sdiff_card_le_sub (S ∩ A) A0 A inter_subset_right hA0A; rw [hA5, hA0c] at this; omega
            have hdb3 : (S ∩ B).card - (S ∩ B ∩ B0).card ≤ 3 := by
              rw [← card_sdiff_inter]; have := sdiff_card_le_sub (S ∩ B) B0 B inter_subset_right hB0B; rw [hB5, hB0c] at this; omega
            have har := bip_B5_arith ⟨(S ∩ A).card, by omega⟩ ⟨(S ∩ B).card, by omega⟩ ⟨(S ∩ A ∩ A0).card, by omega⟩ ⟨(S ∩ B ∩ B0).card, by omega⟩
              ha0_2 hb0_2 ha0_a hb0_b hda3 hdb3 (by dsimp only; omega) (huniq S hprod)
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, hmonoA,
              mul_zero, add_zero, zero_add]
            rw [hms]
            simp only [cost10_maskSet, ↓reduceIte, Bool.false_eq_true, hsA, hAu'.1, hAu'.2, hBu'.1, hBu'.2]
            dsimp only at har
            omega
          · -- B6: NO extra missing edge touches A0 or B0!
            have hmono_BA0 : mono10 H0 (maskSet (B ∪ A0)) ≤ 6 := by
              rw [hmonoBu A0 hA0A]
              have hdisj := card_filter_add_not (s := A0 ×ˢ B) (p := fun q => H0.Adj q.1 q.2)
              have hmiss : A0 ×ˢ B0 ⊆ (A0 ×ˢ B).filter fun q => ¬ H0.Adj q.1 q.2 :=
                fun q hq => mem_filter.mpr ⟨product_subset_product Subset.rfl hB0B hq, (mem_filter.mp (hA0B0M hq)).2⟩
              have hc := card_le_card hmiss
              rw [card_product, hA0c, hB0c] at hc; rw [card_product, hA0c, hB5] at hdisj; omega
            have hmono_A0B0 : mono10 H0 (maskSet (A0 ∪ B0)) ≤ 9 := by
              rw [mono10_bip_eq H0 A hbip (A0 ∪ B0)]
              have hsub : ((A ×ˢ B).filter fun p => H0.Adj p.1 p.2 ∧ (p.1 ∈ A0 ∪ B0 ↔ p.2 ∈ A0 ∪ B0)) ⊆
                  (A \ A0) ×ˢ (B \ B0) := by
                intro ⟨x, y⟩ hxy
                rcases mem_filter.mp hxy with ⟨hprod, hadj, hiff⟩
                have hxA : x ∈ A := (mem_product.mp hprod).1
                have hyB : y ∈ B := (mem_product.mp hprod).2
                have hxnotB0 : x ∉ B0 := fun h => (mem_compl.mp (hB0B h)) hxA
                have hynotA0 : y ∉ A0 := fun h => (mem_compl.mp hyB) (hA0A h)
                have hiff' : x ∈ A0 ↔ y ∈ B0 := by simpa [hxnotB0, hynotA0] using hiff
                have hxnotA0 : x ∉ A0 := by
                  intro hx0
                  have hy0 := hiff'.mp hx0
                  exact (mem_filter.mp (hA0B0M (mem_product.mpr ⟨hx0, hy0⟩))).2 hadj
                have hynotB0 : y ∉ B0 := fun hy0 => hxnotA0 (hiff'.mpr hy0)
                exact mem_product.mpr ⟨mem_sdiff.mpr ⟨hxA, hxnotA0⟩, mem_sdiff.mpr ⟨hyB, hynotB0⟩⟩
              have hc := card_le_card hsub
              rw [card_product, card_sdiff_of_subset hA0A, card_sdiff_of_subset hB0B, hA5, hB5, hA0c, hB0c] at hc
              exact hc
            refine ⟨[(2, maskSet A, true), (1, maskSet (B ∪ A0), true), (1, maskSet (A0 ∪ B0), false)], fun s hs => ?_⟩
            obtain ⟨hms, hprod, hsA, hsB, _⟩ := hunpack s hs
            set S := univ.filter fun i : Fin 10 => bit10 s.val i.val = true
            have hBu' := hBA_set S A0 hA0A
            have hA0B0_inter : (S ∩ (A0 ∪ B0)).card = (S ∩ A ∩ A0).card + (S ∩ B ∩ B0).card := by
              have hdisj : Disjoint (S ∩ A ∩ A0) (S ∩ B ∩ B0) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (mem_compl.mp (mem_inter.mp (mem_inter.mp hx2).1).2) (mem_inter.mp (mem_inter.mp hx1).1).2
              have heq : S ∩ (A0 ∪ B0) = (S ∩ A ∩ A0) ∪ (S ∩ B ∩ B0) := by
                ext x
                simp only [mem_inter, mem_union]
                constructor
                · rintro ⟨hxS, hx0 | hy0⟩
                  · exact Or.inl ⟨⟨hxS, hA0A hx0⟩, hx0⟩
                  · exact Or.inr ⟨⟨hxS, hB0B hy0⟩, hy0⟩
                · rintro (⟨⟨hxS, _⟩, hx0⟩ | ⟨⟨hxS, _⟩, hy0⟩)
                  · exact ⟨hxS, Or.inl hx0⟩
                  · exact ⟨hxS, Or.inr hy0⟩
              rw [heq, card_union_of_disjoint hdisj]
            have hA0B0_sdiff : (S \ (A0 ∪ B0)).card =
                ((S ∩ A).card - (S ∩ A ∩ A0).card) + ((S ∩ B).card - (S ∩ B ∩ B0).card) := by
              have hdisj : Disjoint ((S ∩ A) \ A0) ((S ∩ B) \ B0) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                exact (mem_compl.mp (mem_inter.mp (mem_sdiff.mp hx2).1).2) (mem_inter.mp (mem_sdiff.mp hx1).1).2
              have heq : S \ (A0 ∪ B0) = ((S ∩ A) \ A0) ∪ ((S ∩ B) \ B0) := by
                ext x
                simp only [mem_sdiff, mem_union, mem_inter, B, mem_compl]
                by_cases hxA : x ∈ A
                · have hxnotB0 : x ∉ B0 := fun h => (mem_compl.mp (hB0B h)) hxA
                  simp [hxA, hxnotB0]
                · have hxnotA0 : x ∉ A0 := fun h => hxA (hA0A h)
                  simp [hxA, hxnotA0]
              rw [heq, card_union_of_disjoint hdisj, card_sdiff_inter, card_sdiff_inter]
            have hno_a0b : 0 < (S ∩ A ∩ A0).card → (S ∩ B).card = (S ∩ B ∩ B0).card := by
              intro hpos
              obtain ⟨x, hx⟩ := card_pos.mp hpos
              by_contra hne
              have hle_b : (S ∩ B ∩ B0).card ≤ (S ∩ B).card := card_le_card inter_subset_left
              have hne_sd : ((S ∩ B) \ B0).Nonempty := by rw [← card_pos, card_sdiff_inter]; omega
              obtain ⟨y, hy⟩ := hne_sd
              have hxyM : (x, y) ∈ M := hprod (mem_product.mpr ⟨(mem_inter.mp hx).1, (mem_sdiff.mp hy).1⟩)
              have hnot0 : (x, y) ∉ A0 ×ˢ B0 := fun h => (mem_sdiff.mp hy).2 (mem_product.mp h).2
              exact htouch ⟨(x, y), mem_sdiff.mpr ⟨hxyM, hnot0⟩, Or.inl (mem_inter.mp hx).2⟩
            have hno_b0a : 0 < (S ∩ B ∩ B0).card → (S ∩ A).card = (S ∩ A ∩ A0).card := by
              intro hpos
              obtain ⟨y, hy⟩ := card_pos.mp hpos
              by_contra hne
              have hle_a : (S ∩ A ∩ A0).card ≤ (S ∩ A).card := card_le_card inter_subset_left
              have hne_sd : ((S ∩ A) \ A0).Nonempty := by rw [← card_pos, card_sdiff_inter]; omega
              obtain ⟨x, hx⟩ := hne_sd
              have hxyM : (x, y) ∈ M := hprod (mem_product.mpr ⟨(mem_sdiff.mp hx).1, (mem_inter.mp hy).1⟩)
              have hnot0 : (x, y) ∉ A0 ×ˢ B0 := fun h => (mem_sdiff.mp hx).2 (mem_product.mp h).1
              exact htouch ⟨(x, y), mem_sdiff.mpr ⟨hxyM, hnot0⟩, Or.inr (mem_inter.mp hy).2⟩
            have ha5 : (S ∩ A).card ≤ 5 := (card_le_card inter_subset_right).trans hA5.le
            have hb5 : (S ∩ B).card ≤ 5 := (card_le_card inter_subset_right).trans hB5.le
            have ha0_2 : (S ∩ A ∩ A0).card ≤ 2 := (card_le_card inter_subset_right).trans hA0c.le
            have hb0_2 : (S ∩ B ∩ B0).card ≤ 2 := (card_le_card inter_subset_right).trans hB0c.le
            have ha0_a : (S ∩ A ∩ A0).card ≤ (S ∩ A).card := card_le_card inter_subset_left
            have hb0_b : (S ∩ B ∩ B0).card ≤ (S ∩ B).card := card_le_card inter_subset_left
            have har := bip_B6_arith ⟨(S ∩ A).card, by omega⟩ ⟨(S ∩ B).card, by omega⟩ ⟨(S ∩ A ∩ A0).card, by omega⟩ ⟨(S ∩ B ∩ B0).card, by omega⟩
              ha0_2 hb0_2 ha0_a hb0_b hno_a0b hno_b0a (huniq S hprod)
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, hmonoA,
              mul_zero, add_zero, zero_add]
            rw [hms]
            simp only [cost10_maskSet, ↓reduceIte, Bool.false_eq_true, hsA, hBu'.1, hBu'.2,
              hA0B0_inter, hA0B0_sdiff]
            dsimp only at har
            omega

private lemma bipartite_ten_cut (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (A : Finset (Fin 10)) (hbip : ∀ i j : Fin 10, H0.Adj i j → (i ∈ A ↔ j ∉ A)) :
    Good10 H0 := by
  by_cases hAB : A.card ≤ Aᶜ.card
  · exact bipartite_ten_cut_ordered H0 hE A hbip hAB
  · have hbip' : ∀ i j : Fin 10, H0.Adj i j → (i ∈ Aᶜ ↔ j ∉ Aᶜ) := by
      intro i j hij
      simp only [mem_compl, not_not]
      have := hbip i j hij
      tauto
    have hAB' : Aᶜ.card ≤ Aᶜᶜ.card := by rw [compl_compl]; omega
    exact bipartite_ten_cut_ordered H0 hE Aᶜ hbip' hAB'

private lemma bipartite_of_mask (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card) (m : ℕ)
    (hbip : ∀ i j : Fin 10, H0.Adj i j → bit10 m i.val ≠ bit10 m j.val) : Good10 H0 := by
  let A : Finset (Fin 10) := univ.filter fun i : Fin 10 => bit10 m i.val = true
  refine bipartite_ten_cut H0 hE A fun i j hij => ?_
  have hne := hbip i j hij
  simp only [A, mem_filter, mem_univ, true_and]
  cases hi : bit10 m i.val <;> cases hj : bit10 m j.val <;> simp_all

/- ### Part 4: Template catalog and compact certificates -/

def catHex : ℕ := 0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe

def catEdge (k : Fin 31) (i j : ℕ) : Bool :=
  catHex.testBit (100 * k.val + 10 * i + j)

def tmplG (k : Fin 31) : ℕ :=
  (catHex / 2 ^ (100 * k.val)) % 2 ^ 100

private lemma gEdge_tmplG_eq_catEdge :
    ∀ k : Fin 31, ∀ i j : Fin 10, gEdge (tmplG k) i.val j.val = catEdge k i.val j.val := by
  decide +kernel

def singleCerts : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × Bool)) :=
[
  (8, 0x240701c0701c07819f87e3f0, 1, [(2, 0x7, false), (1, 0xf, true), (1, 0x1f0, false), (1, 0x1f8, false)]),
  (9, 0x640701c0701e06819f87e3e0, 1, [(2, 0x6, false), (2, 0x1f8, false)]),
  (10, 0x6c0701c0701e04811f8f83e0, 0, [(1, 0x7, false), (1, 0x1f, true), (2, 0x1fb, true)]),
  (11, 0xe40701c0781a06819f87e3c0, 1, [(2, 0x6, false), (2, 0x1f8, false)]),
  (18, 0xdc0f03c0f822087c3c0f03c0, 1, [(6, 0xf, false), (4, 0x37, false), (6, 0x3f, true), (1, 0xf7, true), (1, 0x177, true), (1, 0x1b7, true), (4, 0x1f0, false), (1, 0x1f3, true), (1, 0x1f5, true), (1, 0x1f6, true)]),
  (19, 0x1cc0f03e0c8320c7c1f0e0380, 1, [(1, 0xf, false), (1, 0x73, false), (1, 0x7f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  (20, 0x228079d08320c8381588dc178, 0, [(2, 0x83, false), (2, 0x8f, true)]),
  (21, 0x268079908320e0581598d8178, 0, [(1, 0x87, false), (1, 0x9a, false), (1, 0x19b, true), (1, 0x1f8, true)]),
  (23, 0x4ca0901c0781605418f8b21f0, 0, [(1, 0x7, false), (1, 0xf8, false), (1, 0x136, false), (1, 0x136, true), (1, 0x1f0, false), (1, 0x1f8, false), (2, 0x1fa, true)]),
  (27, 0x941303c0f8290c3c2d0783c0, 0, [(2, 0xf, false), (1, 0x3f, true), (1, 0xf0, false), (1, 0x12f, true), (1, 0x1e0, false)])
]

def del1_22Entries : List (List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool)) :=
[
  ([], 0x2580f9a08721e0964360d8170, 0, [], [(2, 0x87, false), (2, 0x9f, true)]),
  ([(0, 4)], 0x2580f9a08721e0864360d8160, 0, [], [(2, 0x87, false), (2, 0x9f, true)]),
  ([(0, 5)], 0x2580f9a08721a0964360d8150, 0, [], [(1, 0x87, false), (1, 0x8f, false), (1, 0x96, false), (1, 0x9f, true), (1, 0x170, false), (1, 0x196, true)]),
  ([(0, 6)], 0x2580f9a08621e0964360d8130, 0, [], [(1, 0x87, false), (1, 0x8f, false), (1, 0x96, false), (1, 0x9f, true), (1, 0x170, false), (1, 0x196, true)]),
  ([(0, 8)], 0x2580e9a08721e0964360d8070, 0, [], [(1, 0x87, false), (1, 0x8f, false), (1, 0x96, false), (1, 0x9f, true), (1, 0x170, false), (1, 0x196, true)]),
  ([(1, 5)], 0x2580f9a0872160964360d0170, 0, [], [(2, 0x87, false), (2, 0x9f, true)]),
  ([(1, 6)], 0x2580f9a08521e0964360c8170, 0, [], [(2, 0x87, false), (2, 0x9f, true)]),
  ([(1, 8)], 0x2580d9a08721e096436098170, 0, [], [(1, 0xf, false), (1, 0x87, false), (1, 0x8f, true), (1, 0x9f, true), (1, 0x196, false), (1, 0x197, true)]),
  ([(1, 9)], 0x2500f9a08721e096436058170, 0, [], [(1, 0x87, false), (1, 0x8f, false), (1, 0x96, false), (1, 0x9f, true), (1, 0x170, false), (1, 0x196, true)]),
  ([(2, 5)], 0x2580f9a08720e0964340d8170, 0, [], [(2, 0x87, false), (2, 0x9f, true)]),
  ([(2, 6)], 0x2580f9a08321e0964320d8170, 0, [], [(2, 0x87, false), (2, 0x9f, true)]),
  ([(2, 8)], 0x2580b9a08721e0964260d8170, 0, [], [(1, 0xf, false), (1, 0x87, false), (1, 0x8f, true), (1, 0x9f, true), (1, 0x196, false), (1, 0x197, true)]),
  ([(2, 9)], 0x2480f9a08721e0964160d8170, 0, [], [(1, 0x87, false), (1, 0x8f, false), (1, 0x96, false), (1, 0x9f, true), (1, 0x170, false), (1, 0x196, true)]),
  ([(3, 4)], 0x2580f9a08721e0160360d8170, 0, [], [(2, 0x87, false), (2, 0x9f, true)]),
  ([(3, 7)], 0x2580f9808721e0944360d8170, 0, [], [(2, 0x87, false), (2, 0x9f, true)]),
  ([(3, 8)], 0x258079a08721e0924360d8170, 0, [], [(2, 0x87, false), (2, 0x9f, true)]),
  ([(4, 9)], 0x2180f9a08721c0964360d8170, 0, [], [(2, 0x87, false), (2, 0x9f, true)]),
  ([(5, 7)], 0x2580f9208701e0964360d8170, 0, [], [(1, 0xf, false), (1, 0x87, false), (1, 0x8f, true), (1, 0x9f, true), (1, 0x196, false), (1, 0x197, true)]),
  ([(6, 7)], 0x2580f8a00721e0964360d8170, 0, [], [(1, 0xf, false), (1, 0x87, false), (1, 0x8f, true), (1, 0x9f, true), (1, 0x196, false), (1, 0x197, true)]),
  ([(7, 9)], 0x580f1a08721e0964360d8170, 0, [], [(1, 0x87, false), (1, 0x8f, false), (1, 0x96, false), (1, 0x9f, true), (1, 0x170, false), (1, 0x196, true)])
]

def del1_25Entries : List (List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool)) :=
[
  ([], 0xb81903c0f84526f02d0b41e0, 0, [], [(1, 0xf, false), (1, 0x1f, true), (1, 0x12e, false), (1, 0x12f, true), (1, 0x1e6, true)]),
  ([(0, 5)], 0xb81903c0f84126f02d0b41c0, 0, [], [(1, 0x2f, false), (1, 0x3f, true), (1, 0x12f, true), (1, 0x1e6, true)]),
  ([(0, 6)], 0xb81903c0e84526f02d0b41a0, 0, [], [(1, 0xf, false), (1, 0x1f, true), (1, 0x2e, false), (1, 0x12e, false), (1, 0x12f, true), (1, 0x1ae, true)]),
  ([(0, 7)], 0xb8190380f84526f02d0b4160, 0, [], [(1, 0xf, false), (1, 0x1f, true), (1, 0x2e, false), (1, 0x12e, false), (1, 0x12f, true), (1, 0x1ae, true)]),
  ([(0, 8)], 0xb81803c0f84526f02d0b40e0, 0, [], [(1, 0xf, false), (1, 0x1f, true), (1, 0x2e, false), (1, 0x12e, false), (1, 0x12f, true), (1, 0x1ae, true)]),
  ([(1, 4)], 0xb81903c0f84524f02d0b01e0, 0, [], [(1, 0x2f, false), (1, 0x3f, true), (1, 0x12f, true), (1, 0x1e6, true)]),
  ([(1, 6)], 0xb81903c0d84526f02d0a41e0, 0, [], [(1, 0xf, false), (1, 0x1f, true), (1, 0x12e, false), (1, 0x12f, true), (1, 0x1e6, true)]),
  ([(1, 7)], 0xb8190340f84526f02d0941e0, 0, [], [(1, 0xf, false), (1, 0x1f, true), (1, 0x12e, false), (1, 0x12f, true), (1, 0x1e6, true)]),
  ([(1, 9)], 0xb01903c0f84526f02d0341e0, 0, [], [(1, 0xf, false), (1, 0x19, false), (1, 0x12f, true), (1, 0x1e0, false)]),
  ([(2, 4)], 0xb81903c0f84522f02c0b41e0, 0, [], [(1, 0x2f, false), (1, 0x3f, true), (1, 0x12f, true), (1, 0x1e6, true)]),
  ([(2, 6)], 0xb81903c0b84526f0290b41e0, 0, [], [(1, 0xf, false), (1, 0x1f, true), (1, 0x12e, false), (1, 0x12f, true), (1, 0x1e6, true)]),
  ([(2, 7)], 0xb81902c0f84526f0250b41e0, 0, [], [(1, 0xf, false), (1, 0x1f, true), (1, 0x12e, false), (1, 0x12f, true), (1, 0x1e6, true)]),
  ([(2, 9)], 0xa81903c0f84526f00d0b41e0, 0, [], [(1, 0xf, false), (1, 0x19, false), (1, 0x12f, true), (1, 0x1e0, false)]),
  ([(3, 6)], 0xb81903c0784526e02d0b41e0, 0, [], [(1, 0xf, false), (1, 0x126, false), (1, 0x12f, true), (1, 0x1ee, true)]),
  ([(3, 7)], 0xb81901c0f84526d02d0b41e0, 0, [], [(1, 0xf, false), (1, 0x126, false), (1, 0x12f, true), (1, 0x1ee, true)]),
  ([(3, 8)], 0xb81103c0f84526b02d0b41e0, 0, [], [(1, 0x2f, false), (1, 0x3f, true), (1, 0x12f, true), (1, 0x1e6, true)]),
  ([(3, 9)], 0x981903c0f84526702d0b41e0, 0, [], [(1, 0x2f, false), (1, 0x2f, true), (1, 0x126, false), (1, 0x1e0, false), (1, 0x1e6, true)]),
  ([(4, 5)], 0xb81903c0f80506f02d0b41e0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x12f, true), (1, 0x1e6, true)]),
  ([(4, 8)], 0xb80903c0f84426f02d0b41e0, 0, [], [(1, 0xf, false), (1, 0x1f, true), (1, 0x2e, false), (1, 0x12e, false), (1, 0x12f, true), (1, 0x1ae, true)]),
  ([(5, 9)], 0x381903c0f04526f02d0b41e0, 0, [], [(1, 0xf, false), (1, 0x19, false), (1, 0x12f, true), (1, 0x1e0, false)])
]

def k26Entries : List (List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool)) :=
[
  ([], 0xcc3303c0fc330c3c0f0f03c0, 0, [], [(1, 0xf, false), (1, 0x33, false), (1, 0x3f, true), (1, 0xf0, false), (1, 0xf3, true)]),
  ([(0, 6)], 0xcc3303c0ec330c3c0f0f0380, 1, [], [(4, 0xe, false), (25, 0xf, false), (4, 0x32, false), (38, 0x33, false), (22, 0x3f, true), (11, 0x73, false), (5, 0x7f, true), (5, 0xb0, false), (39, 0xf0, false), (10, 0xf1, false), (87, 0xf3, true)]),
  ([(0, 7)], 0xcc330380fc330c3c0f0f0340, 1, [], [(4, 0xe, false), (25, 0xf, false), (4, 0x32, false), (38, 0x33, false), (22, 0x3f, true), (5, 0x70, false), (11, 0xb3, false), (5, 0xbf, true), (39, 0xf0, false), (10, 0xf1, false), (87, 0xf3, true)]),
  ([(0, 8)], 0xcc3203c0fc330c3c0f0f02c0, 1, [], [(5, 0xe, false), (39, 0xf, false), (5, 0x32, false), (22, 0x33, false), (25, 0x3f, true), (87, 0xf0, false), (11, 0xf2, true), (38, 0xf3, true), (10, 0x10f, false), (4, 0x13f, true), (4, 0x1f3, true)]),
  ([(0, 9)], 0xc83303c0fc330c3c0f0f01c0, 1, [], [(5, 0xe, false), (39, 0xf, false), (5, 0x32, false), (22, 0x33, false), (25, 0x3f, true), (87, 0xf0, false), (11, 0xf2, true), (38, 0xf3, true), (4, 0x10c, false), (4, 0x1c0, false), (10, 0x1f0, true)]),
  ([(1, 6)], 0xcc3303c0dc330c3c0f0e03c0, 1, [], [(4, 0xd, false), (25, 0xf, false), (4, 0x31, false), (38, 0x33, false), (22, 0x3f, true), (11, 0x73, false), (5, 0x7f, true), (5, 0xb0, false), (39, 0xf0, false), (10, 0xf2, false), (87, 0xf3, true)]),
  ([(1, 7)], 0xcc330340fc330c3c0f0d03c0, 1, [], [(4, 0xd, false), (25, 0xf, false), (4, 0x31, false), (38, 0x33, false), (22, 0x3f, true), (5, 0x70, false), (11, 0xb3, false), (5, 0xbf, true), (39, 0xf0, false), (10, 0xf2, false), (87, 0xf3, true)]),
  ([(1, 8)], 0xcc3103c0fc330c3c0f0b03c0, 1, [], [(5, 0xd, false), (39, 0xf, false), (5, 0x31, false), (22, 0x33, false), (25, 0x3f, true), (87, 0xf0, false), (11, 0xf1, true), (38, 0xf3, true), (10, 0x10f, false), (4, 0x13f, true), (4, 0x1f3, true)]),
  ([(1, 9)], 0xc43303c0fc330c3c0f0703c0, 1, [], [(5, 0xd, false), (39, 0xf, false), (5, 0x31, false), (22, 0x33, false), (25, 0x3f, true), (87, 0xf0, false), (11, 0xf1, true), (38, 0xf3, true), (4, 0x10c, false), (4, 0x1c0, false), (10, 0x1f0, true)]),
  ([(2, 4)], 0xcc3303c0fc33083c0e0f03c0, 1, [], [(4, 0xb, false), (38, 0xf, false), (11, 0x1f, false), (5, 0x23, false), (39, 0x33, false), (10, 0x37, false), (87, 0x3f, true), (5, 0xe0, false), (22, 0xf0, false), (25, 0xf3, true), (4, 0xf7, true)]),
  ([(2, 5)], 0xcc3303c0fc230c3c0d0f03c0, 1, [], [(4, 0xb, false), (38, 0xf, false), (5, 0x13, false), (11, 0x2f, false), (39, 0x33, false), (10, 0x37, false), (87, 0x3f, true), (5, 0xd0, false), (22, 0xf0, false), (25, 0xf3, true), (4, 0xf7, true)]),
  ([(2, 6)], 0xcc3303c0bc330c3c0b0f03c0, 1, [], [(5, 0xb, false), (22, 0xf, false), (87, 0x33, false), (11, 0x3b, true), (38, 0x3f, true), (4, 0x7f, true), (4, 0xb0, false), (10, 0xb3, true), (25, 0xf0, false), (39, 0xf3, true), (5, 0xf7, true)]),
  ([(2, 7)], 0xcc3302c0fc330c3c070f03c0, 1, [], [(5, 0xb, false), (22, 0xf, false), (87, 0x33, false), (11, 0x3b, true), (38, 0x3f, true), (4, 0x70, false), (10, 0x73, true), (4, 0xbf, true), (25, 0xf0, false), (39, 0xf3, true), (5, 0xf7, true)]),
  ([(3, 4)], 0xcc3303c0fc3304380f0f03c0, 1, [], [(4, 0x7, false), (38, 0xf, false), (11, 0x1f, false), (5, 0x23, false), (39, 0x33, false), (10, 0x3b, false), (87, 0x3f, true), (5, 0xe0, false), (22, 0xf0, false), (25, 0xf3, true), (4, 0xfb, true)]),
  ([(3, 5)], 0xcc3303c0fc130c340f0f03c0, 1, [], [(4, 0x7, false), (38, 0xf, false), (5, 0x13, false), (11, 0x2f, false), (39, 0x33, false), (10, 0x3b, false), (87, 0x3f, true), (5, 0xd0, false), (22, 0xf0, false), (25, 0xf3, true), (4, 0xfb, true)]),
  ([(3, 6)], 0xcc3303c07c330c2c0f0f03c0, 1, [], [(5, 0x7, false), (22, 0xf, false), (87, 0x33, false), (11, 0x37, true), (38, 0x3f, true), (4, 0x7f, true), (4, 0xb0, false), (10, 0xb3, true), (25, 0xf0, false), (39, 0xf3, true), (5, 0xfb, true)]),
  ([(3, 7)], 0xcc3301c0fc330c1c0f0f03c0, 1, [], [(5, 0x7, false), (22, 0xf, false), (87, 0x33, false), (11, 0x37, true), (38, 0x3f, true), (4, 0x70, false), (10, 0x73, true), (4, 0xbf, true), (25, 0xf0, false), (39, 0xf3, true), (5, 0xfb, true)]),
  ([(4, 8)], 0xcc2303c0fc320c3c0f0f03c0, 1, [], [(87, 0xf, false), (5, 0x23, false), (11, 0x2f, true), (22, 0x33, false), (38, 0x3f, true), (5, 0xe0, false), (39, 0xf0, false), (25, 0xf3, true), (4, 0x13f, true), (10, 0x1f0, false), (4, 0x1f3, true)]),
  ([(4, 9)], 0x8c3303c0fc310c3c0f0f03c0, 1, [], [(87, 0xf, false), (5, 0x23, false), (11, 0x2f, true), (22, 0x33, false), (38, 0x3f, true), (5, 0xe0, false), (39, 0xf0, false), (25, 0xf3, true), (4, 0x10c, false), (10, 0x10f, true), (4, 0x1c0, false)]),
  ([(5, 8)], 0xcc1303c0f8330c3c0f0f03c0, 1, [], [(87, 0xf, false), (5, 0x13, false), (11, 0x1f, true), (22, 0x33, false), (38, 0x3f, true), (5, 0xd0, false), (39, 0xf0, false), (25, 0xf3, true), (4, 0x13f, true), (10, 0x1f0, false), (4, 0x1f3, true)]),
  ([(5, 9)], 0x4c3303c0f4330c3c0f0f03c0, 1, [], [(87, 0xf, false), (5, 0x13, false), (11, 0x1f, true), (22, 0x33, false), (38, 0x3f, true), (5, 0xd0, false), (39, 0xf0, false), (25, 0xf3, true), (4, 0x10c, false), (10, 0x10f, true), (4, 0x1c0, false)])
]

def k17GoodEntries : List (List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool)) :=
[
  ([(0, 9)], 0xc80f03c0f8320c7c1f0f01c0, 1, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false)]),
  ([(1, 9)], 0xc40f03c0f8320c7c1f0703c0, 1, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false)]),
  ([(2, 4)], 0xcc0f03c0f832087c1e0f03c0, 1, [], [(5, 0xb, false), (8, 0xf, false), (5, 0x37, false), (13, 0x3f, true), (1, 0xf7, true), (1, 0x177, true), (1, 0x1b7, true), (1, 0x1e0, false), (10, 0x1f0, false), (4, 0x1f3, true)]),
  ([(2, 5)], 0xcc0f03c0f8220c7c1d0f03c0, 1, [], [(5, 0xb, false), (8, 0xf, false), (5, 0x37, false), (13, 0x3f, true), (1, 0xf7, true), (1, 0x177, true), (1, 0x1b7, true), (1, 0x1d0, false), (10, 0x1f0, false), (4, 0x1f3, true)]),
  ([(2, 6)], 0xcc0f03c0b8320c7c1b0f03c0, 1, [], [(5, 0xb, false), (18, 0xf, false), (8, 0x33, false), (11, 0x3f, true), (3, 0x7f, true), (1, 0x190, false), (1, 0x1a0, false), (3, 0x1b0, false), (5, 0x1b3, true), (9, 0x1f0, false), (1, 0x1f3, true)]),
  ([(2, 7)], 0xcc0f02c0f8320c7c170f03c0, 1, [], [(5, 0xb, false), (18, 0xf, false), (8, 0x33, false), (11, 0x3f, true), (3, 0xbf, true), (1, 0x150, false), (1, 0x160, false), (3, 0x170, false), (5, 0x173, true), (9, 0x1f0, false), (1, 0x1f3, true)]),
  ([(2, 8)], 0xcc0b03c0f8320c7c0f0f03c0, 1, [], [(5, 0xb, false), (18, 0xf, false), (8, 0x33, false), (11, 0x3f, true), (1, 0xd0, false), (1, 0xe0, false), (3, 0xf0, false), (5, 0xf3, true), (3, 0x13f, true), (9, 0x1f0, false), (1, 0x1f3, true)]),
  ([(3, 4)], 0xcc0f03c0f83204781f0f03c0, 1, [], [(5, 0x7, false), (8, 0xf, false), (5, 0x3b, false), (13, 0x3f, true), (1, 0xfb, true), (1, 0x17b, true), (1, 0x1bb, true), (1, 0x1e0, false), (10, 0x1f0, false), (4, 0x1f3, true)]),
  ([(3, 5)], 0xcc0f03c0f8120c741f0f03c0, 1, [], [(5, 0x7, false), (8, 0xf, false), (5, 0x3b, false), (13, 0x3f, true), (1, 0xfb, true), (1, 0x17b, true), (1, 0x1bb, true), (1, 0x1d0, false), (10, 0x1f0, false), (4, 0x1f3, true)]),
  ([(3, 6)], 0xcc0f03c078320c6c1f0f03c0, 1, [], [(5, 0x7, false), (18, 0xf, false), (8, 0x33, false), (11, 0x3f, true), (3, 0x7f, true), (1, 0x190, false), (1, 0x1a0, false), (3, 0x1b0, false), (5, 0x1b3, true), (9, 0x1f0, false), (1, 0x1f3, true)]),
  ([(3, 7)], 0xcc0f01c0f8320c5c1f0f03c0, 1, [], [(5, 0x7, false), (18, 0xf, false), (8, 0x33, false), (11, 0x3f, true), (3, 0xbf, true), (1, 0x150, false), (1, 0x160, false), (3, 0x170, false), (5, 0x173, true), (9, 0x1f0, false), (1, 0x1f3, true)]),
  ([(3, 8)], 0xcc0703c0f8320c3c1f0f03c0, 1, [], [(5, 0x7, false), (18, 0xf, false), (8, 0x33, false), (11, 0x3f, true), (1, 0xd0, false), (1, 0xe0, false), (3, 0xf0, false), (5, 0xf3, true), (3, 0x13f, true), (9, 0x1f0, false), (1, 0x1f3, true)]),
  ([(4, 9)], 0x8c0f03c0f8300c7c1f0f03c0, 1, [], [(2, 0xf, false), (1, 0x1c0, false)]),
  ([(5, 9)], 0x4c0f03c0f0320c7c1f0f03c0, 1, [], [(2, 0xf, false), (1, 0x1c0, false)])
]

def k17BadEntries : List (List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool)) :=
[
  ([], 0xcc0f03c0f8320c7c1f0f03c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 6)], 0xcc0f03c0e8320c7c1f0f0380, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 7)], 0xcc0f0380f8320c7c1f0f0340, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 8)], 0xcc0e03c0f8320c7c1f0f02c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 6)], 0xcc0f03c0d8320c7c1f0e03c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 7)], 0xcc0f0340f8320c7c1f0d03c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 8)], 0xcc0d03c0f8320c7c1f0b03c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 6), (0, 7)], 0xcc0f0380e8320c7c1f0f0300, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 6), (0, 8)], 0xcc0e03c0e8320c7c1f0f0280, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 6), (1, 6)], 0xcc0f03c0c8320c7c1f0e0380, 0, [], [(1, 0xf, false), (1, 0x3f, true), (2, 0x1f3, true)]),
  ([(0, 6), (1, 7)], 0xcc0f0340e8320c7c1f0d0380, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 6), (1, 8)], 0xcc0d03c0e8320c7c1f0b0380, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 7), (0, 8)], 0xcc0e0380f8320c7c1f0f0240, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 7), (1, 6)], 0xcc0f0380d8320c7c1f0e0340, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 7), (1, 7)], 0xcc0f0300f8320c7c1f0d0340, 0, [], [(1, 0xf, false), (1, 0x3f, true), (2, 0x1f3, true)]),
  ([(0, 7), (1, 8)], 0xcc0d0380f8320c7c1f0b0340, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 8), (1, 6)], 0xcc0e03c0d8320c7c1f0e02c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 8), (1, 7)], 0xcc0e0340f8320c7c1f0d02c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(0, 8), (1, 8)], 0xcc0c03c0f8320c7c1f0b02c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (2, 0x1f3, true)]),
  ([(1, 6), (1, 7)], 0xcc0f0340d8320c7c1f0c03c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 6), (1, 8)], 0xcc0d03c0d8320c7c1f0a03c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 7), (1, 8)], 0xcc0d0340f8320c7c1f0903c0, 0, [], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false), (1, 0x1f3, true)])
]

def k14YEntries : List (List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool)) :=
[
  ([(0, 5), (1, 5)], 0x440f03c0f0320e7c1f0743c0, 1, [(0, 9), (4, 9)], [(2, 0xf, false), (1, 0x3f, true), (1, 0x1d0, false)]),
  ([(0, 5), (2, 5)], 0x440f03c0f02a0e7c1d07c3c0, 1, [(0, 9), (4, 9)], [(2, 0xf, false), (1, 0x3f, true), (1, 0x1d0, false)]),
  ([(0, 5), (3, 5)], 0x440f03c0f01a0e741f07c3c0, 1, [(0, 9), (4, 9)], [(2, 0xf, false), (1, 0x3f, true), (1, 0x1d0, false)]),
  ([(1, 5), (2, 5)], 0x440f03c0f0260e7c1d0743e0, 1, [(0, 9), (4, 9)], [(2, 0xb, false), (2, 0xd, false), (8, 0xf, false), (3, 0x19, false), (7, 0x1f, true), (2, 0x51, false), (2, 0x91, false), (2, 0x111, false), (1, 0x1c0, false), (9, 0x1d0, false), (6, 0x1d1, true), (2, 0x1f0, false), (1, 0x1f1, true)]),
  ([(1, 5), (3, 5)], 0x440f03c0f0160e741f0743e0, 1, [(0, 9), (4, 9)], [(2, 0x7, false), (2, 0xd, false), (8, 0xf, false), (3, 0x15, false), (7, 0x1f, true), (2, 0x51, false), (2, 0x91, false), (2, 0x111, false), (1, 0x1c0, false), (9, 0x1d0, false), (6, 0x1d1, true), (2, 0x1f0, false), (1, 0x1f1, true)]),
  ([(2, 5), (3, 5)], 0x440f03c0f00e0e741d07c3e0, 1, [(0, 9), (4, 9)], [(2, 0x7, false), (2, 0xb, false), (8, 0xf, false), (3, 0x13, false), (7, 0x1f, true), (2, 0x51, false), (2, 0x91, false), (2, 0x111, false), (1, 0x1c0, false), (9, 0x1d0, false), (6, 0x1d1, true), (2, 0x1f0, false), (1, 0x1f1, true)])
]

def k16XEntries : List (List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool)) :=
[
  ([(1, 4), (1, 5)], 0xc40f03c0f8320c7c1f0703c0, 1, [(0, 9)], [(1, 0xf, false), (1, 0x3f, true), (1, 0x1f0, false)]),
  ([(1, 4), (1, 6)], 0xc40f03c0d83a0c7c1f0683c0, 1, [(0, 9)], [(1, 0xd, false), (2, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 4), (1, 7)], 0xc40f0340f83a0c7c1f0583c0, 1, [(0, 9)], [(1, 0xd, false), (2, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 4), (1, 8)], 0xc40d03c0f83a0c7c1f0383c0, 1, [(0, 9)], [(1, 0xd, false), (2, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 5), (1, 6)], 0xc40f03c0d8320e7c1f0643c0, 1, [(0, 9)], [(1, 0xd, false), (2, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 5), (1, 7)], 0xc40f0340f8320e7c1f0543c0, 1, [(0, 9)], [(1, 0xd, false), (2, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 5), (1, 8)], 0xc40d03c0f8320e7c1f0343c0, 1, [(0, 9)], [(1, 0xd, false), (2, 0x1f0, false), (1, 0x1f3, true)]),
  ([(1, 6), (1, 7)], 0xc40f0340d83a0e7c1f04c3c0, 1, [(0, 9)], [(1, 0xd, false), (1, 0x31, false), (1, 0x3d, true), (1, 0x1f0, false), (1, 0x1f1, true)]),
  ([(1, 6), (1, 8)], 0xc40d03c0d83a0e7c1f02c3c0, 1, [(0, 9)], [(1, 0xd, false), (1, 0x31, false), (1, 0x3d, true), (1, 0x1f0, false), (1, 0x1f1, true)]),
  ([(1, 7), (1, 8)], 0xc40d0340f83a0e7c1f01c3c0, 1, [(0, 9)], [(1, 0xd, false), (1, 0x31, false), (1, 0x3d, true), (1, 0x1f0, false), (1, 0x1f1, true)])
]

def k16Y1Entries : List (List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool)) :=
[
  ([(0, 6), (1, 6)], 0xc40f03c0c83a0e7c1f06c380, 1, [(0, 9)], [(1, 0xf, false), (1, 0x1b0, false), (1, 0x1f1, true)]),
  ([(0, 6), (2, 6)], 0xc40f03c0a83a0e7c1b07c380, 1, [(0, 9)], [(1, 0xf, false), (1, 0x1b0, false), (1, 0x1f1, true)]),
  ([(0, 6), (3, 6)], 0xc40f03c0683a0e6c1f07c380, 1, [(0, 9)], [(1, 0xf, false), (1, 0x1b0, false), (1, 0x1f1, true)]),
  ([(1, 6), (2, 6)], 0xc40f03c0983a0e7c1b06c3c0, 1, [(0, 9)], [(1, 0xb, false), (1, 0xd, false), (7, 0xf, false), (1, 0xf, true), (6, 0x31, false), (1, 0x39, false), (7, 0x1b0, false), (11, 0x1f0, false), (12, 0x1f1, true)]),
  ([(1, 6), (3, 6)], 0xc40f03c0583a0e6c1f06c3c0, 1, [(0, 9)], [(1, 0x7, false), (1, 0xd, false), (7, 0xf, false), (1, 0xf, true), (6, 0x31, false), (1, 0x35, false), (7, 0x1b0, false), (11, 0x1f0, false), (12, 0x1f1, true)]),
  ([(2, 6), (3, 6)], 0xc40f03c0383a0e6c1b07c3c0, 1, [(0, 9)], [(1, 0x7, false), (1, 0xb, false), (7, 0xf, false), (1, 0xf, true), (6, 0x31, false), (1, 0x33, false), (7, 0x1b0, false), (11, 0x1f0, false), (12, 0x1f1, true)])
]

set_option maxHeartbeats 4000000 in
private lemma singleCerts_ok :
    singleCerts.all (fun e =>
      (e.1 < 31) &&
      (e.2.1 == tmplG ⟨e.1 % 31, Nat.mod_lt _ (by decide)⟩) &&
      (edgeCountNat e.2.1 == 18 + e.2.2.1) &&
      certOk e.2.1 e.2.2.1 [] e.2.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma del1_22_ok :
    del1_22Entries.all (entryOk (tmplG 22)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma del1_25_ok :
    del1_25Entries.all (entryOk (tmplG 25)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma k26_ok :
    k26Entries.all (entryOk (tmplG 26)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma k17Good_ok :
    k17GoodEntries.all (entryOk (tmplG 17)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma k17Bad_ok :
    k17BadEntries.all (entryOk (tmplG 17)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma k14Y_ok :
    k14YEntries.all (entryOk (tmplG 14)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma k16X_ok :
    k16XEntries.all (entryOk (tmplG 16)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma k16Y1_ok :
    k16Y1Entries.all (entryOk (tmplG 16)) = true := by
  decide +kernel

-- Generic lookup helpers for del1 / del2 / pairs
private lemma good10_of_edge_cover (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card) (k : Fin 31) (bFull bDel : ℕ)
    (entries : List (List (ℕ × ℕ) × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × Bool)))
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG k) i.val j.val = true)
    (hcnt : edgeCountNat (tmplG k) ≤ 18 + bDel + 1)
    (hok : entries.all (entryOk (tmplG k)) = true)
    (hfull : entries.any (fun e => e.1 == [] && e.2.2.1 == bFull && e.2.2.2.1 == []) = true)
    (hdel : (List.finRange 10).all (fun i => (List.finRange 10).all (fun j =>
      !(i.val < j.val && gEdge (tmplG k) i.val j.val) ||
      entries.any (fun e => e.1 == [(i.val, j.val)] && e.2.2.1 == bDel && e.2.2.2.1 == []))) = true) :
    Good10 H0 := by
  by_cases hall : ∀ i j : Fin 10, i.val < j.val → gEdge (tmplG k) i.val j.val = true → H0.Adj i j
  · have hEqCard : edgeCountNat (tmplG k) = H0.edgeFinset.card := by
      rw [edgeFinset_card_eq_lt_sum]
      unfold edgeCountNat
      rw [sumFin10_eq]; simp_rw [sumFin10_eq]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i.val < j.val
      · by_cases hg : gEdge (tmplG k) i.val j.val = true
        · simp [hij, hg, hall i j hij hg]
        · have hna : ¬ H0.Adj i j := fun h => hg (hsub i j hij h)
          simp [hij, hg, hna]
      · simp [hij]
    rw [List.any_eq_true] at hfull
    obtain ⟨e, hemem, heeq⟩ := hfull
    simp only [Bool.and_eq_true, beq_iff_eq] at heeq
    have heok : entryOk (tmplG k) e = true := (List.all_eq_true.mp hok) e hemem
    refine good10_of_entry H0 (tmplG k) e hsub ?_ ?_ ?_ heok
    · intro p hp; rw [heeq.1.1] at hp; simp at hp
    · rw [heeq.1.1, heeq.1.2, hEqCard]; simp
    · intro p hp; rw [heeq.2] at hp; simp at hp
  · push Not at hall
    obtain ⟨i, j, hij, hg, hnotadj⟩ := hall
    have h1 := (List.all_eq_true.mp hdel) i (List.mem_finRange i)
    have h2 := (List.all_eq_true.mp h1) j (List.mem_finRange j)
    have htrue : (decide (i.val < j.val) && gEdge (tmplG k) i.val j.val) = true := by simp [hij, hg]
    simp only [htrue, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨e, hemem, ⟨hrem, hbm⟩, hreq⟩ := h2
    have heok : entryOk (tmplG k) e = true := (List.all_eq_true.mp hok) e hemem
    refine good10_of_entry H0 (tmplG k) e hsub ?_ ?_ ?_ heok
    · intro p hp hi hj
      rw [hrem] at hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact hnotadj
    · rw [hrem, hbm]; simp; omega
    · intro p hp; rw [hreq] at hp; simp at hp

private lemma k22_del_cover :
    del1_22Entries.any (fun e => e.1 == [] && e.2.2.1 == 0 && e.2.2.2.1 == []) = true ∧
    (List.finRange 10).all (fun i => (List.finRange 10).all (fun j =>
      !(i.val < j.val && gEdge (tmplG 22) i.val j.val) ||
      del1_22Entries.any (fun e => e.1 == [(i.val, j.val)] && e.2.2.1 == 0 && e.2.2.2.1 == []))) = true := by
  decide +kernel

private lemma k25_del_cover :
    del1_25Entries.any (fun e => e.1 == [] && e.2.2.1 == 0 && e.2.2.2.1 == []) = true ∧
    (List.finRange 10).all (fun i => (List.finRange 10).all (fun j =>
      !(i.val < j.val && gEdge (tmplG 25) i.val j.val) ||
      del1_25Entries.any (fun e => e.1 == [(i.val, j.val)] && e.2.2.1 == 0 && e.2.2.2.1 == []))) = true := by
  decide +kernel

private lemma k26_del_cover :
    k26Entries.any (fun e => e.1 == [] && e.2.2.1 == 0 && e.2.2.2.1 == []) = true ∧
    (List.finRange 10).all (fun i => (List.finRange 10).all (fun j =>
      !(i.val < j.val && gEdge (tmplG 26) i.val j.val) ||
      k26Entries.any (fun e => e.1 == [(i.val, j.val)] && e.2.2.1 == 1 && e.2.2.2.1 == []))) = true := by
  decide +kernel

-- k = 17 handler
def bad6_17 : List (ℕ × ℕ) := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8)]

private lemma k17_good_cover :
    (List.finRange 10).all (fun i => (List.finRange 10).all (fun j =>
      !(i.val < j.val && gEdge (tmplG 17) i.val j.val && !bad6_17.contains (i.val, j.val)) ||
      k17GoodEntries.any (fun e => e.1 == [(i.val, j.val)] && e.2.2.1 == 1 && e.2.2.2.1 == []))) = true := by
  decide +kernel

private lemma k17_bad_cover :
    (List.finRange 64).all (fun m =>
      let rem := (List.finRange 6).filterMap (fun idx =>
        if bit10 m.val idx.val then bad6_17[idx.val]? else none)
      !(rem.length ≤ 2) ||
      k17BadEntries.any (fun e => e.1 == rem && e.2.2.1 == 0 && e.2.2.2.1 == [])) = true := by
  decide +kernel

private lemma k17_cut (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 17) i.val j.val = true) :
    Good10 H0 := by
  have hcnt17 : edgeCountNat (tmplG 17) = 20 := by decide +kernel
  by_cases hgood : ∃ i j : Fin 10, i.val < j.val ∧ gEdge (tmplG 17) i.val j.val = true ∧
      bad6_17.contains (i.val, j.val) = false ∧ ¬ H0.Adj i j
  · obtain ⟨i, j, hij, hg, hnb, hnotadj⟩ := hgood
    have h1 := (List.all_eq_true.mp k17_good_cover) i (List.mem_finRange i)
    have h2 := (List.all_eq_true.mp h1) j (List.mem_finRange j)
    have ht : (decide (i.val < j.val) && gEdge (tmplG 17) i.val j.val && !bad6_17.contains (i.val, j.val)) = true := by
      rw [decide_eq_true hij, hg, hnb]; rfl
    simp only [ht, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨e, hemem, ⟨hrem, hbm⟩, hreq⟩ := h2
    have heok := (List.all_eq_true.mp k17Good_ok) e hemem
    refine good10_of_entry H0 (tmplG 17) e hsub ?_ ?_ ?_ heok
    · intro p hp hi hj; rw [hrem] at hp; simp only [List.mem_singleton] at hp; subst hp; exact hnotadj
    · rw [hrem, hbm]; simp; omega
    · intro p hp; rw [hreq] at hp; simp at hp
  · push Not at hgood
    let p_miss (idx : Fin 6) : Bool :=
      match idx.val with
      | 0 => !decide (H0.Adj 0 6)
      | 1 => !decide (H0.Adj 0 7)
      | 2 => !decide (H0.Adj 0 8)
      | 3 => !decide (H0.Adj 1 6)
      | 4 => !decide (H0.Adj 1 7)
      | _ => !decide (H0.Adj 1 8)
    let mval : ℕ :=
      bval (p_miss 0) + 2 * bval (p_miss 1) + 4 * bval (p_miss 2) +
      8 * bval (p_miss 3) + 16 * bval (p_miss 4) + 32 * bval (p_miss 5)
    have hm_lt : mval < 64 := by
      have h0 := bval_le_one (p_miss 0); have h1 := bval_le_one (p_miss 1); have h2 := bval_le_one (p_miss 2)
      have h3 := bval_le_one (p_miss 3); have h4 := bval_le_one (p_miss 4); have h5 := bval_le_one (p_miss 5)
      unfold mval; omega
    have hbit_m (idx : Fin 6) : bit10 mval idx.val = p_miss idx := by
      have h0 := bval_le_one (p_miss 0); have h1 := bval_le_one (p_miss 1); have h2 := bval_le_one (p_miss 2)
      have h3 := bval_le_one (p_miss 3); have h4 := bval_le_one (p_miss 4); have h5 := bval_le_one (p_miss 5)
      fin_cases idx
      · dsimp only; change bit10 mval 0 = p_miss 0
        rw [
          show mval = 0 + 2 ^ 0 * bval (p_miss 0) + 2 ^ (0 + 1) * (bval (p_miss 1) + 2 * bval (p_miss 2) + 4 * bval (p_miss 3) + 8 * bval (p_miss 4) + 16 * bval (p_miss 5)) by unfold mval; ring,
          bit10_div_mod _ _ _ 0 (by omega) h0, bval_beq_one]
      · dsimp only; change bit10 mval 1 = p_miss 1
        rw [
          show mval = bval (p_miss 0) + 2 ^ 1 * bval (p_miss 1) + 2 ^ (1 + 1) * (bval (p_miss 2) + 2 * bval (p_miss 3) + 4 * bval (p_miss 4) + 8 * bval (p_miss 5)) by unfold mval; ring,
          bit10_div_mod _ _ _ 1 (by omega) h1, bval_beq_one]
      · dsimp only; change bit10 mval 2 = p_miss 2
        rw [
          show mval = (bval (p_miss 0) + 2 * bval (p_miss 1)) + 2 ^ 2 * bval (p_miss 2) + 2 ^ (2 + 1) * (bval (p_miss 3) + 2 * bval (p_miss 4) + 4 * bval (p_miss 5)) by unfold mval; ring,
          bit10_div_mod _ _ _ 2 (by omega) h2, bval_beq_one]
      · dsimp only; change bit10 mval 3 = p_miss 3
        rw [
          show mval = (bval (p_miss 0) + 2 * bval (p_miss 1) + 4 * bval (p_miss 2)) + 2 ^ 3 * bval (p_miss 3) + 2 ^ (3 + 1) * (bval (p_miss 4) + 2 * bval (p_miss 5)) by unfold mval; ring,
          bit10_div_mod _ _ _ 3 (by omega) h3, bval_beq_one]
      · dsimp only; change bit10 mval 4 = p_miss 4
        rw [
          show mval = (bval (p_miss 0) + 2 * bval (p_miss 1) + 4 * bval (p_miss 2) + 8 * bval (p_miss 3)) + 2 ^ 4 * bval (p_miss 4) + 2 ^ (4 + 1) * bval (p_miss 5) by unfold mval; ring,
          bit10_div_mod _ _ _ 4 (by omega) h4, bval_beq_one]
      · dsimp only; change bit10 mval 5 = p_miss 5
        rw [
          show mval = (bval (p_miss 0) + 2 * bval (p_miss 1) + 4 * bval (p_miss 2) + 8 * bval (p_miss 3) + 16 * bval (p_miss 4)) + 2 ^ 5 * bval (p_miss 5) + 2 ^ (5 + 1) * 0 by unfold mval; ring,
          bit10_div_mod _ _ _ 5 (by omega) h5, bval_beq_one]
    let rem := (List.finRange 6).filterMap fun idx =>
      if bit10 mval idx.val then bad6_17[idx.val]? else none
    have hfr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
    have hrem_miss : ∀ p ∈ rem, ∀ (hi : p.1 < 10) (hj : p.2 < 10), ¬ H0.Adj ⟨p.1, hi⟩ ⟨p.2, hj⟩ := by
      intro p hp hi hj
      simp only [rem, List.mem_filterMap, List.mem_finRange, true_and] at hp
      obtain ⟨idx, hidx⟩ := hp
      rw [hbit_m idx] at hidx
      fin_cases idx
      · dsimp only [p_miss, bad6_17] at hidx
        by_cases h : H0.Adj 0 6
        · simp [h] at hidx
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte] at hidx
          change some (0, 6) = some p at hidx
          injection hidx with hpeq
          subst hpeq
          exact h
      · dsimp only [p_miss, bad6_17] at hidx
        by_cases h : H0.Adj 0 7
        · simp [h] at hidx
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte] at hidx
          change some (0, 7) = some p at hidx
          injection hidx with hpeq
          subst hpeq
          exact h
      · dsimp only [p_miss, bad6_17] at hidx
        by_cases h : H0.Adj 0 8
        · simp [h] at hidx
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte] at hidx
          change some (0, 8) = some p at hidx
          injection hidx with hpeq
          subst hpeq
          exact h
      · dsimp only [p_miss, bad6_17] at hidx
        by_cases h : H0.Adj 1 6
        · simp [h] at hidx
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte] at hidx
          change some (1, 6) = some p at hidx
          injection hidx with hpeq
          subst hpeq
          exact h
      · dsimp only [p_miss, bad6_17] at hidx
        by_cases h : H0.Adj 1 7
        · simp [h] at hidx
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte] at hidx
          change some (1, 7) = some p at hidx
          injection hidx with hpeq
          subst hpeq
          exact h
      · dsimp only [p_miss, bad6_17] at hidx
        by_cases h : H0.Adj 1 8
        · simp [h] at hidx
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte] at hidx
          change some (1, 8) = some p at hidx
          injection hidx with hpeq
          subst hpeq
          exact h
    have hlen_eq : rem.length =
        bval (p_miss 0) + bval (p_miss 1) + bval (p_miss 2) +
        bval (p_miss 3) + bval (p_miss 4) + bval (p_miss 5) := by
      have hfm (idx : Fin 6) (x : ℕ × ℕ) (hx : bad6_17[idx.val]? = some x) (L : List (Fin 6)) :
          (List.filterMap (fun i : Fin 6 => if bit10 mval i.val then bad6_17[i.val]? else none) (idx :: L)).length =
            bval (p_miss idx) + (List.filterMap (fun i : Fin 6 => if bit10 mval i.val then bad6_17[i.val]? else none) L).length := by
        simp only [List.filterMap_cons, hbit_m, hx]
        cases p_miss idx <;> simp [bval, Nat.add_comm]
      change (List.filterMap (fun idx : Fin 6 => if bit10 mval idx.val then bad6_17[idx.val]? else none) (List.finRange 6)).length = _
      rw [hfr6, hfm 0 (0, 6) rfl, hfm 1 (0, 7) rfl, hfm 2 (0, 8) rfl,
          hfm 3 (1, 6) rfl, hfm 4 (1, 7) rfl, hfm 5 (1, 8) rfl]
      simp only [List.filterMap_nil, List.length_nil]
      omega
    have h17_edges :
        gEdge (tmplG 17) 0 6 = true ∧ gEdge (tmplG 17) 0 7 = true ∧ gEdge (tmplG 17) 0 8 = true ∧
        gEdge (tmplG 17) 1 6 = true ∧ gEdge (tmplG 17) 1 7 = true ∧ gEdge (tmplG 17) 1 8 = true := by
      decide +kernel
    let S6 : Finset (Fin 10 × Fin 10) := {(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8)}
    have hS6_eval :
        (∑ p ∈ S6, if p.1.val < p.2.val ∧ gEdge (tmplG 17) p.1.val p.2.val = true ∧ ¬ H0.Adj p.1 p.2 then (1 : ℕ) else 0) =
        bval (p_miss 0) + bval (p_miss 1) + bval (p_miss 2) +
        bval (p_miss 3) + bval (p_miss 4) + bval (p_miss 5) := by
      have hm0 : ((0 : Fin 10), (6 : Fin 10)) ∉ ({(0, 7), (0, 8), (1, 6), (1, 7), (1, 8)} : Finset (Fin 10 × Fin 10)) := by decide
      have hm1 : ((0 : Fin 10), (7 : Fin 10)) ∉ ({(0, 8), (1, 6), (1, 7), (1, 8)} : Finset (Fin 10 × Fin 10)) := by decide
      have hm2 : ((0 : Fin 10), (8 : Fin 10)) ∉ ({(1, 6), (1, 7), (1, 8)} : Finset (Fin 10 × Fin 10)) := by decide
      have hm3 : ((1 : Fin 10), (6 : Fin 10)) ∉ ({(1, 7), (1, 8)} : Finset (Fin 10 × Fin 10)) := by decide
      have hm4 : ((1 : Fin 10), (7 : Fin 10)) ∉ ({(1, 8)} : Finset (Fin 10 × Fin 10)) := by decide
      have hterm (a b : Fin 10) (hab : a.val < b.val) (hg : gEdge (tmplG 17) a.val b.val = true) :
          (if a.val < b.val ∧ gEdge (tmplG 17) a.val b.val = true ∧ ¬ H0.Adj a b then (1 : ℕ) else 0) =
          bval (!decide (H0.Adj a b)) := by
        by_cases h : H0.Adj a b <;> simp [hab, hg, h, bval]
      simp only [S6, Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
        Finset.sum_insert hm3, Finset.sum_insert hm4, Finset.sum_singleton]
      rw [hterm 0 6 (by decide) h17_edges.1, hterm 0 7 (by decide) h17_edges.2.1,
          hterm 0 8 (by decide) h17_edges.2.2.1, hterm 1 6 (by decide) h17_edges.2.2.2.1,
          hterm 1 7 (by decide) h17_edges.2.2.2.2.1, hterm 1 8 (by decide) h17_edges.2.2.2.2.2]
      change bval (p_miss 0) + (bval (p_miss 1) + (bval (p_miss 2) + (bval (p_miss 3) + (bval (p_miss 4) + bval (p_miss 5))))) = _
      omega
    have hmiss_sum :
        (∑ i : Fin 10, ∑ j : Fin 10, if i.val < j.val ∧ gEdge (tmplG 17) i.val j.val = true ∧ ¬ H0.Adj i j then (1 : ℕ) else 0) +
        H0.edgeFinset.card = edgeCountNat (tmplG 17) := by
      rw [edgeFinset_card_eq_lt_sum]
      unfold edgeCountNat
      rw [sumFin10_eq]
      simp_rw [sumFin10_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i.val < j.val
      · by_cases ha : H0.Adj i j
        · simp [hij, ha, hsub i j hij ha]
        · by_cases hg : gEdge (tmplG 17) i.val j.val = true <;> simp [hij, ha, hg]
      · simp [hij]
    have hrem_len : rem.length ≤ 2 := by
      have hsum_prod :
          (∑ p ∈ S6, if p.1.val < p.2.val ∧ gEdge (tmplG 17) p.1.val p.2.val = true ∧ ¬ H0.Adj p.1 p.2 then (1 : ℕ) else 0) ≤
          ∑ p ∈ (univ : Finset (Fin 10 × Fin 10)),
            if p.1.val < p.2.val ∧ gEdge (tmplG 17) p.1.val p.2.val = true ∧ ¬ H0.Adj p.1 p.2 then (1 : ℕ) else 0 :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S6)
      have hprod_eq : (∑ p ∈ (univ : Finset (Fin 10 × Fin 10)),
            if p.1.val < p.2.val ∧ gEdge (tmplG 17) p.1.val p.2.val = true ∧ ¬ H0.Adj p.1 p.2 then (1 : ℕ) else 0) =
          ∑ i : Fin 10, ∑ j : Fin 10, if i.val < j.val ∧ gEdge (tmplG 17) i.val j.val = true ∧ ¬ H0.Adj i j then (1 : ℕ) else 0 :=
        Fintype.sum_prod_type _
      omega
    have hcov := (List.all_eq_true.mp k17_bad_cover) ⟨mval, hm_lt⟩ (List.mem_finRange _)
    have hle_t : decide (rem.length ≤ 2) = true := by simp [hrem_len]
    change (!(decide (rem.length ≤ 2)) ||
      k17BadEntries.any (fun e => e.1 == rem && e.2.2.1 == 0 && e.2.2.2.1 == [])) = true at hcov
    rw [hle_t, Bool.not_true, Bool.false_or, List.any_eq_true] at hcov
    obtain ⟨e, hemem, heeq⟩ := hcov
    simp only [Bool.and_eq_true, beq_iff_eq] at heeq
    have heok := (List.all_eq_true.mp k17Bad_ok) e hemem
    have hrem_exact : edgeCountNat (tmplG 17) ≤ H0.edgeFinset.card + rem.length := by
      have hnotS6 : ∀ i j : Fin 10, (i, j) ∉ S6 → bad6_17.contains (i.val, j.val) = false := by
        decide +kernel
      have hzero_out : ∀ p : Fin 10 × Fin 10, p ∉ S6 →
          (if p.1.val < p.2.val ∧ gEdge (tmplG 17) p.1.val p.2.val = true ∧ ¬ H0.Adj p.1 p.2 then (1 : ℕ) else 0) = 0 := by
        intro ⟨i, j⟩ hout
        refine if_neg fun ⟨hij, hg, hna⟩ => hna (hgood i j hij hg (hnotS6 i j hout))
      have hsum_eq :
          (∑ i : Fin 10, ∑ j : Fin 10, if i.val < j.val ∧ gEdge (tmplG 17) i.val j.val = true ∧ ¬ H0.Adj i j then (1 : ℕ) else 0) =
          ∑ p ∈ S6, if p.1.val < p.2.val ∧ gEdge (tmplG 17) p.1.val p.2.val = true ∧ ¬ H0.Adj p.1 p.2 then (1 : ℕ) else 0 := by
        calc (∑ i : Fin 10, ∑ j : Fin 10, if i.val < j.val ∧ gEdge (tmplG 17) i.val j.val = true ∧ ¬ H0.Adj i j then (1 : ℕ) else 0)
            = ∑ p ∈ (univ : Finset (Fin 10 × Fin 10)),
                if p.1.val < p.2.val ∧ gEdge (tmplG 17) p.1.val p.2.val = true ∧ ¬ H0.Adj p.1 p.2 then (1 : ℕ) else 0 :=
              (Fintype.sum_prod_type (fun p : Fin 10 × Fin 10 =>
                if p.1.val < p.2.val ∧ gEdge (tmplG 17) p.1.val p.2.val = true ∧ ¬ H0.Adj p.1 p.2 then (1 : ℕ) else 0)).symm
          _ = _ := (Finset.sum_subset (Finset.subset_univ S6) fun p _ hp => hzero_out p hp).symm
      omega
    refine good10_of_entry H0 (tmplG 17) e hsub ?_ ?_ ?_ heok
    · rw [heeq.1.1]; exact hrem_miss
    · rw [heeq.1.1, heeq.1.2]; omega
    · intro p hp; rw [heeq.2] at hp; simp at hp

/- ### Analytical handlers for k = 14, 15, 16 -/

def popMask (s m : ℕ) : ℕ :=
  sumFin10 fun i => if bit10 s i && bit10 m i then 1 else 0

def edgesInAvoid (g s v : ℕ) : ℕ :=
  sumFin10 fun i => sumFin10 fun j =>
    if i < j && i != v && j != v && bit10 s i && bit10 s j && gEdge g i j then 1 else 0

set_option maxHeartbeats 600000 in
private lemma edgesInAvoid_le (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (g : ℕ) (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge g i.val j.val = true)
    (v : Fin 10) (s : ℕ)
    (hindep : ∀ i j : Fin 10, bit10 s i.val = true → bit10 s j.val = true → ¬ H0.Adj i j)
    (hdel : 2 + H0.degree v ≤ degNat g v.val)
    (hcnt : edgeCountNat g ≤ H0.edgeFinset.card + 3) :
    edgesInAvoid g s v.val ≤ 1 := by
  let missAtV := ∑ u : Fin 10,
    if (u.val < v.val ∧ gEdge g u.val v.val = true ∧ ¬ H0.Adj u v) ∨
       (v.val < u.val ∧ gEdge g v.val u.val = true ∧ ¬ H0.Adj v u) then (1 : ℕ) else 0
  have hdeg_eq : H0.degree v = ∑ u : Fin 10, if H0.Adj u v then (1 : ℕ) else 0 := by
    rw [← H0.card_neighborFinset_eq_degree, H0.neighborFinset_eq_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ => if_congr (H0.adj_comm v u) rfl rfl
  have hmissV_eq : missAtV + H0.degree v = degNat g v.val := by
    rw [hdeg_eq]; unfold degNat; rw [sumFin10_eq]
    simp only [missAtV, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases huv : u.val < v.val
    · have hvu : ¬ v.val < u.val := by omega
      by_cases ha : H0.Adj u v
      · simp [huv, hvu, ha, hsub u v huv ha]
      · by_cases hg : gEdge g u.val v.val = true <;> simp [huv, hvu, ha, hg]
    · by_cases hvu : v.val < u.val
      · by_cases ha : H0.Adj u v
        · simp [huv, hvu, ha, ha.symm, hsub v u hvu ha.symm]
        · have ha' : ¬ H0.Adj v u := fun h => ha h.symm
          by_cases hg : gEdge g v.val u.val = true <;> simp [huv, hvu, ha, ha', hg]
      · have heq : u = v := Fin.ext (by omega); subst heq; simp [H0.irrefl]
  have hmissV_ge2 : 2 ≤ missAtV := by
    have : H0.degree v = H0.degree v := rfl
    omega
  have hmissV_split :
      missAtV = ∑ i : Fin 10, ∑ j : Fin 10,
        if (i = v ∨ j = v) ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j then (1 : ℕ) else 0 := by
    have h1 :
        (∑ u : Fin 10, if u.val < v.val ∧ gEdge g u.val v.val = true ∧ ¬ H0.Adj u v then (1 : ℕ) else 0) +
        (∑ u : Fin 10, if v.val < u.val ∧ gEdge g v.val u.val = true ∧ ¬ H0.Adj v u then (1 : ℕ) else 0) = missAtV := by
      simp only [missAtV, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases huv : u.val < v.val
      · have hvu : ¬ v.val < u.val := by omega
        by_cases h : gEdge g u.val v.val = true ∧ ¬ H0.Adj u v <;> simp [huv, hvu, h]
      · by_cases hvu : v.val < u.val
        · by_cases h : gEdge g v.val u.val = true ∧ ¬ H0.Adj v u <;> simp [huv, hvu, h]
        · have heq : u = v := Fin.ext (by omega); subst heq; simp
    rw [← h1]
    have hA :
        (∑ i : Fin 10, ∑ j : Fin 10,
          if (i = v ∨ j = v) ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j then (1 : ℕ) else 0) =
        (∑ i : Fin 10, ∑ j : Fin 10,
          ((if j = v ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j then (1 : ℕ) else 0) +
           (if i = v ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j then (1 : ℕ) else 0))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i = v <;> by_cases hj : j = v
      · subst hi; subst hj; simp
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    rw [hA]
    simp_rw [Finset.sum_add_distrib]
    have hP1 : (∑ i : Fin 10, ∑ j : Fin 10,
        if j = v ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j then (1 : ℕ) else 0) =
        ∑ i : Fin 10, if i.val < v.val ∧ gEdge g i.val v.val = true ∧ ¬ H0.Adj i v then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single v (fun b _ hne => if_neg fun h => hne h.1) (fun h => absurd (mem_univ v) h)]
      exact if_congr (by simp) rfl rfl
    have hP2 : (∑ i : Fin 10, ∑ j : Fin 10,
        if i = v ∧ i.val < j.val ∧ gEdge g i.val j.val = true ∧ ¬ H0.Adj i j then (1 : ℕ) else 0) =
        ∑ j : Fin 10, if v.val < j.val ∧ gEdge g v.val j.val = true ∧ ¬ H0.Adj v j then (1 : ℕ) else 0 := by
      rw [Finset.sum_eq_single v
        (fun b _ hne => Finset.sum_eq_zero fun j _ => if_neg fun h => hne h.1)
        (fun h => absurd (mem_univ v) h)]
      refine Finset.sum_congr rfl fun j _ => if_congr (by simp) rfl rfl
    rw [hP1, hP2]
  have htot : edgesInAvoid g s v.val + missAtV + H0.edgeFinset.card ≤ edgeCountNat g := by
    rw [hmissV_split, edgeFinset_card_eq_lt_sum]
    unfold edgesInAvoid edgeCountNat
    rw [sumFin10_eq, sumFin10_eq]
    simp_rw [sumFin10_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i.val < j.val
    · by_cases ha : H0.Adj i j
      · have hge := hsub i j hij ha
        have hnot : (decide (i.val < j.val) && (i.val != v.val) && (j.val != v.val) &&
            bit10 s i.val && bit10 s j.val && gEdge g i.val j.val) = false := by
          cases hbi : bit10 s i.val <;> cases hbj : bit10 s j.val
          · simp
          · simp
          · simp
          · exfalso; exact hindep i j hbi hbj ha
        rw [hnot, if_neg Bool.false_ne_true, if_neg (by tauto), if_pos ⟨hij, ha⟩, if_pos (by simp [hij, hge])]
      · by_cases hv : i = v ∨ j = v
        · have hnot : (decide (i.val < j.val) && (i.val != v.val) && (j.val != v.val) &&
              bit10 s i.val && bit10 s j.val && gEdge g i.val j.val) = false := by
            rcases hv with rfl | rfl <;> simp
          by_cases hg : gEdge g i.val j.val = true
          · rw [hnot, if_neg Bool.false_ne_true, if_pos ⟨hv, hij, hg, ha⟩, if_neg (by tauto), if_pos (by simp [hij, hg])]
          · rw [hnot, if_neg Bool.false_ne_true, if_neg (by tauto), if_neg (by tauto), if_neg (by simp [hg])]
        · by_cases hg : gEdge g i.val j.val = true
          · simp [hij, ha, hv, hg]
            split_ifs <;> omega
          · simp [hij, ha, hv, hg]
    · simp [hij]
  omega

private lemma no_two_miss_implies_pop (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (g : ℕ) (m1 m2 : ℕ) (s : ℕ)
    (hindep : ∀ i j : Fin 10, bit10 s i.val = true → bit10 s j.val = true → ¬ H0.Adj i j)
    (hcomplete : ∀ x y : Fin 10, bit10 m1 x.val = true → bit10 m2 y.val = true →
      (x.val < y.val ∧ gEdge g x.val y.val = true) ∨ (y.val < x.val ∧ gEdge g y.val x.val = true))
    (hno2 : ∀ x : Fin 10, bit10 m1 x.val = true →
      (∑ y : Fin 10, if bit10 m2 y.val = true ∧ ¬ H0.Adj x y then (1 : ℕ) else 0) ≤ 1) :
    ¬ (1 ≤ popMask s m1 ∧ 2 ≤ popMask s m2) := by
  rintro ⟨hm1, hm2⟩
  have h1 : 1 ≤ ∑ x : Fin 10, if bit10 s x.val = true ∧ bit10 m1 x.val = true then (1 : ℕ) else 0 := by
    have heq : popMask s m1 = ∑ x : Fin 10, if bit10 s x.val = true ∧ bit10 m1 x.val = true then (1 : ℕ) else 0 := by
      unfold popMask; rw [sumFin10_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases bit10 s x.val <;> cases bit10 m1 x.val <;> rfl
    omega
  have h2 : 2 ≤ ∑ y : Fin 10, if bit10 s y.val = true ∧ bit10 m2 y.val = true then (1 : ℕ) else 0 := by
    have heq : popMask s m2 = ∑ y : Fin 10, if bit10 s y.val = true ∧ bit10 m2 y.val = true then (1 : ℕ) else 0 := by
      unfold popMask; rw [sumFin10_eq]
      refine Finset.sum_congr rfl fun y _ => ?_
      cases bit10 s y.val <;> cases bit10 m2 y.val <;> rfl
    omega
  have hx_ex : ∃ x : Fin 10, bit10 s x.val = true ∧ bit10 m1 x.val = true := by
    by_contra hnone
    push Not at hnone
    have : (∑ x : Fin 10, if bit10 s x.val = true ∧ bit10 m1 x.val = true then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => if_neg fun hx => hnone x hx.1 hx.2
    omega
  obtain ⟨x, hxs, hxm1⟩ := hx_ex
  have hle :
      (∑ y : Fin 10, if bit10 s y.val = true ∧ bit10 m2 y.val = true then (1 : ℕ) else 0) ≤
      (∑ y : Fin 10, if bit10 m2 y.val = true ∧ ¬ H0.Adj x y then (1 : ℕ) else 0) := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : bit10 s y.val = true ∧ bit10 m2 y.val = true
    · have hna : ¬ H0.Adj x y := hindep x y hxs hy.1
      simp [hy.1, hy.2, hna]
    · simp [hy]
  have hbd := hno2 x hxm1
  omega

private lemma exists_two_missing_of_ge2 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (m : ℕ) (v : Fin 10)
    (hge : 2 ≤ ∑ y : Fin 10, if bit10 m y.val = true ∧ ¬ H0.Adj v y then (1 : ℕ) else 0) :
    ∃ a b : Fin 10, a.val < b.val ∧ bit10 m a.val = true ∧ bit10 m b.val = true ∧
      ¬ H0.Adj v a ∧ ¬ H0.Adj v b := by
  let S := univ.filter fun y : Fin 10 => bit10 m y.val = true ∧ ¬ H0.Adj v y
  have hcard : 2 ≤ S.card := by
    rw [show S.card = ∑ y : Fin 10, if bit10 m y.val = true ∧ ¬ H0.Adj v y then (1 : ℕ) else 0 by
      simp only [S, Finset.card_filter]]
    exact hge
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  rcases mem_filter.mp hx with ⟨_, hxm, hxna⟩
  rcases mem_filter.mp hy with ⟨_, hym, hyna⟩
  by_cases hlt : x.val < y.val
  · exact ⟨x, y, hlt, hxm, hym, hxna, hyna⟩
  · have hgt : y.val < x.val := by
      have : x.val ≠ y.val := fun h => hne (Fin.ext h)
      omega
    exact ⟨y, x, hgt, hym, hxm, hyna, hxna⟩

-- Check all 7 analytical mixes by decide +kernel
set_option maxHeartbeats 2000000 in
private lemma k14_no2_check :
    ∀ s : Fin 1024,
      (bit10 s.val 0 && bit10 s.val 9) = false →
      (bit10 s.val 4 && bit10 s.val 9) = false →
      edgesInNat (tmplG 14) s.val ≤ 3 →
      ¬ (1 ≤ popMask s.val 0x00e ∧ 2 ≤ popMask s.val 0x1f0) →
      ¬ (1 ≤ popMask s.val 0x1e0 ∧ 2 ≤ popMask s.val 0x00f) →
      4 + 11 * (cost10 0x1f0 false s.val + cost10 0x1f0 true s.val +
                cost10 0x3f0 false s.val + cost10 0x3f0 true s.val) < 72 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma k14_X_check :
    ∀ s : Fin 1024,
      (bit10 s.val 0 && bit10 s.val 9) = false →
      (bit10 s.val 4 && bit10 s.val 9) = false →
      edgesInNat (tmplG 14) s.val ≤ 3 →
      edgesInAvoid (tmplG 14) s.val 1 ≤ 1 →
      12 + 11 * (cost10 0x1f0 false s.val + cost10 0x3e0 false s.val + 2 * cost10 0x3f2 true s.val) < 72 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma k15_no2_check :
    ∀ s : Fin 1024,
      (bit10 s.val 4 && bit10 s.val 9) = false →
      edgesInNat (tmplG 15) s.val ≤ 3 →
      ¬ (1 ≤ popMask s.val 0x1e0 ∧ 2 ≤ popMask s.val 0x00f) →
      ¬ (1 ≤ popMask s.val 0x003 ∧ 2 ≤ popMask s.val 0x3e0) →
      ¬ (1 ≤ popMask s.val 0x00c ∧ 2 ≤ popMask s.val 0x1f0) →
      6 + 11 * (cost10 0x3f0 true s.val + cost10 0x1e0 false s.val) < 36 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma k15_X_check :
    ∀ s : Fin 1024,
      (bit10 s.val 4 && bit10 s.val 9) = false →
      edgesInNat (tmplG 15) s.val ≤ 3 →
      edgesInAvoid (tmplG 15) s.val 0 ≤ 1 →
      15 + 11 * (cost10 0x1e0 false s.val + cost10 0x1f0 false s.val +
                 cost10 0x1f1 true s.val + cost10 0x3f1 true s.val) < 72 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma k15_Y_check :
    ∀ s : Fin 1024,
      (bit10 s.val 4 && bit10 s.val 9) = false →
      edgesInNat (tmplG 15) s.val ≤ 3 →
      edgesInAvoid (tmplG 15) s.val 5 ≤ 1 →
      10 + 11 * (cost10 0x3c0 false s.val + cost10 0x1d0 false s.val + 2 * cost10 0x3f0 true s.val) < 72 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma k16_no2_check :
    ∀ s : Fin 1024,
      (bit10 s.val 0 && bit10 s.val 9) = false →
      edgesInNat (tmplG 16) s.val ≤ 3 →
      ¬ (1 ≤ popMask s.val 0x00e ∧ 2 ≤ popMask s.val 0x1f0) →
      ¬ (1 ≤ popMask s.val 0x030 ∧ 2 ≤ popMask s.val 0x20e) →
      ¬ (1 ≤ popMask s.val 0x1c0 ∧ 2 ≤ popMask s.val 0x00f) →
      7 + 11 * (cost10 0x1f0 false s.val + cost10 0x3f1 true s.val) < 36 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma k16_Y0_check :
    ∀ s : Fin 1024,
      (bit10 s.val 0 && bit10 s.val 9) = false →
      edgesInNat (tmplG 16) s.val ≤ 3 →
      edgesInAvoid (tmplG 16) s.val 4 ≤ 1 →
      14 + 11 * (cost10 0x1e0 false s.val + cost10 0x3e0 false s.val +
                 cost10 0x3f0 true s.val + cost10 0x3f1 true s.val) < 72 := by
  decide +kernel

private lemma k14Y_pair_cover :
    ∀ a b : Fin 10, a.val < b.val → bit10 0x00f a.val = true → bit10 0x00f b.val = true →
      k14YEntries.any (fun e => e.1 == [(a.val, 5), (b.val, 5)] && e.2.2.1 == 1 && e.2.2.2.1 == [(0, 9), (4, 9)]) = true := by
  decide +kernel

private lemma k16X_pair_cover :
    ∀ a b : Fin 10, a.val < b.val → bit10 0x1f0 a.val = true → bit10 0x1f0 b.val = true →
      k16XEntries.any (fun e => e.1 == [(1, a.val), (1, b.val)] && e.2.2.1 == 1 && e.2.2.2.1 == [(0, 9)]) = true := by
  decide +kernel

private lemma k16Y1_pair_cover :
    ∀ a b : Fin 10, a.val < b.val → bit10 0x00f a.val = true → bit10 0x00f b.val = true →
      k16Y1Entries.any (fun e => e.1 == [(a.val, 6), (b.val, 6)] && e.2.2.1 == 1 && e.2.2.2.1 == [(0, 9)]) = true := by
  decide +kernel

-- Helper to apply an automorphism tau of tmplG k
private lemma apply_tmpl_auto (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (k : Fin 31) (τ : Equiv.Perm (Fin 10))
    (hauto : ∀ i j : Fin 10, gEdge (tmplG k) (τ i).val (τ j).val = gEdge (tmplG k) i.val j.val)
    (hsym : ∀ i j : Fin 10, gEdge (tmplG k) i.val j.val = gEdge (tmplG k) j.val i.val)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG k) i.val j.val = true) :
    let H1 := H0.comap τ.symm
    H1.edgeFinset.card = H0.edgeFinset.card ∧
    (∀ i j : Fin 10, i.val < j.val → H1.Adj i j → gEdge (tmplG k) i.val j.val = true) ∧
    (Good10 H1 → Good10 H0) := by
  intro H1
  have hiso : ∀ i j : Fin 10, H0.Adj i j ↔ H1.Adj (τ i) (τ j) := by
    intro i j; simp [H1]
  have hsub_all : ∀ i j : Fin 10, H0.Adj i j → gEdge (tmplG k) i.val j.val = true := by
    intro i j hadj
    by_cases hij : i.val < j.val
    · exact hsub i j hij hadj
    · have hji : j.val < i.val := by
        have hne : i.val ≠ j.val := fun h => hadj.ne (Fin.ext h)
        omega
      rw [hsym]; exact hsub j i hji hadj.symm
  have hsub1 : ∀ i j : Fin 10, i.val < j.val → H1.Adj i j → gEdge (tmplG k) i.val j.val = true := by
    intro i j _ hadj
    have h0 := hsub_all (τ.symm i) (τ.symm j) hadj
    have h1 := hauto (τ.symm i) (τ.symm j)
    rw [τ.apply_symm_apply, τ.apply_symm_apply] at h1
    rw [h1]; exact h0
  have hcard : H1.edgeFinset.card = H0.edgeFinset.card := by
    have h2 : 2 * H1.edgeFinset.card = 2 * H0.edgeFinset.card := by
      rw [← H1.sum_degrees_eq_twice_card_edges, ← H0.sum_degrees_eq_twice_card_edges]
      rw [← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← H1.card_neighborFinset_eq_degree, ← H0.card_neighborFinset_eq_degree,
        H1.neighborFinset_eq_filter, H0.neighborFinset_eq_filter,
        Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun j _ => if_congr (hiso i j).symm rfl rfl
    omega
  exact ⟨hcard, hsub1, good10_of_iso τ hiso⟩

private lemma k14_X_at1 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 14) i.val j.val = true)
    (h09 : H0.Adj 0 9) (h49 : H0.Adj 4 9)
    (hdel1 : 2 + H0.degree 1 ≤ degNat (tmplG 14) 1) : Good10 H0 := by
  have hcnt : edgeCountNat (tmplG 14) = 21 := by decide +kernel
  have hm1 : mono10 H0 0x1f0 ≤ 1 := by
    have h := mono10_le_monoNat H0 (tmplG 14) hsub 0x1f0
    have hv : monoNat (tmplG 14) 0x1f0 = 1 := by decide +kernel
    omega
  have hm2 : mono10 H0 0x3e0 ≤ 3 := by
    have h := mono10_le_monoNat H0 (tmplG 14) hsub 0x3e0
    have hv : monoNat (tmplG 14) 0x3e0 = 3 := by decide +kernel
    omega
  have hm3 : mono10 H0 0x3f2 ≤ 4 := by
    have h := mono10_le_of_missing_at H0 (tmplG 14) hsub 1 0x3f2 hdel1
    rw [show (1 : Fin 10).val = 1 from rfl] at h
    have hv1 : monoNat (tmplG 14) 0x3f2 = 6 := by decide +kernel
    have hv2 : nonMonoIncNat (tmplG 14) 1 0x3f2 = 0 := by decide +kernel
    omega
  refine ⟨[(1, 0x1f0, false), (1, 0x3e0, false), (2, 0x3f2, true)], fun s hs => ?_⟩
  have hn09 : (bit10 s.val 0 && bit10 s.val 9) = false := by
    cases h0 : bit10 s.val 0 <;> cases h9 : bit10 s.val 9 <;> first | rfl | exact absurd h09 (hs 0 9 h0 h9)
  have hn49 : (bit10 s.val 4 && bit10 s.val 9) = false := by
    cases h4 : bit10 s.val 4 <;> cases h9 : bit10 s.val 9 <;> first | rfl | exact absurd h49 (hs 4 9 h4 h9)
  have hmiss : edgesInNat (tmplG 14) s.val ≤ 3 := by
    have := edgesInNat_le_missing H0 (tmplG 14) hsub s.val hs; omega
  have hav : edgesInAvoid (tmplG 14) s.val 1 ≤ 1 :=
    edgesInAvoid_le H0 (tmplG 14) hsub 1 s.val hs hdel1 (by omega)
  have hchk := k14_X_check s hn09 hn49 hmiss hav
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  omega

private lemma k14_Y_at5 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 14) i.val j.val = true)
    (h09 : H0.Adj 0 9) (h49 : H0.Adj 4 9)
    (hdel5 : 2 ≤ ∑ a : Fin 10, if bit10 0x00f a.val = true ∧ ¬ H0.Adj 5 a then (1 : ℕ) else 0) :
    Good10 H0 := by
  have hcnt : edgeCountNat (tmplG 14) = 21 := by decide +kernel
  obtain ⟨a, b, hab, ham, hbm, hna, hnb⟩ := exists_two_missing_of_ge2 H0 0x00f 5 hdel5
  have hcov := k14Y_pair_cover a b hab ham hbm
  rw [List.any_eq_true] at hcov
  obtain ⟨e, hemem, heeq⟩ := hcov
  simp only [Bool.and_eq_true, beq_iff_eq] at heeq
  have heok := (List.all_eq_true.mp k14Y_ok) e hemem
  refine good10_of_entry H0 (tmplG 14) e hsub ?_ ?_ ?_ heok
  · intro p hp hi hj
    rw [heeq.1.1] at hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact fun h => hna h.symm
    · exact fun h => hnb h.symm
  · rw [heeq.1.1, heeq.1.2]; simp; omega
  · intro p hp
    rw [heeq.2] at hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, by decide, by decide, h09⟩
    · exact ⟨by decide, by decide, by decide, h49⟩

private lemma k14_cut (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 14) i.val j.val = true) :
    Good10 H0 := by
  by_cases h09 : H0.Adj 0 9
  swap
  · refine bipartite_of_mask H0 hE 0x1f0 fun i j hadj => ?_
    have hchk : ∀ a b : Fin 10, a.val < b.val → gEdge (tmplG 14) a.val b.val = true →
        ¬ (a = 0 ∧ b = 9) → bit10 0x1f0 a.val ≠ bit10 0x1f0 b.val := by decide +kernel
    by_cases hij : i.val < j.val
    · refine hchk i j hij (hsub i j hij hadj) ?_
      rintro ⟨rfl, rfl⟩; exact h09 hadj
    · have hji : j.val < i.val := by have := hadj.ne; omega
      refine Ne.symm (hchk j i hji (hsub j i hji hadj.symm) ?_)
      rintro ⟨rfl, rfl⟩; exact h09 hadj.symm
  by_cases h49 : H0.Adj 4 9
  swap
  · refine bipartite_of_mask H0 hE 0x00f fun i j hadj => ?_
    have hchk : ∀ a b : Fin 10, a.val < b.val → gEdge (tmplG 14) a.val b.val = true →
        ¬ (a = 4 ∧ b = 9) → bit10 0x00f a.val ≠ bit10 0x00f b.val := by decide +kernel
    by_cases hij : i.val < j.val
    · refine hchk i j hij (hsub i j hij hadj) ?_
      rintro ⟨rfl, rfl⟩; exact h49 hadj
    · have hji : j.val < i.val := by have := hadj.ne; omega
      refine Ne.symm (hchk j i hji (hsub j i hji hadj.symm) ?_)
      rintro ⟨rfl, rfl⟩; exact h49 hadj.symm
  have hsym14 : ∀ i j : Fin 10, gEdge (tmplG 14) i.val j.val = gEdge (tmplG 14) j.val i.val := by decide +kernel
  by_cases hX : ∃ x : Fin 10, bit10 0x00e x.val = true ∧
      2 ≤ ∑ y : Fin 10, if bit10 0x1f0 y.val = true ∧ ¬ H0.Adj x y then (1 : ℕ) else 0
  · obtain ⟨x, hx, hdelx⟩ := hX
    have hdeg_le : 2 + H0.degree x ≤ degNat (tmplG 14) x.val := by
      have hxb : ∀ y : Fin 10, bit10 0x1f0 y.val = true ↔
          ((y.val < x.val ∧ gEdge (tmplG 14) y.val x.val = true) ∨
           (x.val < y.val ∧ gEdge (tmplG 14) x.val y.val = true)) := by
        clear * - x hx; revert x hx; decide +kernel
      have hdeg_eq : H0.degree x = ∑ y : Fin 10, if H0.Adj x y then (1 : ℕ) else 0 := by
        rw [← H0.card_neighborFinset_eq_degree, H0.neighborFinset_eq_filter, Finset.card_filter]
      have hsum : (∑ y : Fin 10, if bit10 0x1f0 y.val = true ∧ ¬ H0.Adj x y then (1 : ℕ) else 0) +
          H0.degree x = degNat (tmplG 14) x.val := by
        rw [hdeg_eq]; unfold degNat; rw [sumFin10_eq]; simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hb := hxb y
        by_cases ha : H0.Adj x y
        · have hy : bit10 0x1f0 y.val = true := by
            rw [hb]
            by_cases hlt : y.val < x.val
            · exact Or.inl ⟨hlt, hsub y x hlt ha.symm⟩
            · have hgt : x.val < y.val := by have := ha.ne; omega
              exact Or.inr ⟨hgt, hsub x y hgt ha⟩
          have hcond := hb.mp hy
          rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [ha, h1, h2]
        · by_cases hy : bit10 0x1f0 y.val = true
          · rcases hb.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hy, ha, h1, h2]
          · have hnot : ¬ ((y.val < x.val ∧ gEdge (tmplG 14) y.val x.val = true) ∨
                (x.val < y.val ∧ gEdge (tmplG 14) x.val y.val = true)) := fun h => hy (hb.mpr h)
            have hf : ((decide (y.val < x.val) && gEdge (tmplG 14) y.val x.val) ||
                (decide (x.val < y.val) && gEdge (tmplG 14) x.val y.val)) = false := by
              cases hc : ((decide (y.val < x.val) && gEdge (tmplG 14) y.val x.val) ||
                  (decide (x.val < y.val) && gEdge (tmplG 14) x.val y.val))
              · rfl
              · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hnot hc
            rw [if_neg (fun h => hy h.1), if_neg ha, add_zero, hf, if_neg Bool.false_ne_true]
      have : H0.degree x = H0.degree x := rfl
      omega
    have hauto : ∀ i j : Fin 10, gEdge (tmplG 14) (Equiv.swap (1 : Fin 10) x i).val (Equiv.swap (1 : Fin 10) x j).val =
        gEdge (tmplG 14) i.val j.val := by
      clear * - x hx; revert x hx; decide +kernel
    obtain ⟨hcard, hsub1, htrans⟩ := apply_tmpl_auto H0 14 (Equiv.swap 1 x) hauto hsym14 hsub
    have hxne0 : x ≠ 0 := by clear * - x hx; revert x hx; decide +kernel
    have hxne4 : x ≠ 4 := by clear * - x hx; revert x hx; decide +kernel
    have hxne9 : x ≠ 9 := by clear * - x hx; revert x hx; decide +kernel
    have h09' : (H0.comap (Equiv.swap 1 x).symm).Adj 0 9 := by
      simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 10) ≠ 1) hxne0.symm,
        Equiv.swap_apply_of_ne_of_ne (by decide : (9 : Fin 10) ≠ 1) hxne9.symm, h09]
    have h49' : (H0.comap (Equiv.swap 1 x).symm).Adj 4 9 := by
      simp [Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 10) ≠ 1) hxne4.symm,
        Equiv.swap_apply_of_ne_of_ne (by decide : (9 : Fin 10) ≠ 1) hxne9.symm, h49]
    have hdeg1 : (H0.comap (Equiv.swap 1 x).symm).degree 1 = H0.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter,
        Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp (Equiv.swap 1 x)]
      refine Finset.sum_congr rfl fun j _ => by simp
    have hdn : degNat (tmplG 14) x.val = degNat (tmplG 14) 1 := by clear * - x hx; revert x hx; decide +kernel
    exact htrans (k14_X_at1 _ (by omega) hsub1 h09' h49' (by
      change 2 + (H0.comap (Equiv.swap 1 x).symm).degree 1 ≤ degNat (tmplG 14) 1; omega))
  · push Not at hX
    by_cases hY : ∃ y : Fin 10, bit10 0x1e0 y.val = true ∧
        2 ≤ ∑ a : Fin 10, if bit10 0x00f a.val = true ∧ ¬ H0.Adj y a then (1 : ℕ) else 0
    · obtain ⟨y, hy, hdely⟩ := hY
      have hauto : ∀ i j : Fin 10, gEdge (tmplG 14) (Equiv.swap (5 : Fin 10) y i).val (Equiv.swap (5 : Fin 10) y j).val =
          gEdge (tmplG 14) i.val j.val := by
        clear * - y hy; revert y hy; decide +kernel
      obtain ⟨hcard, hsub1, htrans⟩ := apply_tmpl_auto H0 14 (Equiv.swap 5 y) hauto hsym14 hsub
      have hyne0 : y ≠ 0 := by clear * - y hy; revert y hy; decide +kernel
      have hyne4 : y ≠ 4 := by clear * - y hy; revert y hy; decide +kernel
      have hyne9 : y ≠ 9 := by clear * - y hy; revert y hy; decide +kernel
      have h09' : (H0.comap (Equiv.swap 5 y).symm).Adj 0 9 := by
        simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 10) ≠ 5) hyne0.symm,
          Equiv.swap_apply_of_ne_of_ne (by decide : (9 : Fin 10) ≠ 5) hyne9.symm, h09]
      have h49' : (H0.comap (Equiv.swap 5 y).symm).Adj 4 9 := by
        simp [Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 10) ≠ 5) hyne4.symm,
          Equiv.swap_apply_of_ne_of_ne (by decide : (9 : Fin 10) ≠ 5) hyne9.symm, h49]
      have hdel5 : 2 ≤ ∑ a : Fin 10, if bit10 0x00f a.val = true ∧
          ¬ (H0.comap (Equiv.swap 5 y).symm).Adj 5 a then (1 : ℕ) else 0 := by
        have hfix : ∀ a : Fin 10, bit10 0x00f a.val = true → Equiv.swap (5 : Fin 10) y a = a := by
          intro a ha
          have h1 : a ≠ 5 := by clear * - a ha; revert a ha; decide +kernel
          have h2 : a ≠ y := by clear * - a ha y hy; revert a ha y hy; decide +kernel
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
        have hsum_eq :
            (∑ a : Fin 10, if bit10 0x00f a.val = true ∧ ¬ (H0.comap (Equiv.swap 5 y).symm).Adj 5 a then (1 : ℕ) else 0) =
            (∑ a : Fin 10, if bit10 0x00f a.val = true ∧ ¬ H0.Adj y a then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : bit10 0x00f a.val = true
          · simp [ha, hfix a ha]
          · simp [ha]
        omega
      exact htrans (k14_Y_at5 _ (by omega) hsub1 h09' h49' hdel5)
    · push Not at hY
      -- k14_no2
      have hcnt : edgeCountNat (tmplG 14) = 21 := by decide +kernel
      have hm1 : mono10 H0 0x1f0 ≤ 1 := by
        have h := mono10_le_monoNat H0 (tmplG 14) hsub 0x1f0
        have hv : monoNat (tmplG 14) 0x1f0 = 1 := by decide +kernel
        omega
      have hm2 : mono10 H0 0x3f0 ≤ 1 := by
        have h := mono10_le_monoNat H0 (tmplG 14) hsub 0x3f0
        have hv : monoNat (tmplG 14) 0x3f0 = 1 := by decide +kernel
        omega
      refine ⟨[(1, 0x1f0, false), (1, 0x1f0, true), (1, 0x3f0, false), (1, 0x3f0, true)], fun s hs => ?_⟩
      have hn09 : (bit10 s.val 0 && bit10 s.val 9) = false := by
        cases h0 : bit10 s.val 0 <;> cases h9 : bit10 s.val 9 <;> first | rfl | exact absurd h09 (hs 0 9 h0 h9)
      have hn49 : (bit10 s.val 4 && bit10 s.val 9) = false := by
        cases h4 : bit10 s.val 4 <;> cases h9 : bit10 s.val 9 <;> first | rfl | exact absurd h49 (hs 4 9 h4 h9)
      have hmiss : edgesInNat (tmplG 14) s.val ≤ 3 := by
        have := edgesInNat_le_missing H0 (tmplG 14) hsub s.val hs; omega
      have hc1 : ∀ x y : Fin 10, bit10 0x00e x.val = true → bit10 0x1f0 y.val = true →
          (x.val < y.val ∧ gEdge (tmplG 14) x.val y.val = true) ∨
          (y.val < x.val ∧ gEdge (tmplG 14) y.val x.val = true) := by decide +kernel
      have hc2 : ∀ x y : Fin 10, bit10 0x1e0 x.val = true → bit10 0x00f y.val = true →
          (x.val < y.val ∧ gEdge (tmplG 14) x.val y.val = true) ∨
          (y.val < x.val ∧ gEdge (tmplG 14) y.val x.val = true) := by decide +kernel
      have hp1 := no_two_miss_implies_pop H0 (tmplG 14) 0x00e 0x1f0 s.val hs hc1 (fun x hx => by have := hX x hx; omega)
      have hp2 := no_two_miss_implies_pop H0 (tmplG 14) 0x1e0 0x00f s.val hs hc2 (fun y hy => by have := hY y hy; omega)
      have hchk := k14_no2_check s hn09 hn49 hmiss hp1 hp2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
      omega

private lemma k15_X_at0 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 15) i.val j.val = true)
    (h49 : H0.Adj 4 9)
    (hdel0 : 2 + H0.degree 0 ≤ degNat (tmplG 15) 0) : Good10 H0 := by
  have hcnt : edgeCountNat (tmplG 15) = 21 := by decide +kernel
  have hm1 : mono10 H0 0x1e0 ≤ 5 := by
    have h := mono10_le_monoNat H0 (tmplG 15) hsub 0x1e0
    have hv : monoNat (tmplG 15) 0x1e0 = 5 := by decide +kernel
    omega
  have hm2 : mono10 H0 0x1f0 ≤ 2 := by
    have h := mono10_le_monoNat H0 (tmplG 15) hsub 0x1f0
    have hv : monoNat (tmplG 15) 0x1f0 = 2 := by decide +kernel
    omega
  have hm3 : mono10 H0 0x1f1 ≤ 4 := by
    have h := mono10_le_of_missing_at H0 (tmplG 15) hsub 0 0x1f1 hdel0
    rw [show (0 : Fin 10).val = 0 from rfl] at h
    have hv1 : monoNat (tmplG 15) 0x1f1 = 5 := by decide +kernel
    have hv2 : nonMonoIncNat (tmplG 15) 0 0x1f1 = 1 := by decide +kernel
    omega
  have hm4 : mono10 H0 0x3f1 ≤ 4 := by
    have h := mono10_le_of_missing_at H0 (tmplG 15) hsub 0 0x3f1 hdel0
    rw [show (0 : Fin 10).val = 0 from rfl] at h
    have hv1 : monoNat (tmplG 15) 0x3f1 = 6 := by decide +kernel
    have hv2 : nonMonoIncNat (tmplG 15) 0 0x3f1 = 0 := by decide +kernel
    omega
  refine ⟨[(1, 0x1e0, false), (1, 0x1f0, false), (1, 0x1f1, true), (1, 0x3f1, true)], fun s hs => ?_⟩
  have hn49 : (bit10 s.val 4 && bit10 s.val 9) = false := by
    cases h4 : bit10 s.val 4 <;> cases h9 : bit10 s.val 9 <;> first | rfl | exact absurd h49 (hs 4 9 h4 h9)
  have hmiss : edgesInNat (tmplG 15) s.val ≤ 3 := by
    have := edgesInNat_le_missing H0 (tmplG 15) hsub s.val hs; omega
  have hav : edgesInAvoid (tmplG 15) s.val 0 ≤ 1 :=
    edgesInAvoid_le H0 (tmplG 15) hsub 0 s.val hs hdel0 (by omega)
  have hchk := k15_X_check s hn49 hmiss hav
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  omega

private lemma k15_Y_at5 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 15) i.val j.val = true)
    (h49 : H0.Adj 4 9)
    (hdel5 : 2 + H0.degree 5 ≤ degNat (tmplG 15) 5) : Good10 H0 := by
  have hcnt : edgeCountNat (tmplG 15) = 21 := by decide +kernel
  have hm1 : mono10 H0 0x3c0 ≤ 4 := by
    have h := mono10_le_of_missing_at H0 (tmplG 15) hsub 5 0x3c0 hdel5
    rw [show (5 : Fin 10).val = 5 from rfl] at h
    have hv1 : monoNat (tmplG 15) 0x3c0 = 6 := by decide +kernel
    have hv2 : nonMonoIncNat (tmplG 15) 5 0x3c0 = 0 := by decide +kernel
    omega
  have hm2 : mono10 H0 0x1d0 ≤ 4 := by
    have h := mono10_le_of_missing_at H0 (tmplG 15) hsub 5 0x1d0 hdel5
    rw [show (5 : Fin 10).val = 5 from rfl] at h
    have hv1 : monoNat (tmplG 15) 0x1d0 = 6 := by decide +kernel
    have hv2 : nonMonoIncNat (tmplG 15) 5 0x1d0 = 0 := by decide +kernel
    omega
  have hm3 : mono10 H0 0x3f0 ≤ 1 := by
    have h := mono10_le_monoNat H0 (tmplG 15) hsub 0x3f0
    have hv : monoNat (tmplG 15) 0x3f0 = 1 := by decide +kernel
    omega
  refine ⟨[(1, 0x3c0, false), (1, 0x1d0, false), (2, 0x3f0, true)], fun s hs => ?_⟩
  have hn49 : (bit10 s.val 4 && bit10 s.val 9) = false := by
    cases h4 : bit10 s.val 4 <;> cases h9 : bit10 s.val 9 <;> first | rfl | exact absurd h49 (hs 4 9 h4 h9)
  have hmiss : edgesInNat (tmplG 15) s.val ≤ 3 := by
    have := edgesInNat_le_missing H0 (tmplG 15) hsub s.val hs; omega
  have hav : edgesInAvoid (tmplG 15) s.val 5 ≤ 1 :=
    edgesInAvoid_le H0 (tmplG 15) hsub 5 s.val hs hdel5 (by omega)
  have hchk := k15_Y_check s hn49 hmiss hav
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  omega

private def tau15_flip_fn (i : Fin 10) : Fin 10 :=
  match i.val with
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 9
  | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | _ => 4

private lemma tau15_flip_invol : ∀ i : Fin 10, tau15_flip_fn (tau15_flip_fn i) = i := by
  decide +kernel

private def tau15_flip : Equiv.Perm (Fin 10) :=
  ⟨tau15_flip_fn, tau15_flip_fn, tau15_flip_invol, tau15_flip_invol⟩

private lemma k15_deg_of_miss (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 15) i.val j.val = true)
    (x : Fin 10) (m : ℕ)
    (hxb : ∀ y : Fin 10, bit10 m y.val = true ↔
      ((y.val < x.val ∧ gEdge (tmplG 15) y.val x.val = true) ∨
       (x.val < y.val ∧ gEdge (tmplG 15) x.val y.val = true)))
    (hdel : 2 ≤ ∑ y : Fin 10, if bit10 m y.val = true ∧ ¬ H0.Adj x y then (1 : ℕ) else 0) :
    2 + H0.degree x ≤ degNat (tmplG 15) x.val := by
  have hdeg_eq : H0.degree x = ∑ y : Fin 10, if H0.Adj x y then (1 : ℕ) else 0 := by
    rw [← H0.card_neighborFinset_eq_degree, H0.neighborFinset_eq_filter, Finset.card_filter]
  have hsum : (∑ y : Fin 10, if bit10 m y.val = true ∧ ¬ H0.Adj x y then (1 : ℕ) else 0) +
      H0.degree x = degNat (tmplG 15) x.val := by
    rw [hdeg_eq]; unfold degNat; rw [sumFin10_eq]; simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hb := hxb y
    by_cases ha : H0.Adj x y
    · have hy : bit10 m y.val = true := by
        rw [hb]
        by_cases hlt : y.val < x.val
        · exact Or.inl ⟨hlt, hsub y x hlt ha.symm⟩
        · have hgt : x.val < y.val := by have := ha.ne; omega
          exact Or.inr ⟨hgt, hsub x y hgt ha⟩
      rcases hb.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [ha, h1, h2]
    · by_cases hy : bit10 m y.val = true
      · rcases hb.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hy, ha, h1, h2]
      · have hnot : ¬ ((y.val < x.val ∧ gEdge (tmplG 15) y.val x.val = true) ∨
            (x.val < y.val ∧ gEdge (tmplG 15) x.val y.val = true)) := fun h => hy (hb.mpr h)
        have hf : ((decide (y.val < x.val) && gEdge (tmplG 15) y.val x.val) ||
            (decide (x.val < y.val) && gEdge (tmplG 15) x.val y.val)) = false := by
          cases hc : ((decide (y.val < x.val) && gEdge (tmplG 15) y.val x.val) ||
              (decide (x.val < y.val) && gEdge (tmplG 15) x.val y.val))
          · rfl
          · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hnot hc
        rw [if_neg (fun h => hy h.1), if_neg ha, add_zero, hf, if_neg Bool.false_ne_true]
  have : H0.degree x = H0.degree x := rfl
  omega

private lemma k15_cut (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 15) i.val j.val = true) :
    Good10 H0 := by
  by_cases h49 : H0.Adj 4 9
  swap
  · refine bipartite_of_mask H0 hE 0x00f fun i j hadj => ?_
    have hchk : ∀ a b : Fin 10, a.val < b.val → gEdge (tmplG 15) a.val b.val = true →
        ¬ (a = 4 ∧ b = 9) → bit10 0x00f a.val ≠ bit10 0x00f b.val := by decide +kernel
    by_cases hij : i.val < j.val
    · refine hchk i j hij (hsub i j hij hadj) ?_
      rintro ⟨rfl, rfl⟩; exact h49 hadj
    · have hji : j.val < i.val := by have := hadj.ne; omega
      refine Ne.symm (hchk j i hji (hsub j i hji hadj.symm) ?_)
      rintro ⟨rfl, rfl⟩; exact h49 hadj.symm
  have hsym15 : ∀ i j : Fin 10, gEdge (tmplG 15) i.val j.val = gEdge (tmplG 15) j.val i.val := by decide +kernel
  by_cases hX0 : ∃ x : Fin 10, bit10 0x003 x.val = true ∧
      2 ≤ ∑ y : Fin 10, if bit10 0x3e0 y.val = true ∧ ¬ H0.Adj x y then (1 : ℕ) else 0
  · obtain ⟨x, hx, hdelx⟩ := hX0
    have hxb : ∀ y : Fin 10, bit10 0x3e0 y.val = true ↔
        ((y.val < x.val ∧ gEdge (tmplG 15) y.val x.val = true) ∨
         (x.val < y.val ∧ gEdge (tmplG 15) x.val y.val = true)) := by clear * - x hx; revert x hx; decide +kernel
    have hdeg_le := k15_deg_of_miss H0 hsub x 0x3e0 hxb hdelx
    have hauto : ∀ i j : Fin 10, gEdge (tmplG 15) (Equiv.swap (0 : Fin 10) x i).val (Equiv.swap (0 : Fin 10) x j).val =
        gEdge (tmplG 15) i.val j.val := by clear * - x hx; revert x hx; decide +kernel
    obtain ⟨hcard, hsub1, htrans⟩ := apply_tmpl_auto H0 15 (Equiv.swap 0 x) hauto hsym15 hsub
    have hxne4 : x ≠ 4 := by clear * - x hx; revert x hx; decide +kernel
    have hxne9 : x ≠ 9 := by clear * - x hx; revert x hx; decide +kernel
    have h49' : (H0.comap (Equiv.swap 0 x).symm).Adj 4 9 := by
      simp [Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 10) ≠ 0) hxne4.symm,
        Equiv.swap_apply_of_ne_of_ne (by decide : (9 : Fin 10) ≠ 0) hxne9.symm, h49]
    have hdeg0 : (H0.comap (Equiv.swap 0 x).symm).degree 0 = H0.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter,
        Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp (Equiv.swap 0 x)]
      refine Finset.sum_congr rfl fun j _ => by simp
    have hdn : degNat (tmplG 15) x.val = degNat (tmplG 15) 0 := by clear * - x hx; revert x hx; decide +kernel
    exact htrans (k15_X_at0 _ (by omega) hsub1 h49' (by
      change 2 + (H0.comap (Equiv.swap 0 x).symm).degree 0 ≤ degNat (tmplG 15) 0; omega))
  · push Not at hX0
    by_cases hX2 : ∃ x : Fin 10, bit10 0x00c x.val = true ∧
        2 ≤ ∑ y : Fin 10, if bit10 0x1f0 y.val = true ∧ ¬ H0.Adj x y then (1 : ℕ) else 0
    · obtain ⟨x, hx, hdelx⟩ := hX2
      have hxb : ∀ y : Fin 10, bit10 0x1f0 y.val = true ↔
          ((y.val < x.val ∧ gEdge (tmplG 15) y.val x.val = true) ∨
           (x.val < y.val ∧ gEdge (tmplG 15) x.val y.val = true)) := by clear * - x hx; revert x hx; decide +kernel
      have hdeg_le := k15_deg_of_miss H0 hsub x 0x1f0 hxb hdelx
      let τ : Equiv.Perm (Fin 10) := (Equiv.swap 2 x).trans tau15_flip
      have hauto : ∀ i j : Fin 10, gEdge (tmplG 15) (τ i).val (τ j).val = gEdge (tmplG 15) i.val j.val := by
        clear * - x hx; revert x hx; decide +kernel
      obtain ⟨hcard, hsub1, htrans⟩ := apply_tmpl_auto H0 15 τ hauto hsym15 hsub
      have h49' : (H0.comap τ.symm).Adj 4 9 := by
        have h1 : τ.symm 4 = 9 := by clear * - x hx; revert x hx; decide +kernel
        have h2 : τ.symm 9 = 4 := by clear * - x hx; revert x hx; decide +kernel
        change H0.Adj (τ.symm 4) (τ.symm 9)
        rw [h1, h2]; exact h49.symm
      have htau0 : τ.symm 0 = x := by clear * - x hx; revert x hx; decide +kernel
      have hdeg0 : (H0.comap τ.symm).degree 0 = H0.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter,
          Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp τ]
        refine Finset.sum_congr rfl fun j _ => by
          change (if H0.Adj (τ.symm 0) (τ.symm (τ j)) then (1 : ℕ) else 0) = _
          rw [htau0, τ.symm_apply_apply]
      have hdn : degNat (tmplG 15) x.val = degNat (tmplG 15) 0 := by clear * - x hx; revert x hx; decide +kernel
      exact htrans (k15_X_at0 _ (by omega) hsub1 h49' (by
        change 2 + (H0.comap τ.symm).degree 0 ≤ degNat (tmplG 15) 0; omega))
    · push Not at hX2
      by_cases hY : ∃ y : Fin 10, bit10 0x1e0 y.val = true ∧
          2 ≤ ∑ a : Fin 10, if bit10 0x00f a.val = true ∧ ¬ H0.Adj y a then (1 : ℕ) else 0
      · obtain ⟨y, hy, hdely⟩ := hY
        have hyb : ∀ a : Fin 10, bit10 0x00f a.val = true ↔
            ((a.val < y.val ∧ gEdge (tmplG 15) a.val y.val = true) ∨
             (y.val < a.val ∧ gEdge (tmplG 15) y.val a.val = true)) := by clear * - y hy; revert y hy; decide +kernel
        have hdeg_le := k15_deg_of_miss H0 hsub y 0x00f hyb hdely
        have hauto : ∀ i j : Fin 10, gEdge (tmplG 15) (Equiv.swap (5 : Fin 10) y i).val (Equiv.swap (5 : Fin 10) y j).val =
            gEdge (tmplG 15) i.val j.val := by clear * - y hy; revert y hy; decide +kernel
        obtain ⟨hcard, hsub1, htrans⟩ := apply_tmpl_auto H0 15 (Equiv.swap 5 y) hauto hsym15 hsub
        have hyne4 : y ≠ 4 := by clear * - y hy; revert y hy; decide +kernel
        have hyne9 : y ≠ 9 := by clear * - y hy; revert y hy; decide +kernel
        have h49' : (H0.comap (Equiv.swap 5 y).symm).Adj 4 9 := by
          simp [Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 10) ≠ 5) hyne4.symm,
            Equiv.swap_apply_of_ne_of_ne (by decide : (9 : Fin 10) ≠ 5) hyne9.symm, h49]
        have hdeg5 : (H0.comap (Equiv.swap 5 y).symm).degree 5 = H0.degree y := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
            SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter,
            Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp (Equiv.swap 5 y)]
          refine Finset.sum_congr rfl fun j _ => by simp
        have hdn : degNat (tmplG 15) y.val = degNat (tmplG 15) 5 := by clear * - y hy; revert y hy; decide +kernel
        exact htrans (k15_Y_at5 _ (by omega) hsub1 h49' (by
          change 2 + (H0.comap (Equiv.swap 5 y).symm).degree 5 ≤ degNat (tmplG 15) 5; omega))
      · push Not at hY
        -- k15_no2
        have hcnt : edgeCountNat (tmplG 15) = 21 := by decide +kernel
        have hm1 : mono10 H0 0x3f0 ≤ 1 := by
          have h := mono10_le_monoNat H0 (tmplG 15) hsub 0x3f0
          have hv : monoNat (tmplG 15) 0x3f0 = 1 := by decide +kernel
          omega
        have hm2 : mono10 H0 0x1e0 ≤ 5 := by
          have h := mono10_le_monoNat H0 (tmplG 15) hsub 0x1e0
          have hv : monoNat (tmplG 15) 0x1e0 = 5 := by decide +kernel
          omega
        refine ⟨[(1, 0x3f0, true), (1, 0x1e0, false)], fun s hs => ?_⟩
        have hn49 : (bit10 s.val 4 && bit10 s.val 9) = false := by
          cases h4 : bit10 s.val 4 <;> cases h9 : bit10 s.val 9 <;> first | rfl | exact absurd h49 (hs 4 9 h4 h9)
        have hmiss : edgesInNat (tmplG 15) s.val ≤ 3 := by
          have := edgesInNat_le_missing H0 (tmplG 15) hsub s.val hs; omega
        have hc1 : ∀ x y : Fin 10, bit10 0x1e0 x.val = true → bit10 0x00f y.val = true →
            (x.val < y.val ∧ gEdge (tmplG 15) x.val y.val = true) ∨
            (y.val < x.val ∧ gEdge (tmplG 15) y.val x.val = true) := by decide +kernel
        have hc2 : ∀ x y : Fin 10, bit10 0x003 x.val = true → bit10 0x3e0 y.val = true →
            (x.val < y.val ∧ gEdge (tmplG 15) x.val y.val = true) ∨
            (y.val < x.val ∧ gEdge (tmplG 15) y.val x.val = true) := by decide +kernel
        have hc3 : ∀ x y : Fin 10, bit10 0x00c x.val = true → bit10 0x1f0 y.val = true →
            (x.val < y.val ∧ gEdge (tmplG 15) x.val y.val = true) ∨
            (y.val < x.val ∧ gEdge (tmplG 15) y.val x.val = true) := by decide +kernel
        have hp1 := no_two_miss_implies_pop H0 (tmplG 15) 0x1e0 0x00f s.val hs hc1 (fun y hy => by have := hY y hy; omega)
        have hp2 := no_two_miss_implies_pop H0 (tmplG 15) 0x003 0x3e0 s.val hs hc2 (fun x hx => by have := hX0 x hx; omega)
        have hp3 := no_two_miss_implies_pop H0 (tmplG 15) 0x00c 0x1f0 s.val hs hc3 (fun x hx => by have := hX2 x hx; omega)
        have hchk := k15_no2_check s hn49 hmiss hp1 hp2 hp3
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
        omega

private lemma k16_Y0_at4 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 16) i.val j.val = true)
    (h09 : H0.Adj 0 9)
    (hdel4 : 2 + H0.degree 4 ≤ degNat (tmplG 16) 4) : Good10 H0 := by
  have hcnt : edgeCountNat (tmplG 16) = 21 := by decide +kernel
  have hm1 : mono10 H0 0x1e0 ≤ 3 := by
    have h := mono10_le_of_missing_at H0 (tmplG 16) hsub 4 0x1e0 hdel4
    rw [show (4 : Fin 10).val = 4 from rfl] at h
    have hv1 : monoNat (tmplG 16) 0x1e0 = 5 := by decide +kernel
    have hv2 : nonMonoIncNat (tmplG 16) 4 0x1e0 = 0 := by decide +kernel
    omega
  have hm2 : mono10 H0 0x3e0 ≤ 3 := by
    have h := mono10_le_of_missing_at H0 (tmplG 16) hsub 4 0x3e0 hdel4
    rw [show (4 : Fin 10).val = 4 from rfl] at h
    have hv1 : monoNat (tmplG 16) 0x3e0 = 4 := by decide +kernel
    have hv2 : nonMonoIncNat (tmplG 16) 4 0x3e0 = 1 := by decide +kernel
    omega
  have hm3 : mono10 H0 0x3f0 ≤ 2 := by
    have h := mono10_le_monoNat H0 (tmplG 16) hsub 0x3f0
    have hv : monoNat (tmplG 16) 0x3f0 = 2 := by decide +kernel
    omega
  have hm4 : mono10 H0 0x3f1 ≤ 6 := by
    have h := mono10_le_monoNat H0 (tmplG 16) hsub 0x3f1
    have hv : monoNat (tmplG 16) 0x3f1 = 6 := by decide +kernel
    omega
  refine ⟨[(1, 0x1e0, false), (1, 0x3e0, false), (1, 0x3f0, true), (1, 0x3f1, true)], fun s hs => ?_⟩
  have hn09 : (bit10 s.val 0 && bit10 s.val 9) = false := by
    cases h0 : bit10 s.val 0 <;> cases h9 : bit10 s.val 9 <;> first | rfl | exact absurd h09 (hs 0 9 h0 h9)
  have hmiss : edgesInNat (tmplG 16) s.val ≤ 3 := by
    have := edgesInNat_le_missing H0 (tmplG 16) hsub s.val hs; omega
  have hav : edgesInAvoid (tmplG 16) s.val 4 ≤ 1 :=
    edgesInAvoid_le H0 (tmplG 16) hsub 4 s.val hs hdel4 (by omega)
  have hchk := k16_Y0_check s hn09 hmiss hav
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  omega

private lemma k16_X_at1 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 16) i.val j.val = true)
    (h09 : H0.Adj 0 9)
    (hdel1 : 2 ≤ ∑ b : Fin 10, if bit10 0x1f0 b.val = true ∧ ¬ H0.Adj 1 b then (1 : ℕ) else 0) :
    Good10 H0 := by
  have hcnt : edgeCountNat (tmplG 16) = 21 := by decide +kernel
  obtain ⟨a, b, hab, ham, hbm, hna, hnb⟩ := exists_two_missing_of_ge2 H0 0x1f0 1 hdel1
  have hcov := k16X_pair_cover a b hab ham hbm
  rw [List.any_eq_true] at hcov
  obtain ⟨e, hemem, heeq⟩ := hcov
  simp only [Bool.and_eq_true, beq_iff_eq] at heeq
  have heok := (List.all_eq_true.mp k16X_ok) e hemem
  refine good10_of_entry H0 (tmplG 16) e hsub ?_ ?_ ?_ heok
  · intro p hp hi hj
    rw [heeq.1.1] at hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hna
    · exact hnb
  · rw [heeq.1.1, heeq.1.2]; simp; omega
  · intro p hp
    rw [heeq.2] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by decide, by decide, by decide, h09⟩

private lemma k16_Y1_at6 (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 16) i.val j.val = true)
    (h09 : H0.Adj 0 9)
    (hdel6 : 2 ≤ ∑ a : Fin 10, if bit10 0x00f a.val = true ∧ ¬ H0.Adj 6 a then (1 : ℕ) else 0) :
    Good10 H0 := by
  have hcnt : edgeCountNat (tmplG 16) = 21 := by decide +kernel
  obtain ⟨a, b, hab, ham, hbm, hna, hnb⟩ := exists_two_missing_of_ge2 H0 0x00f 6 hdel6
  have hcov := k16Y1_pair_cover a b hab ham hbm
  rw [List.any_eq_true] at hcov
  obtain ⟨e, hemem, heeq⟩ := hcov
  simp only [Bool.and_eq_true, beq_iff_eq] at heeq
  have heok := (List.all_eq_true.mp k16Y1_ok) e hemem
  refine good10_of_entry H0 (tmplG 16) e hsub ?_ ?_ ?_ heok
  · intro p hp hi hj
    rw [heeq.1.1] at hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact fun h => hna h.symm
    · exact fun h => hnb h.symm
  · rw [heeq.1.1, heeq.1.2]; simp; omega
  · intro p hp
    rw [heeq.2] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by decide, by decide, by decide, h09⟩

private lemma k16_cut (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG 16) i.val j.val = true) :
    Good10 H0 := by
  by_cases h09 : H0.Adj 0 9
  swap
  · refine bipartite_of_mask H0 hE 0x1f0 fun i j hadj => ?_
    have hchk : ∀ a b : Fin 10, a.val < b.val → gEdge (tmplG 16) a.val b.val = true →
        ¬ (a = 0 ∧ b = 9) → bit10 0x1f0 a.val ≠ bit10 0x1f0 b.val := by decide +kernel
    by_cases hij : i.val < j.val
    · refine hchk i j hij (hsub i j hij hadj) ?_
      rintro ⟨rfl, rfl⟩; exact h09 hadj
    · have hji : j.val < i.val := by have := hadj.ne; omega
      refine Ne.symm (hchk j i hji (hsub j i hji hadj.symm) ?_)
      rintro ⟨rfl, rfl⟩; exact h09 hadj.symm
  have hsym16 : ∀ i j : Fin 10, gEdge (tmplG 16) i.val j.val = gEdge (tmplG 16) j.val i.val := by decide +kernel
  by_cases hY0 : ∃ y : Fin 10, bit10 0x030 y.val = true ∧
      2 ≤ ∑ a : Fin 10, if bit10 0x20e a.val = true ∧ ¬ H0.Adj y a then (1 : ℕ) else 0
  · obtain ⟨y, hy, hdely⟩ := hY0
    have hyb : ∀ a : Fin 10, bit10 0x20e a.val = true ↔
        ((a.val < y.val ∧ gEdge (tmplG 16) a.val y.val = true) ∨
         (y.val < a.val ∧ gEdge (tmplG 16) y.val a.val = true)) := by clear * - y hy; revert y hy; decide +kernel
    have hdeg_le : 2 + H0.degree y ≤ degNat (tmplG 16) y.val := by
      have hdeg_eq : H0.degree y = ∑ a : Fin 10, if H0.Adj y a then (1 : ℕ) else 0 := by
        rw [← H0.card_neighborFinset_eq_degree, H0.neighborFinset_eq_filter, Finset.card_filter]
      have hsum : (∑ a : Fin 10, if bit10 0x20e a.val = true ∧ ¬ H0.Adj y a then (1 : ℕ) else 0) +
          H0.degree y = degNat (tmplG 16) y.val := by
        rw [hdeg_eq]; unfold degNat; rw [sumFin10_eq]; simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hb := hyb a
        by_cases ha : H0.Adj y a
        · have hm : bit10 0x20e a.val = true := by
            rw [hb]
            by_cases hlt : a.val < y.val
            · exact Or.inl ⟨hlt, hsub a y hlt ha.symm⟩
            · have hgt : y.val < a.val := by have := ha.ne; omega
              exact Or.inr ⟨hgt, hsub y a hgt ha⟩
          rcases hb.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [ha, h1, h2]
        · by_cases hm : bit10 0x20e a.val = true
          · rcases hb.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hm, ha, h1, h2]
          · have hnot : ¬ ((a.val < y.val ∧ gEdge (tmplG 16) a.val y.val = true) ∨
                (y.val < a.val ∧ gEdge (tmplG 16) y.val a.val = true)) := fun h => hm (hb.mpr h)
            have hf : ((decide (a.val < y.val) && gEdge (tmplG 16) a.val y.val) ||
                (decide (y.val < a.val) && gEdge (tmplG 16) y.val a.val)) = false := by
              cases hc : ((decide (a.val < y.val) && gEdge (tmplG 16) a.val y.val) ||
                  (decide (y.val < a.val) && gEdge (tmplG 16) y.val a.val))
              · rfl
              · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hnot hc
            rw [if_neg (fun h => hm h.1), if_neg ha, add_zero, hf, if_neg Bool.false_ne_true]
      have : H0.degree y = H0.degree y := rfl
      omega
    have hauto : ∀ i j : Fin 10, gEdge (tmplG 16) (Equiv.swap (4 : Fin 10) y i).val (Equiv.swap (4 : Fin 10) y j).val =
        gEdge (tmplG 16) i.val j.val := by clear * - y hy; revert y hy; decide +kernel
    obtain ⟨hcard, hsub1, htrans⟩ := apply_tmpl_auto H0 16 (Equiv.swap 4 y) hauto hsym16 hsub
    have hyne0 : y ≠ 0 := by clear * - y hy; revert y hy; decide +kernel
    have hyne9 : y ≠ 9 := by clear * - y hy; revert y hy; decide +kernel
    have h09' : (H0.comap (Equiv.swap 4 y).symm).Adj 0 9 := by
      simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 10) ≠ 4) hyne0.symm,
        Equiv.swap_apply_of_ne_of_ne (by decide : (9 : Fin 10) ≠ 4) hyne9.symm, h09]
    have hdeg4 : (H0.comap (Equiv.swap 4 y).symm).degree 4 = H0.degree y := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter,
        Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp (Equiv.swap 4 y)]
      refine Finset.sum_congr rfl fun j _ => by simp
    have hdn : degNat (tmplG 16) y.val = degNat (tmplG 16) 4 := by clear * - y hy; revert y hy; decide +kernel
    exact htrans (k16_Y0_at4 _ (by omega) hsub1 h09' (by
      change 2 + (H0.comap (Equiv.swap 4 y).symm).degree 4 ≤ degNat (tmplG 16) 4; omega))
  · push Not at hY0
    by_cases hX : ∃ x : Fin 10, bit10 0x00e x.val = true ∧
        2 ≤ ∑ b : Fin 10, if bit10 0x1f0 b.val = true ∧ ¬ H0.Adj x b then (1 : ℕ) else 0
    · obtain ⟨x, hx, hdelx⟩ := hX
      have hauto : ∀ i j : Fin 10, gEdge (tmplG 16) (Equiv.swap (1 : Fin 10) x i).val (Equiv.swap (1 : Fin 10) x j).val =
          gEdge (tmplG 16) i.val j.val := by clear * - x hx; revert x hx; decide +kernel
      obtain ⟨hcard, hsub1, htrans⟩ := apply_tmpl_auto H0 16 (Equiv.swap 1 x) hauto hsym16 hsub
      have hxne0 : x ≠ 0 := by clear * - x hx; revert x hx; decide +kernel
      have hxne9 : x ≠ 9 := by clear * - x hx; revert x hx; decide +kernel
      have h09' : (H0.comap (Equiv.swap 1 x).symm).Adj 0 9 := by
        simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 10) ≠ 1) hxne0.symm,
          Equiv.swap_apply_of_ne_of_ne (by decide : (9 : Fin 10) ≠ 1) hxne9.symm, h09]
      have hdel1 : 2 ≤ ∑ b : Fin 10, if bit10 0x1f0 b.val = true ∧
          ¬ (H0.comap (Equiv.swap 1 x).symm).Adj 1 b then (1 : ℕ) else 0 := by
        have hfix : ∀ b : Fin 10, bit10 0x1f0 b.val = true → Equiv.swap (1 : Fin 10) x b = b := by
          intro b hb
          have h1 : b ≠ 1 := by clear * - b hb; revert b hb; decide +kernel
          have h2 : b ≠ x := by clear * - b hb x hx; revert b hb x hx; decide +kernel
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
        have hsum_eq :
            (∑ b : Fin 10, if bit10 0x1f0 b.val = true ∧ ¬ (H0.comap (Equiv.swap 1 x).symm).Adj 1 b then (1 : ℕ) else 0) =
            (∑ b : Fin 10, if bit10 0x1f0 b.val = true ∧ ¬ H0.Adj x b then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : bit10 0x1f0 b.val = true
          · simp [hb, hfix b hb]
          · simp [hb]
        omega
      exact htrans (k16_X_at1 _ (by omega) hsub1 h09' hdel1)
    · push Not at hX
      by_cases hY1 : ∃ y : Fin 10, bit10 0x1c0 y.val = true ∧
          2 ≤ ∑ a : Fin 10, if bit10 0x00f a.val = true ∧ ¬ H0.Adj y a then (1 : ℕ) else 0
      · obtain ⟨y, hy, hdely⟩ := hY1
        have hauto : ∀ i j : Fin 10, gEdge (tmplG 16) (Equiv.swap (6 : Fin 10) y i).val (Equiv.swap (6 : Fin 10) y j).val =
            gEdge (tmplG 16) i.val j.val := by clear * - y hy; revert y hy; decide +kernel
        obtain ⟨hcard, hsub1, htrans⟩ := apply_tmpl_auto H0 16 (Equiv.swap 6 y) hauto hsym16 hsub
        have hyne0 : y ≠ 0 := by clear * - y hy; revert y hy; decide +kernel
        have hyne9 : y ≠ 9 := by clear * - y hy; revert y hy; decide +kernel
        have h09' : (H0.comap (Equiv.swap 6 y).symm).Adj 0 9 := by
          simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 10) ≠ 6) hyne0.symm,
            Equiv.swap_apply_of_ne_of_ne (by decide : (9 : Fin 10) ≠ 6) hyne9.symm, h09]
        have hdel6 : 2 ≤ ∑ a : Fin 10, if bit10 0x00f a.val = true ∧
            ¬ (H0.comap (Equiv.swap 6 y).symm).Adj 6 a then (1 : ℕ) else 0 := by
          have hfix : ∀ a : Fin 10, bit10 0x00f a.val = true → Equiv.swap (6 : Fin 10) y a = a := by
            intro a ha
            have h1 : a ≠ 6 := by clear * - a ha; revert a ha; decide +kernel
            have h2 : a ≠ y := by clear * - a ha y hy; revert a ha y hy; decide +kernel
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
          have hsum_eq :
              (∑ a : Fin 10, if bit10 0x00f a.val = true ∧ ¬ (H0.comap (Equiv.swap 6 y).symm).Adj 6 a then (1 : ℕ) else 0) =
              (∑ a : Fin 10, if bit10 0x00f a.val = true ∧ ¬ H0.Adj y a then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : bit10 0x00f a.val = true
            · simp [ha, hfix a ha]
            · simp [ha]
          omega
        exact htrans (k16_Y1_at6 _ (by omega) hsub1 h09' hdel6)
      · push Not at hY1
        -- k16_no2
        have hcnt : edgeCountNat (tmplG 16) = 21 := by decide +kernel
        have hm1 : mono10 H0 0x1f0 ≤ 1 := by
          have h := mono10_le_monoNat H0 (tmplG 16) hsub 0x1f0
          have hv : monoNat (tmplG 16) 0x1f0 = 1 := by decide +kernel
          omega
        have hm2 : mono10 H0 0x3f1 ≤ 6 := by
          have h := mono10_le_monoNat H0 (tmplG 16) hsub 0x3f1
          have hv : monoNat (tmplG 16) 0x3f1 = 6 := by decide +kernel
          omega
        refine ⟨[(1, 0x1f0, false), (1, 0x3f1, true)], fun s hs => ?_⟩
        have hn09 : (bit10 s.val 0 && bit10 s.val 9) = false := by
          cases h0 : bit10 s.val 0 <;> cases h9 : bit10 s.val 9 <;> first | rfl | exact absurd h09 (hs 0 9 h0 h9)
        have hmiss : edgesInNat (tmplG 16) s.val ≤ 3 := by
          have := edgesInNat_le_missing H0 (tmplG 16) hsub s.val hs; omega
        have hc1 : ∀ x y : Fin 10, bit10 0x00e x.val = true → bit10 0x1f0 y.val = true →
            (x.val < y.val ∧ gEdge (tmplG 16) x.val y.val = true) ∨
            (y.val < x.val ∧ gEdge (tmplG 16) y.val x.val = true) := by decide +kernel
        have hc2 : ∀ x y : Fin 10, bit10 0x030 x.val = true → bit10 0x20e y.val = true →
            (x.val < y.val ∧ gEdge (tmplG 16) x.val y.val = true) ∨
            (y.val < x.val ∧ gEdge (tmplG 16) y.val x.val = true) := by decide +kernel
        have hc3 : ∀ x y : Fin 10, bit10 0x1c0 x.val = true → bit10 0x00f y.val = true →
            (x.val < y.val ∧ gEdge (tmplG 16) x.val y.val = true) ∨
            (y.val < x.val ∧ gEdge (tmplG 16) y.val x.val = true) := by decide +kernel
        have hp1 := no_two_miss_implies_pop H0 (tmplG 16) 0x00e 0x1f0 s.val hs hc1 (fun x hx => by have := hX x hx; omega)
        have hp2 := no_two_miss_implies_pop H0 (tmplG 16) 0x030 0x20e s.val hs hc2 (fun y hy => by have := hY0 y hy; omega)
        have hp3 := no_two_miss_implies_pop H0 (tmplG 16) 0x1c0 0x00f s.val hs hc3 (fun y hy => by have := hY1 y hy; omega)
        have hchk := k16_no2_check s hn09 hmiss hp1 hp2 hp3
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
        omega

-- Master 10-vertex theorem dispatching all 31 templates
private lemma ten_cut_of_tmpl (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (hE : 18 ≤ H0.edgeFinset.card) (k : Fin 31)
    (hsub : ∀ i j : Fin 10, i.val < j.val → H0.Adj i j → gEdge (tmplG k) i.val j.val = true) :
    Good10 H0 := by
  by_cases hlt18 : edgeCountNat (tmplG k) < 18
  · exfalso
    have hle := edgeFinset_le_edgeCountNat H0 (tmplG k) hsub
    omega
  by_cases hsingle : singleCerts.any (fun e => e.1 == k.val) = true
  · rw [List.any_eq_true] at hsingle
    obtain ⟨e, hemem, hek⟩ := hsingle
    rw [beq_iff_eq] at hek
    have hok := (List.all_eq_true.mp singleCerts_ok) e hemem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨hlt31, hg⟩, hcnt⟩, hcert⟩
    have hkeq : (⟨e.1 % 31, Nat.mod_lt _ (by decide)⟩ : Fin 31) = k :=
      Fin.ext (by dsimp only; rw [hek, Nat.mod_eq_of_lt k.isLt])
    rw [hkeq] at hg
    rw [← hg] at hsub
    exact good10_of_certOk H0 e.2.1 e.2.2.1 [] e.2.2.2 hsub (by omega) (by simp) hcert
  have hrem : k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 14 ∨ k.val = 15 ∨ k.val = 16 ∨
      k.val = 17 ∨ k.val = 22 ∨ k.val = 25 ∨ k.val = 26 := by
    have hall : ∀ c : Fin 31, ¬ (edgeCountNat (tmplG c) < 18) →
        singleCerts.any (fun e => e.1 == c.val) = false →
        c.val = 2 ∨ c.val = 3 ∨ c.val = 4 ∨ c.val = 14 ∨ c.val = 15 ∨ c.val = 16 ∨
        c.val = 17 ∨ c.val = 22 ∨ c.val = 25 ∨ c.val = 26 := by decide +kernel
    exact hall k hlt18 (Bool.eq_false_iff.mpr hsingle)
  have hbip_tmpl (m : ℕ) (hb : ∀ a b : Fin 10, a.val < b.val → gEdge (tmplG k) a.val b.val = true →
      bit10 m a.val ≠ bit10 m b.val) : Good10 H0 := by
    refine bipartite_of_mask H0 hE m fun i j hadj => ?_
    by_cases hij : i.val < j.val
    · exact hb i j hij (hsub i j hij hadj)
    · have hji : j.val < i.val := by have := hadj.ne; omega
      exact Ne.symm (hb j i hji (hsub j i hji hadj.symm))
  rcases hrem with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · have hkeq : k = 2 := Fin.ext hk; subst hkeq
    exact hbip_tmpl 0x007 (by decide +kernel)
  · have hkeq : k = 3 := Fin.ext hk; subst hkeq
    exact hbip_tmpl 0x00f (by decide +kernel)
  · have hkeq : k = 4 := Fin.ext hk; subst hkeq
    exact hbip_tmpl 0x01f (by decide +kernel)
  · have hkeq : k = 14 := Fin.ext hk; subst hkeq
    exact k14_cut H0 hE hsub
  · have hkeq : k = 15 := Fin.ext hk; subst hkeq
    exact k15_cut H0 hE hsub
  · have hkeq : k = 16 := Fin.ext hk; subst hkeq
    exact k16_cut H0 hE hsub
  · have hkeq : k = 17 := Fin.ext hk; subst hkeq
    exact k17_cut H0 hE hsub
  · have hkeq : k = 22 := Fin.ext hk; subst hkeq
    have hcnt22 : edgeCountNat (tmplG 22) = 19 := by decide +kernel
    exact good10_of_edge_cover H0 hE 22 0 0 del1_22Entries hsub (by omega)
      del1_22_ok k22_del_cover.1 k22_del_cover.2
  · have hkeq : k = 25 := Fin.ext hk; subst hkeq
    have hcnt25 : edgeCountNat (tmplG 25) = 19 := by decide +kernel
    exact good10_of_edge_cover H0 hE 25 0 0 del1_25Entries hsub (by omega)
      del1_25_ok k25_del_cover.1 k25_del_cover.2
  · have hkeq : k = 26 := Fin.ext hk; subst hkeq
    have hcnt26 : edgeCountNat (tmplG 26) = 20 := by decide +kernel
    exact good10_of_edge_cover H0 hE 26 0 1 k26Entries hsub (by omega)
      k26_ok k26_del_cover.1 k26_del_cover.2

private lemma ten_cut (H0 : SimpleGraph (Fin 10)) [DecidableRel H0.Adj]
    (tri : H0.CliqueFree 3) (hE : 18 ≤ H0.edgeFinset.card) : Good10 H0 := by
  classical
  obtain ⟨k, σ, hhom⟩ := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2.cover_ten H0 tri
  let H1 : SimpleGraph (Fin 10) := H0.comap σ.symm
  have hiso : ∀ i j : Fin 10, H0.Adj i j ↔ H1.Adj (σ i) (σ j) := fun i j => by simp [H1]
  have hcard : H1.edgeFinset.card = H0.edgeFinset.card := by
    have h2 : 2 * H1.edgeFinset.card = 2 * H0.edgeFinset.card := by
      rw [← H1.sum_degrees_eq_twice_card_edges, ← H0.sum_degrees_eq_twice_card_edges]
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← H1.card_neighborFinset_eq_degree, ← H0.card_neighborFinset_eq_degree,
        H1.neighborFinset_eq_filter, H0.neighborFinset_eq_filter,
        Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun j _ => if_congr (hiso i j).symm rfl rfl
    omega
  have hsub : ∀ i j : Fin 10, i.val < j.val → H1.Adj i j → gEdge (tmplG k) i.val j.val = true := by
    intro i j _ hadj
    rw [gEdge_tmplG_eq_catEdge]
    have h1 := hhom (σ.symm i) (σ.symm j) hadj
    simpa [catEdge, catHex] using h1
  exact good10_of_iso σ hiso (ten_cut_of_tmpl H1 (by omega) k hsub)

/- ### Part 5: Degree-11 theorem -/

theorem degree_eleven (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 22) (deg : G.degree v = 11) :
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 := by
  classical
  let W : Finset (Fin 22) := (insert v (G.neighborFinset v))ᶜ
  let H := G.induce (W : Set (Fin 22))
  by_cases hsmall : H.edgeFinset.card ≤ 17
  · refine ⟨fun i => decide (G.Adj v i), ?_⟩
    have h := Erdos23DegreeCut.neighborhood_loss G tri v
    change (∑ i, ∑ j, if G.Adj i j ∧ decide (G.Adj v i) = decide (G.Adj v j) then (1 : ℕ) else 0) =
      2 * H.edgeFinset.card at h
    dsimp only
    omega
  · have hWcard : W.card = 10 := by
      rw [show W = (insert v (G.neighborFinset v))ᶜ from rfl, Finset.card_compl,
        Fintype.card_fin, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        card_neighborFinset_eq_degree, deg]
    let e : Fin 10 ≃ ↥(W : Finset (Fin 22)) :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe W).trans hWcard)).symm
    let f_emb : Fin 10 ↪ Fin 22 :=
      ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
    let H0 : SimpleGraph (Fin 10) := G.comap fun i : Fin 10 => (e i).val
    have htri0 : H0.CliqueFree 3 :=
      tri.comap (SimpleGraph.Embedding.comap f_emb G).isContained
    have hcard0 : H0.edgeFinset.card = H.edgeFinset.card := by
      let eSet : Fin 10 ≃ ↥(W : Set (Fin 22)) :=
        e.trans ⟨fun x => ⟨x.val, x.property⟩, fun x => ⟨x.val, x.property⟩, fun _ => rfl, fun _ => rfl⟩
      have h2 : 2 * H0.edgeFinset.card = 2 * H.edgeFinset.card := by
        rw [← H0.sum_degrees_eq_twice_card_edges, ← H.sum_degrees_eq_twice_card_edges]
        rw [← Equiv.sum_comp eSet]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← H0.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree,
          H0.neighborFinset_eq_filter, H.neighborFinset_eq_filter,
          Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp eSet]
        rfl
      omega
    have hgood : Good10 H0 := ten_cut H0 htri0 (by omega)
    exact cut_of_good10 G tri v deg e hgood

end Erdos23DegreeEleven

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2.H2 := by
  classical
  intro G maximal _ _ _ _ _ _ _ _ eleven
  obtain ⟨v, deg⟩ := eleven
  exact Erdos23DegreeEleven.degree_eleven G maximal.1 v deg
