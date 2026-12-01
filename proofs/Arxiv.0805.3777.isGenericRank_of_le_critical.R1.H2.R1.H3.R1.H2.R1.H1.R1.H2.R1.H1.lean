import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Marked bilinear normals for square formats of size at least four

We prove `OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1`
via the cyclic character-fiber construction `CriticalLastSlice.TwoPlanes.bipartite_character_batch`:
- Odd `a >= 5` reuses `CriticalLastSlice.TwoPlanes.square_color_detects`.
- `a = 4` uses an explicit 12-edge bipartite graph on `Fin 4 x Fin 4`.
- Even `a = 2 * m >= 6` uses a 6m-edge graph whose balanced flows have constant diagonal `A`,
  step-constant subdiagonal `D`, and explicit `B`/`C` values determined by two parameters, so
  vanishing on any single color fiber forces the entire flow to vanish.
Because the row label of index `0` is `0 : ZMod a`, every marked vector has first coordinate `1 != 0`.
-/

namespace OMA.SquareMarkedH1

open Finset CriticalLastSlice.TwoPlanes

private lemma q23 (k : ℕ) [NeZero k] :
    (ZMod.stdAddChar (0 : ZMod k) : ℂ) = 1 :=
  AddChar.map_zero_eq_one ZMod.stdAddChar

private def q22 (a : ℕ) [NeZero a] : Fin a ≃ ZMod a where
  toFun i := (i.val : ZMod a)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private theorem q21 (a : ℕ) (ha : 4 ≤ a) [NeZero a]
    (edge : Fin a × Fin a → Prop) [DecidablePred edge]
    (hcard : (Finset.univ.filter edge).card = 3 * a)
    (hfiber : ∀ (s : ZMod a) (w : Fin a × Fin a → ℂ),
      (∀ ij, ¬edge ij → w ij = 0) →
      (∀ i, ∑ j, w (i, j) = 0) →
      (∀ j, ∑ i, w (i, j) = 0) →
      (∀ c : ZMod a, (∑ ij : Fin a × Fin a,
        if (ij.1.val : ZMod a) + (ij.2.val : ZMod a) = c then w ij else 0) = 0) →
      (∀ ij, (ij.1.val : ZMod a) + (ij.2.val : ZMod a) = s → w ij = 0) → w = 0) :
    let r := (a - 1) * (a - 1) - 1
    ∃ mark : Fin a ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin a → ℂ,
      (∀ t, x (mark t) ⟨0, by omega⟩ ≠ 0) ∧
      ∀ F : Fin a → Fin a × Fin a → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin a, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  classical
  let r := (a - 1) * (a - 1) - 1
  let P := {ij : Fin a × Fin a // ¬edge ij} ⊕ ZMod a
  have hnonedge : Fintype.card {ij : Fin a × Fin a // ¬edge ij} = a * a - 3 * a := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
    have hs : Fintype.card {ij : Fin a × Fin a // edge ij} = 3 * a := by
      rw [Fintype.card_subtype]
      convert hcard
    rw [hs]
  have hPcard : Fintype.card P = r := by
    rw [Fintype.card_sum, hnonedge, ZMod.card]
    have hmul : (a - 1) * (a - 1) + 2 * a = a * a + 1 := by
      have h1 : a = (a - 1) + 1 := by omega
      calc
        (a - 1) * (a - 1) + 2 * a
            = (a - 1) * (a - 1) + 2 * ((a - 1) + 1) := by nth_rw 3 [h1]
        _ = ((a - 1) + 1) * ((a - 1) + 1) + 1 := by ring
        _ = a * a + 1 := by rw [← h1]
    have h3a : 3 * a ≤ a * a := by nlinarith
    dsimp [r]
    omega
  let ep : P ≃ Fin r := (Fintype.equivFin P).trans (finCongr hPcard)
  let eqv : Fin a ≃ ZMod a := q22 a
  let mark : Fin a ↪ Fin r := (eqv.toEmbedding.trans Function.Embedding.inr).trans ep.toEmbedding
  let afn : Fin a → ZMod a := fun i => (i.val : ZMod a)
  let bfn : Fin a → ZMod a := fun j => (j.val : ZMod a)
  let X : P → Fin a → ℂ :=
    Sum.elim (fun p i => if i = p.val.1 then 1 else 0) (fun t i => ZMod.stdAddChar (t * afn i))
  let Y : P → Fin a → ℂ :=
    Sum.elim (fun p j => if j = p.val.2 then 1 else 0) (fun t j => ZMod.stdAddChar (t * bfn j))
  let x : Fin r → Fin a → ℂ := fun s i => X (ep.symm s) i
  let y : Fin r → Fin a → ℂ := fun s j => Y (ep.symm s) j
  refine ⟨mark, x, y, ?_, ?_⟩
  · intro t
    simp only [x, mark, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Function.Embedding.inr_apply, Equiv.symm_apply_apply, X, Sum.elim_inr, afn, Nat.cast_zero,
      mul_zero, q23, ne_eq, one_ne_zero, not_false_eq_true]
  · intro F prods rows cols total
    let G : ZMod a → Fin a × Fin a → ℂ := fun t ij => F (eqv.symm t) ij
    have hG : G = 0 := by
      apply bipartite_character_batch edge afn bfn hfiber G
      · intro t s
        simpa only [G, x, y, Equiv.symm_apply_apply] using prods (eqv.symm t) (ep s)
      · intro t i
        have h := rows (eqv.symm t) i
        simpa only [G, y, mark, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Function.Embedding.inr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h
      · intro t j
        have h := cols (eqv.symm t) j
        simpa only [G, x, mark, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Function.Embedding.inr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h
      · intro ij
        have h := congrFun total ij
        simp only [Finset.sum_apply, Pi.zero_apply] at h
        dsimp only [G]
        rw [eqv.symm.sum_comp (fun t => F t ij)]
        exact h
    funext t ij
    have ht := congrFun (congrFun hG (eqv t)) ij
    simpa only [G, Equiv.symm_apply_apply, Pi.zero_apply] using ht

-- Case 1: Odd a >= 5
private theorem q20 (a : ℕ) (ha : 4 ≤ a) (hodd : Odd a) :
    let r := (a - 1) * (a - 1) - 1
    ∃ mark : Fin a ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin a → ℂ,
      (∀ t, x (mark t) ⟨0, by omega⟩ ≠ 0) ∧
      ∀ F : Fin a → Fin a × Fin a → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin a, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  classical
  let _ : NeZero a := ⟨by omega⟩
  let eqv : Fin a ≃ ZMod a := q22 a
  have heqv_val (i : Fin a) : eqv i = (i.val : ZMod a) := rfl
  let edgeZ : ZMod a × ZMod a → Prop := fun p => p.2 = p.1 ∨ p.2 = p.1 + 1 ∨ p.2 = p.1 + 2
  let edge : Fin a × Fin a → Prop := fun ij => edgeZ (eqv ij.1, eqv ij.2)
  have hcard : (Finset.univ.filter edge).card = 3 * a := by
    have ha3 : a * (a - 3) + 3 * a = a * a := by
      have : a - 3 + 3 = a := by omega
      calc
        a * (a - 3) + 3 * a = a * ((a - 3) + 3) := by ring
        _ = a * a := by rw [this]
    have hnon : Fintype.card {p : ZMod a × ZMod a // ¬edgeZ p} = a * (a - 3) := by
      have h := square_point_card a (by omega)
      rw [Fintype.card_sum, ZMod.card] at h
      change Fintype.card {p : ZMod a × ZMod a // ¬edgeZ p} + a = a * a - 2 * a at h
      omega
    have hZ : Fintype.card {p : ZMod a × ZMod a // edgeZ p} = 3 * a := by
      have htot := Fintype.card_subtype_compl (p := edgeZ)
      rw [Fintype.card_prod, ZMod.card, hnon] at htot
      have hle : Fintype.card {p : ZMod a × ZMod a // edgeZ p} ≤ a * a := by
        simpa [Fintype.card_prod, ZMod.card] using Fintype.card_subtype_le edgeZ
      omega
    have hE : Fintype.card {ij : Fin a × Fin a // edge ij} =
        Fintype.card {p : ZMod a × ZMod a // edgeZ p} :=
      Fintype.card_congr (Equiv.subtypeEquiv (eqv.prodCongr eqv) fun _ => Iff.rfl)
    rw [← Fintype.card_subtype, hE, hZ]
  refine q21 a ha edge hcard ?_
  intro s w g1 g2 g3 g4 hvan
  let wZ : ZMod a × ZMod a → ℂ := fun p => w (eqv.symm p.1, eqv.symm p.2)
  have hwZ : wZ = 0 := by
    apply square_color_detects (by omega) hodd s wZ
    · intro p hp
      exact g1 (eqv.symm p.1, eqv.symm p.2) (by simpa only [edge, Equiv.apply_symm_apply] using hp)
    · intro i
      have h := g2 (eqv.symm i)
      dsimp only [wZ]
      rw [eqv.symm.sum_comp (fun j => w (eqv.symm i, j))]
      exact h
    · intro j
      have h := g3 (eqv.symm j)
      dsimp only [wZ]
      rw [eqv.symm.sum_comp (fun i => w (i, eqv.symm j))]
      exact h
    · intro c
      have h := g4 c
      rw [← (eqv.symm.prodCongr eqv.symm).sum_comp] at h
      convert h using 2 with p
      rcases p with ⟨p1, p2⟩
      simp only [wZ, Equiv.prodCongr_apply, Prod.map_apply, ← heqv_val, Equiv.apply_symm_apply]
    · intro p hp
      apply hvan (eqv.symm p.1, eqv.symm p.2)
      rw [← heqv_val, ← heqv_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hp
  funext ij
  have h := congrFun hwZ (eqv ij.1, eqv ij.2)
  simpa only [wZ, Equiv.symm_apply_apply, Pi.zero_apply] using h

-- Case 2: a = 4
private def q31 (ij : Fin 4 × Fin 4) : Prop :=
  ij.1.val = 1 ∨ ij.1.val = 3 ∨ ij.2.val = 0 ∨ ij.2.val = 1

private instance : DecidablePred q31 := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem q19 :
    let r := (4 - 1) * (4 - 1) - 1
    ∃ mark : Fin 4 ↪ Fin r, ∃ x : Fin r → Fin 4 → ℂ, ∃ y : Fin r → Fin 4 → ℂ,
      (∀ t, x (mark t) ⟨0, by omega⟩ ≠ 0) ∧
      ∀ F : Fin 4 → Fin 4 × Fin 4 → ℂ,
        (∀ t s, ∑ ij : Fin 4 × Fin 4, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  refine q21 4 (by omega) q31 (by decide) ?_
  intro s w g1 g2 g3 g4 hvan
  have w02 : w (0, 2) = 0 := g1 (0, 2) (by decide)
  have w03 : w (0, 3) = 0 := g1 (0, 3) (by decide)
  have w22 : w (2, 2) = 0 := g1 (2, 2) (by decide)
  have w23 : w (2, 3) = 0 := g1 (2, 3) (by decide)
  have r0 : w (0, 0) + w (0, 1) = 0 := by
    have h := g2 0; simp [Fin.sum_univ_four, w02, w03] at h; exact h
  have r1 : w (1, 0) + w (1, 1) + w (1, 2) + w (1, 3) = 0 := by
    have h := g2 1; simp [Fin.sum_univ_four] at h; linear_combination h
  have r2 : w (2, 0) + w (2, 1) = 0 := by
    have h := g2 2; simp [Fin.sum_univ_four, w22, w23] at h; exact h
  have r3 : w (3, 0) + w (3, 1) + w (3, 2) + w (3, 3) = 0 := by
    have h := g2 3; simp [Fin.sum_univ_four] at h; linear_combination h
  have c0 : w (0, 0) + w (1, 0) + w (2, 0) + w (3, 0) = 0 := by
    have h := g3 0; simp [Fin.sum_univ_four] at h; linear_combination h
  have c1 : w (0, 1) + w (1, 1) + w (2, 1) + w (3, 1) = 0 := by
    have h := g3 1; simp [Fin.sum_univ_four] at h; linear_combination h
  have c2 : w (1, 2) + w (3, 2) = 0 := by
    have h := g3 2; simp [Fin.sum_univ_four, w02, w22] at h; exact h
  have c3 : w (1, 3) + w (3, 3) = 0 := by
    have h := g3 3; simp [Fin.sum_univ_four, w03, w23] at h; exact h
  have k0 : w (0, 0) + w (1, 3) + w (3, 1) = 0 := by
    have h := g4 0
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_four] at h
    repeat (first | rw [if_pos (by decide)] at h | rw [if_neg (by decide)] at h)
    simp only [w22, add_zero, zero_add] at h
    linear_combination h
  have k1 : w (0, 1) + w (1, 0) + w (3, 2) = 0 := by
    have h := g4 1
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_four] at h
    repeat (first | rw [if_pos (by decide)] at h | rw [if_neg (by decide)] at h)
    simp only [w23, add_zero, zero_add] at h
    linear_combination h
  have k2 : w (1, 1) + w (2, 0) + w (3, 3) = 0 := by
    have h := g4 2
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_four] at h
    repeat (first | rw [if_pos (by decide)] at h | rw [if_neg (by decide)] at h)
    simp only [w02, add_zero, zero_add] at h
    linear_combination h
  have k3 : w (1, 2) + w (2, 1) + w (3, 0) = 0 := by
    have h := g4 3
    rw [Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_four] at h
    repeat (first | rw [if_pos (by decide)] at h | rw [if_neg (by decide)] at h)
    simp only [w03, add_zero, zero_add] at h
    linear_combination h
  have h00_20 : w (0, 0) + w (2, 0) = 0 := by
    linear_combination (k0 + k2 - c1 - c3 + r0 + r2) / 2
  have h10_30 : w (1, 0) + w (3, 0) = 0 := by linear_combination c0 - h00_20
  have h11_31 : w (1, 1) + w (3, 1) = 0 := by linear_combination c1 - r0 - r2 + h00_20
  have h11_12 : w (1, 1) + w (1, 2) = 0 := by
    linear_combination (r1 - k0 - k1 + r0 + c2 + h11_31) / 2
  have h10_13 : w (1, 0) + w (1, 3) = 0 := by linear_combination r1 - h11_12
  have hpq : w (1, 1) = 0 ∧ w (1, 0) = 0 := by
    fin_cases s <;> dsimp only at hvan
    · have ha : w (1, 3) = 0 := hvan (1, 3) rfl
      have hb : w (3, 1) = 0 := hvan (3, 1) rfl
      exact ⟨by linear_combination h11_31 - hb, by linear_combination h10_13 - ha⟩
    · have ha : w (1, 0) = 0 := hvan (1, 0) rfl
      have hb : w (3, 2) = 0 := hvan (3, 2) rfl
      exact ⟨by linear_combination h11_12 - c2 + hb, ha⟩
    · have ha : w (1, 1) = 0 := hvan (1, 1) rfl
      have hb : w (3, 3) = 0 := hvan (3, 3) rfl
      exact ⟨ha, by linear_combination h10_13 - c3 + hb⟩
    · have ha : w (1, 2) = 0 := hvan (1, 2) rfl
      have hb : w (3, 0) = 0 := hvan (3, 0) rfl
      exact ⟨by linear_combination h11_12 - ha, by linear_combination h10_30 - hb⟩
  obtain ⟨hp, hq⟩ := hpq
  funext ⟨i, j⟩
  rw [Pi.zero_apply]
  fin_cases i <;> fin_cases j
  · change w (0, 0) = 0; linear_combination k0 - h10_13 + hq - h11_31 + hp
  · change w (0, 1) = 0; linear_combination r0 - (k0 - h10_13 + hq - h11_31 + hp)
  · exact w02
  · exact w03
  · exact hq
  · exact hp
  · change w (1, 2) = 0; linear_combination h11_12 - hp
  · change w (1, 3) = 0; linear_combination h10_13 - hq
  · change w (2, 0) = 0; linear_combination h00_20 - (k0 - h10_13 + hq - h11_31 + hp)
  · change w (2, 1) = 0; linear_combination r2 - (h00_20 - (k0 - h10_13 + hq - h11_31 + hp))
  · exact w22
  · exact w23
  · change w (3, 0) = 0; linear_combination h10_30 - hq
  · change w (3, 1) = 0; linear_combination h11_31 - hp
  · change w (3, 2) = 0; linear_combination c2 - (h11_12 - hp)
  · change w (3, 3) = 0; linear_combination c3 - (h10_13 - hq)

-- Case 3: Even a = 2 * m >= 6, factored into small fast lemmas
private def q8 (m : ℕ) (ij : Fin (2 * m) × Fin (2 * m)) : Prop :=
  (ij.2.val = ij.1.val + 1 ∨ (ij.1.val + 1 = 2 * m ∧ ij.2.val = 0)) ∨
  (ij.1.val ≠ m - 2 ∧ (ij.2.val = ij.1.val + 2 ∨ ij.1.val + 2 = 2 * m + ij.2.val)) ∨
  (1 ≤ ij.1.val ∧ ij.1.val ≤ m ∧ ij.2.val + 1 = ij.1.val) ∨
  (m ≤ ij.1.val ∧ ij.2.val = ij.1.val) ∨
  (ij.1.val = 0 ∧ ij.2.val = 2 * m - 2)

private instance (m : ℕ) : DecidablePred (q8 m) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

private lemma q10 {n x : ℕ} (h1 : n ≤ x) (h2 : x < 2 * n) : x % n = x - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

private lemma q9 {n x c : ℕ} (hx : x < 2 * n) (hc : c < n) :
    x % n = c ↔ x = c ∨ x = n + c := by
  by_cases h : x < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [q10 (by omega) hx]; omega

private lemma q7 (m : ℕ) (q : 3 ≤ m) :
    (Finset.univ.filter (q8 m)).card = 3 * (2 * m) := by
  classical
  let sB : Finset (Fin (2 * m) × Fin (2 * m)) :=
    Finset.univ.image (fun i : Fin (2 * m) => (i, ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩))
  let sC : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (Finset.univ.filter (fun i : Fin (2 * m) => i.val ≠ m - 2)).image
      (fun i : Fin (2 * m) => (i, ⟨(i.val + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩))
  let sD : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (Finset.univ.filter (fun i : Fin (2 * m) => 1 ≤ i.val ∧ i.val ≤ m)).image
      (fun i : Fin (2 * m) => (i, ⟨i.val - 1, by omega⟩))
  let sA : Finset (Fin (2 * m) × Fin (2 * m)) :=
    (Finset.univ.filter (fun i : Fin (2 * m) => m ≤ i.val)).image
      (fun i : Fin (2 * m) => (i, i))
  let sE : Finset (Fin (2 * m) × Fin (2 * m)) :=
    {(⟨0, by omega⟩, ⟨2 * m - 2, by omega⟩)}
  have hB_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sB ↔ j.val = i.val + 1 ∨ (i.val + 1 = 2 * m ∧ j.val = 0) := by
    simp only [sB, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', hi, hj⟩
      have h := (q9 (n := 2 * m) (x := i'.val + 1) (c := j.val) (by omega) j.isLt).mp hj
      omega
    · intro h
      refine ⟨i, rfl, ?_⟩
      exact (q9 (n := 2 * m) (x := i.val + 1) (c := j.val) (by omega) j.isLt).mpr (by omega)
  have hC_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sC ↔ i.val ≠ m - 2 ∧ (j.val = i.val + 2 ∨ i.val + 2 = 2 * m + j.val) := by
    simp only [sC, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', hne, hi, hj⟩
      have h := (q9 (n := 2 * m) (x := i'.val + 2) (c := j.val) (by omega) j.isLt).mp hj
      exact ⟨by omega, by omega⟩
    · rintro ⟨hne, h⟩
      refine ⟨i, hne, rfl, ?_⟩
      exact (q9 (n := 2 * m) (x := i.val + 2) (c := j.val) (by omega) j.isLt).mpr (by omega)
  have hD_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sD ↔ 1 ≤ i.val ∧ i.val ≤ m ∧ j.val + 1 = i.val := by
    simp only [sD, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', ⟨h1, h2⟩, hi, hj⟩; omega
    · rintro ⟨h1, h2, hj⟩; exact ⟨i, ⟨h1, h2⟩, rfl, by omega⟩
  have hA_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sA ↔ m ≤ i.val ∧ j.val = i.val := by
    simp only [sA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨i', h1, hi, hj⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h1, hj⟩; exact ⟨i, h1, rfl, hj.symm⟩
  have hE_iff (i j : Fin (2 * m)) :
      (i, j) ∈ sE ↔ i.val = 0 ∧ j.val = 2 * m - 2 := by
    simp only [sE, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  have hunion : Finset.univ.filter (q8 m) = sB ∪ sC ∪ sD ∪ sA ∪ sE := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q8, Finset.mem_union,
      hB_iff, hC_iff, hD_iff, hA_iff, hE_iff]
    tauto
  have dBC : Disjoint sB sC := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hB_iff] at h1; rw [hC_iff] at h2; omega
  have dBCD : Disjoint (sB ∪ sC) sD := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hD_iff] at h2
    rcases Finset.mem_union.mp h1 with hB | hC
    · rw [hB_iff] at hB; omega
    · rw [hC_iff] at hC; omega
  have dBCDA : Disjoint (sB ∪ sC ∪ sD) sA := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hA_iff] at h2
    rcases Finset.mem_union.mp h1 with hBC | hD
    · rcases Finset.mem_union.mp hBC with hB | hC
      · rw [hB_iff] at hB; omega
      · rw [hC_iff] at hC; omega
    · rw [hD_iff] at hD; omega
  have dBCDAE : Disjoint (sB ∪ sC ∪ sD ∪ sA) sE := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    rw [hE_iff] at h2
    rcases Finset.mem_union.mp h1 with hBCD | hA
    · rcases Finset.mem_union.mp hBCD with hBC | hD
      · rcases Finset.mem_union.mp hBC with hB | hC
        · rw [hB_iff] at hB; omega
        · rw [hC_iff] at hC; omega
      · rw [hD_iff] at hD; omega
    · rw [hA_iff] at hA; omega
  have cB : sB.card = 2 * m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]; simp
  have cC : sC.card = 2 * m - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    have heq : Finset.univ.filter (fun i : Fin (2 * m) => i.val ≠ m - 2) =
        Finset.univ.erase ⟨m - 2, by omega⟩ := by ext i; simp [Fin.ext_iff]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have cD : sD.card = m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    let f : Fin m → Fin (2 * m) := fun k => ⟨k.val + 1, by omega⟩
    have hf : Function.Injective f := fun x y h => by
      ext; have := congrArg Fin.val h; dsimp [f] at this; omega
    have heq : Finset.univ.filter (fun i : Fin (2 * m) => 1 ≤ i.val ∧ i.val ≤ m) =
        Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff, f]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨⟨i.val - 1, by omega⟩, by dsimp; omega⟩
      · rintro ⟨k, hk⟩; omega
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have cA : sA.card = m := by
    rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    let f : Fin m → Fin (2 * m) := fun k => ⟨k.val + m, by omega⟩
    have hf : Function.Injective f := fun x y h => by
      ext; have := congrArg Fin.val h; dsimp [f] at this; omega
    have heq : Finset.univ.filter (fun i : Fin (2 * m) => m ≤ i.val) = Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff, f]
      constructor
      · intro h1; exact ⟨⟨i.val - m, by omega⟩, by dsimp; omega⟩
      · rintro ⟨k, hk⟩; omega
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have cE : sE.card = 1 := Finset.card_singleton _
  rw [hunion, Finset.card_union_of_disjoint dBCDAE, Finset.card_union_of_disjoint dBCDA,
    Finset.card_union_of_disjoint dBCD, Finset.card_union_of_disjoint dBC, cB, cC, cD, cA, cE]
  omega

private lemma q11 {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℂ)
    (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g1 : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    ∑ x, f x = f a + f b + f c := by
  have hsub : ∀ x ∈ Finset.univ, x ∉ ({a, b, c} : Finset I) → f x = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact g1 x hx.1 hx.2.1 hx.2.2
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) hsub]
  simp [Finset.sum_insert, hab, hac, hbc, add_assoc]

private lemma q12 {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℂ)
    (a b : I) (hab : a ≠ b)
    (g1 : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x, f x = f a + f b := by
  have hsub : ∀ x ∈ Finset.univ, x ∉ ({a, b} : Finset I) → f x = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact g1 x hx.1 hx.2
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}) hsub]
  simp [Finset.sum_insert, hab]

private lemma q13 {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℂ)
    (a b c d : I) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (g1 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → f x = 0) :
    ∑ x, f x = f a + f b + f c + f d := by
  have hsub : ∀ x ∈ Finset.univ, x ∉ ({a, b, c, d} : Finset I) → f x = 0 := by
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact g1 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c, d}) hsub]
  simp [Finset.sum_insert, hab, hac, had, hbc, hbd, hcd, add_assoc]

private def q5 (m : ℕ) (q : 3 ≤ m) (k : ℕ) : Fin (2 * m) :=
  ⟨k % (2 * m), Nat.mod_lt _ (by omega)⟩

private lemma q4 {m : ℕ} (q : 3 ≤ m) {k : ℕ} (hk : k < 2 * m) :
    (q5 m q k).val = k := Nat.mod_eq_of_lt hk

private lemma q3 {m : ℕ} (q : 3 ≤ m) {k : ℕ} (h1 : 2 * m ≤ k) (h2 : k < 4 * m) :
    (q5 m q k).val = k - 2 * m := q10 h1 (by omega)

private lemma q1 {m : ℕ} (q : 3 ≤ m) (k : ℕ) (hk : k < 4 * m) :
    (k < 2 * m ∧ (q5 m q k).val = k) ∨ (2 * m ≤ k ∧ (q5 m q k).val = k - 2 * m) := by
  by_cases h : k < 2 * m
  · exact Or.inl ⟨h, q4 q h⟩
  · exact Or.inr ⟨by omega, q3 q (by omega) hk⟩

private lemma q2 {m : ℕ} (q : 3 ≤ m) {x y : ℕ} (h : x = y + 2 * m) :
    q5 m q x = q5 m q y := by
  ext; simp [q5, h]

private lemma q6 {m : ℕ} (q : 3 ≤ m) (i j : Fin (2 * m)) (c : ℕ) (hc : c < 2 * m) :
    ((i.val : ZMod (2 * m)) + (j.val : ZMod (2 * m)) = (c : ZMod (2 * m))) ↔
      i.val + j.val = c ∨ i.val + j.val = 2 * m + c := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc]
  exact q9 (by omega) hc

private def q26 (m : ℕ) (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (q5 m q k, q5 m q (k + 1))

private def q27 (m : ℕ) (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (q5 m q k, q5 m q (k + 2))

private def q28 (m : ℕ) (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (q5 m q k, q5 m q (k - 1))

private def q29 (m : ℕ) (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) : ℂ :=
  w (q5 m q k, q5 m q k)

private def q30 (m : ℕ) (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) : ℂ :=
  w (q5 m q 0, q5 m q (2 * m - 2))

private lemma q24 {m : ℕ} (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) :
    q26 m q w (k + 2 * m) = q26 m q w k := by
  simp only [q26, q5, Nat.add_mod_right, show k + 2 * m + 1 = (k + 1) + 2 * m by omega]

private lemma q25 {m : ℕ} (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ) (k : ℕ) :
    q27 m q w (k + 2 * m) = q27 m q w k := by
  simp only [q27, q5, Nat.add_mod_right, show k + 2 * m + 2 = (k + 2) + 2 * m by omega]

-- Part 3a: Row equations
private lemma q14 {m : ℕ} (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (g1 : ∀ ij, ¬q8 m ij → w ij = 0)
    (g2 : ∀ i, ∑ j, w (i, j) = 0) :
    (q26 m q w 0 + q27 m q w 0 + q30 m q w = 0) ∧
    (∀ i, 1 ≤ i → i ≤ m - 1 → i ≠ m - 2 → q28 m q w i + q26 m q w i + q27 m q w i = 0) ∧
    (q28 m q w (m - 2) + q26 m q w (m - 2) = 0) ∧
    (q29 m q w m + q28 m q w m + q26 m q w m + q27 m q w m = 0) ∧
    (∀ i, m + 1 ≤ i → i ≤ 2 * m - 1 → q29 m q w i + q26 m q w i + q27 m q w i = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := g2 (q5 m q 0)
    have hs := q11 (fun j => w (q5 m q 0, j))
      (q5 m q 1) (q5 m q 2) (q5 m q (2 * m - 2))
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (fun j h1 h2 h3 => g1 (q5 m q 0, j) (by
        have h1' : j.val ≠ 1 := fun e => h1 (Fin.ext (by rw [e, q4 q (by omega)]))
        have h2' : j.val ≠ 2 := fun e => h2 (Fin.ext (by rw [e, q4 q (by omega)]))
        have h3' : j.val ≠ 2 * m - 2 := fun e => h3 (Fin.ext (by rw [e, q4 q (by omega)]))
        simp only [q8, q4 q (show 0 < 2 * m by omega)]; omega))
    rw [hs] at h; exact h
  · intro i h1 h2 hne
    have h := g2 (q5 m q i)
    have hs := q11 (fun j => w (q5 m q i, j))
      (q5 m q (i - 1)) (q5 m q (i + 1)) (q5 m q (i + 2))
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (fun j ha hb hc => g1 (q5 m q i, j) (by
        have ha' : j.val ≠ i - 1 := fun e => ha (Fin.ext (by rw [e, q4 q (by omega)]))
        have hb' : j.val ≠ i + 1 := fun e => hb (Fin.ext (by rw [e, q4 q (by omega)]))
        have hc' : j.val ≠ i + 2 := fun e => hc (Fin.ext (by rw [e, q4 q (by omega)]))
        simp only [q8, q4 q (show i < 2 * m by omega)]; omega))
    rw [hs] at h; exact h
  · have h := g2 (q5 m q (m - 2))
    have hs := q12 (fun j => w (q5 m q (m - 2), j))
      (q5 m q (m - 3)) (q5 m q (m - 1))
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (fun j ha hb => g1 (q5 m q (m - 2), j) (by
        have ha' : j.val ≠ m - 3 := fun e => ha (Fin.ext (by rw [e, q4 q (by omega)]))
        have hb' : j.val ≠ m - 1 := fun e => hb (Fin.ext (by rw [e, q4 q (by omega)]))
        simp only [q8, q4 q (show m - 2 < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : q5 m q (m - 2 - 1) = q5 m q (m - 3) := congrArg (q5 m q) (by omega)
    have e2 : q5 m q (m - 2 + 1) = q5 m q (m - 1) := congrArg (q5 m q) (by omega)
    simpa only [q28, q26, e1, e2] using h
  · have h := g2 (q5 m q m)
    have hs := q13 (fun j => w (q5 m q m, j))
      (q5 m q m) (q5 m q (m - 1)) (q5 m q (m + 1)) (q5 m q (m + 2))
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (fun j ha hb hc hd => g1 (q5 m q m, j) (by
        have ha' : j.val ≠ m := fun e => ha (Fin.ext (by rw [e, q4 q (by omega)]))
        have hb' : j.val ≠ m - 1 := fun e => hb (Fin.ext (by rw [e, q4 q (by omega)]))
        have hc' : j.val ≠ m + 1 := fun e => hc (Fin.ext (by rw [e, q4 q (by omega)]))
        have hd' : j.val ≠ m + 2 := fun e => hd (Fin.ext (by rw [e, q4 q (by omega)]))
        simp only [q8, q4 q (show m < 2 * m by omega)]; omega))
    rw [hs] at h; exact h
  · intro i h1 h2
    have h := g2 (q5 m q i)
    have hs := q11 (fun j => w (q5 m q i, j))
      (q5 m q i) (q5 m q (i + 1)) (q5 m q (i + 2))
      (by intro e; have := congrArg Fin.val e
          rcases q1 q (i + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [q4 q (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases q1 q (i + 2) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [q4 q (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases q1 q (i + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          rcases q1 q (i + 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
            rw [h', h''] at this <;> omega)
      (fun j ha hb hc => g1 (q5 m q i, j) (by
        have ha' : j.val ≠ (q5 m q i).val := fun e => ha (Fin.ext e)
        have hb' : j.val ≠ (q5 m q (i + 1)).val := fun e => hb (Fin.ext e)
        have hc' : j.val ≠ (q5 m q (i + 2)).val := fun e => hc (Fin.ext e)
        rw [q4 q (by omega)] at ha'
        rcases q1 q (i + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        rcases q1 q (i + 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
        · rw [h'] at hb'; rw [h''] at hc'
          simp only [q8, q4 q (show i < 2 * m by omega)]; omega))
    rw [hs] at h; exact h

-- Part 3b: Column equations
private lemma q15 {m : ℕ} (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (g1 : ∀ ij, ¬q8 m ij → w ij = 0)
    (g3 : ∀ j, ∑ i, w (i, j) = 0) :
    (∀ j, j ≤ m - 1 → q28 m q w (j + 1) + q26 m q w (j + 2 * m - 1) + q27 m q w (j + 2 * m - 2) = 0) ∧
    (q29 m q w m + q26 m q w (m - 1) = 0) ∧
    (∀ j, m + 1 ≤ j → j ≤ 2 * m - 1 → j ≠ 2 * m - 2 →
      q29 m q w j + q26 m q w (j - 1) + q27 m q w (j - 2) = 0) ∧
    (q29 m q w (2 * m - 2) + q26 m q w (2 * m - 3) + q27 m q w (2 * m - 4) + q30 m q w = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have h := g3 (q5 m q j)
    have hs := q11 (fun i => w (i, q5 m q j))
      (q5 m q (j + 1)) (q5 m q (j + 2 * m - 1)) (q5 m q (j + 2 * m - 2))
      (by intro e; have := congrArg Fin.val e
          rcases q1 q (j + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [q4 q (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases q1 q (j + 2 * m - 2) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [q4 q (by omega), h'] at this <;> omega)
      (by intro e; have := congrArg Fin.val e
          rcases q1 q (j + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          rcases q1 q (j + 2 * m - 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
            rw [h', h''] at this <;> omega)
      (fun i ha hb hc => g1 (i, q5 m q j) (by
        have ha' : i.val ≠ (q5 m q (j + 1)).val := fun e => ha (Fin.ext e)
        have hb' : i.val ≠ (q5 m q (j + 2 * m - 1)).val := fun e => hb (Fin.ext e)
        have hc' : i.val ≠ (q5 m q (j + 2 * m - 2)).val := fun e => hc (Fin.ext e)
        rw [q4 q (by omega)] at ha'
        rcases q1 q (j + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        rcases q1 q (j + 2 * m - 2) (by omega) with ⟨_, h''⟩ | ⟨_, h''⟩ <;>
        · rw [h'] at hb'; rw [h''] at hc'
          simp only [q8, q4 q (show j < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : q5 m q (j + 1 - 1) = q5 m q j := congrArg (q5 m q) (by omega)
    have e2 : q5 m q (j + 2 * m - 1 + 1) = q5 m q j := q2 q (by omega)
    have e3 : q5 m q (j + 2 * m - 2 + 2) = q5 m q j := q2 q (by omega)
    simpa only [q28, q26, q27, e1, e2, e3] using h
  · have h := g3 (q5 m q m)
    have hs := q12 (fun i => w (i, q5 m q m)) (q5 m q m) (q5 m q (m - 1))
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (fun i ha hb => g1 (i, q5 m q m) (by
        have ha' : i.val ≠ m := fun e => ha (Fin.ext (by rw [e, q4 q (by omega)]))
        have hb' : i.val ≠ m - 1 := fun e => hb (Fin.ext (by rw [e, q4 q (by omega)]))
        simp only [q8, q4 q (show m < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : q5 m q (m - 1 + 1) = q5 m q m := congrArg (q5 m q) (by omega)
    simpa only [q29, q26, e1] using h
  · intro j h1 h2 hne
    have h := g3 (q5 m q j)
    have hs := q11 (fun i => w (i, q5 m q j))
      (q5 m q j) (q5 m q (j - 1)) (q5 m q (j - 2))
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (fun i ha hb hc => g1 (i, q5 m q j) (by
        have ha' : i.val ≠ j := fun e => ha (Fin.ext (by rw [e, q4 q (by omega)]))
        have hb' : i.val ≠ j - 1 := fun e => hb (Fin.ext (by rw [e, q4 q (by omega)]))
        have hc' : i.val ≠ j - 2 := fun e => hc (Fin.ext (by rw [e, q4 q (by omega)]))
        simp only [q8, q4 q (show j < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : q5 m q (j - 1 + 1) = q5 m q j := congrArg (q5 m q) (by omega)
    have e2 : q5 m q (j - 2 + 2) = q5 m q j := congrArg (q5 m q) (by omega)
    simpa only [q29, q26, q27, e1, e2] using h
  · have h := g3 (q5 m q (2 * m - 2))
    have hs := q13 (fun i => w (i, q5 m q (2 * m - 2)))
      (q5 m q (2 * m - 2)) (q5 m q (2 * m - 3)) (q5 m q (2 * m - 4)) (q5 m q 0)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (fun i ha hb hc hd => g1 (i, q5 m q (2 * m - 2)) (by
        have ha' : i.val ≠ 2 * m - 2 := fun e => ha (Fin.ext (by rw [e, q4 q (by omega)]))
        have hb' : i.val ≠ 2 * m - 3 := fun e => hb (Fin.ext (by rw [e, q4 q (by omega)]))
        have hc' : i.val ≠ 2 * m - 4 := fun e => hc (Fin.ext (by rw [e, q4 q (by omega)]))
        have hd' : i.val ≠ 0 := fun e => hd (Fin.ext (by rw [e, q4 q (by omega)]))
        simp only [q8, q4 q (show 2 * m - 2 < 2 * m by omega)]; omega))
    rw [hs] at h
    have e1 : q5 m q (2 * m - 3 + 1) = q5 m q (2 * m - 2) := congrArg (q5 m q) (by omega)
    have e2 : q5 m q (2 * m - 4 + 2) = q5 m q (2 * m - 2) := congrArg (q5 m q) (by omega)
    simpa only [q29, q26, q27, q30, e1, e2] using h

-- Part 3c: Color equations
private lemma q16 {m : ℕ} (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (g1 : ∀ ij, ¬q8 m ij → w ij = 0)
    (g4 : ∀ c : ZMod (2 * m), (∑ ij : Fin (2 * m) × Fin (2 * m),
      if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = c then w ij else 0) = 0) :
    (∀ t, t ≤ m - 1 → q26 m q w t + q26 m q w (t + m) + q28 m q w (t + 1) = 0) ∧
    (∀ t, t ≤ m - 2 → q27 m q w (t + 2 * m - 1) + q27 m q w (t + m - 1) + q29 m q w (t + m) = 0) ∧
    (q30 m q w + q27 m q w (2 * m - 2) + q29 m q w (2 * m - 1) = 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have h := g4 ((2 * t + 1 : ℕ) : ZMod (2 * m))
    have hs := q11
      (fun ij : Fin (2 * m) × Fin (2 * m) =>
        if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = ((2 * t + 1 : ℕ) : ZMod (2 * m))
        then w ij else 0)
      (q5 m q t, q5 m q (t + 1)) (q5 m q (t + m), q5 m q (t + m + 1))
      (q5 m q (t + 1), q5 m q t)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (fun ij ha hb hc => by
        split_ifs with hcond
        · apply g1 ij
          rw [q6 q ij.1 ij.2 (2 * t + 1) (by omega)] at hcond
          have ha' : ij.1.val ≠ t ∨ ij.2.val ≠ t + 1 := by
            by_contra h'; push Not at h'
            exact ha (Prod.ext (Fin.ext (by rw [h'.1, q4 q (by omega)]))
                               (Fin.ext (by rw [h'.2, q4 q (by omega)])))
          have hc' : ij.1.val ≠ t + 1 ∨ ij.2.val ≠ t := by
            by_contra h'; push Not at h'
            exact hc (Prod.ext (Fin.ext (by rw [h'.1, q4 q (by omega)]))
                               (Fin.ext (by rw [h'.2, q4 q (by omega)])))
          have hb' : ij.1.val ≠ t + m ∨ ij.2.val ≠ (q5 m q (t + m + 1)).val := by
            by_contra h'; push Not at h'
            exact hb (Prod.ext (Fin.ext (by rw [h'.1, q4 q (by omega)])) (Fin.ext h'.2))
          rcases q1 q (t + m + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          · rw [h'] at hb'; simp only [q8]; omega
        · rfl)
    rw [hs] at h
    have c1 : ((q5 m q t).val : ZMod (2 * m)) + ((q5 m q (t + 1)).val : ZMod (2 * m)) =
        ((2 * t + 1 : ℕ) : ZMod (2 * m)) := by
      rw [q6 q _ _ (2 * t + 1) (by omega), q4 q (by omega), q4 q (by omega)]
      omega
    have c2 : ((q5 m q (t + m)).val : ZMod (2 * m)) + ((q5 m q (t + m + 1)).val : ZMod (2 * m)) =
        ((2 * t + 1 : ℕ) : ZMod (2 * m)) := by
      rw [q6 q _ _ (2 * t + 1) (by omega), q4 q (k := t + m) (by omega)]
      rcases q1 q (t + m + 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] <;> omega
    have c3 : ((q5 m q (t + 1)).val : ZMod (2 * m)) + ((q5 m q t).val : ZMod (2 * m)) =
        ((2 * t + 1 : ℕ) : ZMod (2 * m)) := by
      rw [q6 q _ _ (2 * t + 1) (by omega), q4 q (by omega), q4 q (by omega)]
      omega
    simp only [c1, c2, c3, ↓reduceIte] at h
    have e3 : q5 m q (t + 1 - 1) = q5 m q t := congrArg (q5 m q) (by omega)
    simpa only [q26, q28, e3] using h
  · intro t ht
    have h := g4 ((2 * t : ℕ) : ZMod (2 * m))
    have hs := q11
      (fun ij : Fin (2 * m) × Fin (2 * m) =>
        if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m))
        then w ij else 0)
      (q5 m q (t + 2 * m - 1), q5 m q (t + 1))
      (q5 m q (t + m - 1), q5 m q (t + m + 1))
      (q5 m q (t + m), q5 m q (t + m))
      (by intro e; have := congrArg (fun p => p.1.val) e
          rcases q1 q (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [h', q4 q (by omega)] at this <;> omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rcases q1 q (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
            rw [h', q4 q (by omega)] at this <;> omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (fun ij ha hb hc => by
        split_ifs with hcond
        · apply g1 ij
          rw [q6 q ij.1 ij.2 (2 * t) (by omega)] at hcond
          have ha' : ij.1.val ≠ (q5 m q (t + 2 * m - 1)).val ∨ ij.2.val ≠ t + 1 := by
            by_contra h'; push Not at h'
            exact ha (Prod.ext (Fin.ext h'.1) (Fin.ext (by rw [h'.2, q4 q (by omega)])))
          have hb' : ij.1.val ≠ t + m - 1 ∨ ij.2.val ≠ t + m + 1 := by
            by_contra h'; push Not at h'
            exact hb (Prod.ext (Fin.ext (by rw [h'.1, q4 q (by omega)]))
                               (Fin.ext (by rw [h'.2, q4 q (by omega)])))
          have hc' : ij.1.val ≠ t + m ∨ ij.2.val ≠ t + m := by
            by_contra h'; push Not at h'
            exact hc (Prod.ext (Fin.ext (by rw [h'.1, q4 q (by omega)]))
                               (Fin.ext (by rw [h'.2, q4 q (by omega)])))
          rcases q1 q (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          · rw [h'] at ha'; simp only [q8]; omega
        · rfl)
    rw [hs] at h
    have c1 : ((q5 m q (t + 2 * m - 1)).val : ZMod (2 * m)) +
        ((q5 m q (t + 1)).val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m)) := by
      rw [q6 q _ _ (2 * t) (by omega), q4 q (k := t + 1) (by omega)]
      rcases q1 q (t + 2 * m - 1) (by omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] <;> omega
    have c2 : ((q5 m q (t + m - 1)).val : ZMod (2 * m)) +
        ((q5 m q (t + m + 1)).val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m)) := by
      rw [q6 q _ _ (2 * t) (by omega),
        q4 q (k := t + m - 1) (by omega), q4 q (k := t + m + 1) (by omega)]
      omega
    have c3 : ((q5 m q (t + m)).val : ZMod (2 * m)) +
        ((q5 m q (t + m)).val : ZMod (2 * m)) = ((2 * t : ℕ) : ZMod (2 * m)) := by
      rw [q6 q _ _ (2 * t) (by omega), q4 q (k := t + m) (by omega)]
      omega
    simp only [c1, c2, c3, ↓reduceIte] at h
    have e1 : q5 m q (t + 2 * m - 1 + 2) = q5 m q (t + 1) := q2 q (by omega)
    have e2 : q5 m q (t + m - 1 + 2) = q5 m q (t + m + 1) := congrArg (q5 m q) (by omega)
    simpa only [q27, q29, e1, e2] using h
  · have h := g4 ((2 * m - 2 : ℕ) : ZMod (2 * m))
    have hs := q11
      (fun ij : Fin (2 * m) × Fin (2 * m) =>
        if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = ((2 * m - 2 : ℕ) : ZMod (2 * m))
        then w ij else 0)
      (q5 m q 0, q5 m q (2 * m - 2)) (q5 m q (2 * m - 2), q5 m q 0)
      (q5 m q (2 * m - 1), q5 m q (2 * m - 1))
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (by intro e; have := congrArg (fun p => p.1.val) e
          rw [q4 q (by omega), q4 q (by omega)] at this; omega)
      (fun ij ha hb hc => by
        split_ifs with hcond
        · apply g1 ij
          rw [q6 q ij.1 ij.2 (2 * m - 2) (by omega)] at hcond
          have ha' : ij.1.val ≠ 0 ∨ ij.2.val ≠ 2 * m - 2 := by
            by_contra h'; push Not at h'
            exact ha (Prod.ext (Fin.ext (by rw [h'.1, q4 q (by omega)]))
                               (Fin.ext (by rw [h'.2, q4 q (by omega)])))
          have hb' : ij.1.val ≠ 2 * m - 2 ∨ ij.2.val ≠ 0 := by
            by_contra h'; push Not at h'
            exact hb (Prod.ext (Fin.ext (by rw [h'.1, q4 q (by omega)]))
                               (Fin.ext (by rw [h'.2, q4 q (by omega)])))
          have hc' : ij.1.val ≠ 2 * m - 1 ∨ ij.2.val ≠ 2 * m - 1 := by
            by_contra h'; push Not at h'
            exact hc (Prod.ext (Fin.ext (by rw [h'.1, q4 q (by omega)]))
                               (Fin.ext (by rw [h'.2, q4 q (by omega)])))
          simp only [q8]; omega
        · rfl)
    rw [hs] at h
    have c1 : ((q5 m q 0).val : ZMod (2 * m)) + ((q5 m q (2 * m - 2)).val : ZMod (2 * m)) =
        ((2 * m - 2 : ℕ) : ZMod (2 * m)) := by
      rw [q6 q _ _ (2 * m - 2) (by omega),
        q4 q (k := 0) (by omega), q4 q (k := 2 * m - 2) (by omega)]
      omega
    have c2 : ((q5 m q (2 * m - 2)).val : ZMod (2 * m)) + ((q5 m q 0).val : ZMod (2 * m)) =
        ((2 * m - 2 : ℕ) : ZMod (2 * m)) := by
      rw [q6 q _ _ (2 * m - 2) (by omega),
        q4 q (k := 2 * m - 2) (by omega), q4 q (k := 0) (by omega)]
      omega
    have c3 : ((q5 m q (2 * m - 1)).val : ZMod (2 * m)) + ((q5 m q (2 * m - 1)).val : ZMod (2 * m)) =
        ((2 * m - 2 : ℕ) : ZMod (2 * m)) := by
      rw [q6 q _ _ (2 * m - 2) (by omega), q4 q (k := 2 * m - 1) (by omega)]
      omega
    simp only [c1, c2, c3, ↓reduceIte] at h
    have e2 : q5 m q (2 * m - 2 + 2) = q5 m q 0 := q2 q (by omega)
    simpa only [q30, q27, q29, e2] using h

-- Part 3d: Solve A, D, B, C in terms of alpha = ex and beta = A m
private lemma q17 {m : ℕ} (q : 3 ≤ m) (w : Fin (2 * m) × Fin (2 * m) → ℂ)
    (g1 : ∀ ij, ¬q8 m ij → w ij = 0)
    (g2 : ∀ i, ∑ j, w (i, j) = 0)
    (g3 : ∀ j, ∑ i, w (i, j) = 0)
    (g4 : ∀ c : ZMod (2 * m), (∑ ij : Fin (2 * m) × Fin (2 * m),
      if (ij.1.val : ZMod (2 * m)) + (ij.2.val : ZMod (2 * m)) = c then w ij else 0) = 0) :
    let α := q30 m q w
    let β := q29 m q w m
    (∀ j, m ≤ j → j ≤ 2 * m - 1 → q29 m q w j = β) ∧
    (q28 m q w m = α + β) ∧
    (q28 m q w (m - 1) = α + β) ∧
    (∀ t, 1 ≤ t → t ≤ m - 2 → q28 m q w t = 2 * α + β) := by
  obtain ⟨hrow0, hrow_mid, hrow_m2, hrow_m, hrow_hi⟩ := q14 q w g1 g2
  obtain ⟨hcol_lo, hcol_m, hcol_hi, hcol_2m2⟩ := q15 q w g1 g3
  obtain ⟨hodd_col, heven_col, heven_col_last⟩ := q16 q w g1 g4
  set B := q26 m q w
  set C := q27 m q w
  set D := q28 m q w
  set A := q29 m q w
  set ex := q30 m q w
  have hRP_mid (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ m - 3) :
      D t - D (t + 1) + A (t + m) - A (t + m + 1) = 0 := by
    have hr1 := hrow_mid t h1 (by omega) (by omega)
    have hr2 := hrow_hi (t + m) (by omega) (by omega)
    have ho := hodd_col t (by omega)
    have he := heven_col (t + 1) (by omega)
    have he1 : C (t + 1 + 2 * m - 1) = C t := by
      dsimp only [C]; rw [show t + 1 + 2 * m - 1 = t + 2 * m by omega, q25]
    have he2 : C (t + 1 + m - 1) = C (t + m) := by congr 1; omega
    have he3 : A (t + 1 + m) = A (t + m + 1) := by congr 1; omega
    rw [he1, he2, he3] at he
    linear_combination hr1 + hr2 - ho - he
  have hRP_m2 : D (m - 2) - D (m - 1) + A (2 * m - 2) - A (2 * m - 1) - ex = 0 := by
    have hr2 := hrow_hi (2 * m - 2) (by omega) (by omega)
    have ho := hodd_col (m - 2) (by omega)
    rw [show m - 2 + m = 2 * m - 2 by omega, show m - 2 + 1 = m - 1 by omega] at ho
    linear_combination hrow_m2 + hr2 - ho - heven_col_last
  have hRP_m1 : D (m - 1) - D m + A (2 * m - 1) - A m = 0 := by
    have hr1 := hrow_mid (m - 1) (by omega) (by omega) (by omega)
    have hr2 := hrow_hi (2 * m - 1) (by omega) (by omega)
    have ho := hodd_col (m - 1) (by omega)
    have he := heven_col 0 (by omega)
    rw [show m - 1 + m = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at ho
    rw [show 0 + 2 * m - 1 = 2 * m - 1 by omega, show 0 + m - 1 = m - 1 by omega, Nat.zero_add] at he
    linear_combination hr1 + hr2 - ho - he
  have hCP_mid (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ m - 3) :
      D (t + 1) - D t + A (t + m) - A (t + m - 1) = 0 := by
    have hc1 := hcol_lo t (by omega)
    have hc2 := hcol_hi (t + m) (by omega) (by omega) (by omega)
    have ho := hodd_col (t - 1) (by omega)
    have he := heven_col (t - 1) (by omega)
    have eb1 : B (t + 2 * m - 1) = B (t - 1) := by
      dsimp only [B]; rw [show t + 2 * m - 1 = (t - 1) + 2 * m by omega, q24]
    have ec1 : C (t + 2 * m - 2) = C (t - 1 + 2 * m - 1) := by congr 1; omega
    have eb2 : B (t + m - 1) = B (t - 1 + m) := by congr 1; omega
    have ec2 : C (t + m - 2) = C (t - 1 + m - 1) := by congr 1; omega
    have ed : D (t - 1 + 1) = D t := by congr 1; omega
    have ea : A (t - 1 + m) = A (t + m - 1) := by congr 1; omega
    rw [eb1, ec1] at hc1; rw [eb2, ec2] at hc2; rw [ed] at ho; rw [ea] at he
    linear_combination hc1 + hc2 - ho - he
  have hCP_m2 : D (m - 1) - D (m - 2) + A (2 * m - 2) - A (2 * m - 3) + ex = 0 := by
    have hc1 := hcol_lo (m - 2) (by omega)
    have ho := hodd_col (m - 3) (by omega)
    have he := heven_col (m - 3) (by omega)
    have ed1 : D (m - 2 + 1) = D (m - 1) := by congr 1; omega
    have eb1 : B (m - 2 + 2 * m - 1) = B (m - 3) := by
      dsimp only [B]; rw [show m - 2 + 2 * m - 1 = (m - 3) + 2 * m by omega, q24]
    have ec1 : C (m - 2 + 2 * m - 2) = C (m - 3 + 2 * m - 1) := by congr 1; omega
    have eb2 : B (m - 3 + m) = B (2 * m - 3) := by congr 1; omega
    have ec2 : C (m - 3 + m - 1) = C (2 * m - 4) := by congr 1; omega
    have ed2 : D (m - 3 + 1) = D (m - 2) := by congr 1; omega
    have ea : A (m - 3 + m) = A (2 * m - 3) := by congr 1; omega
    rw [ed1, eb1, ec1] at hc1; rw [eb2, ed2] at ho; rw [ec2, ea] at he
    linear_combination hc1 + hcol_2m2 - ho - he
  have hCP_m1 : D m - D (m - 1) + A (2 * m - 1) - A (2 * m - 2) = 0 := by
    have hc1 := hcol_lo (m - 1) (by omega)
    have hc2 := hcol_hi (2 * m - 1) (by omega) (by omega) (by omega)
    have ho := hodd_col (m - 2) (by omega)
    have he := heven_col (m - 2) (by omega)
    have ed1 : D (m - 1 + 1) = D m := by congr 1; omega
    have eb1 : B (m - 1 + 2 * m - 1) = B (m - 2) := by
      dsimp only [B]; rw [show m - 1 + 2 * m - 1 = (m - 2) + 2 * m by omega, q24]
    have ec1 : C (m - 1 + 2 * m - 2) = C (m - 2 + 2 * m - 1) := by congr 1; omega
    have eb2 : B (2 * m - 1 - 1) = B (m - 2 + m) := by congr 1; omega
    have ec2 : C (2 * m - 1 - 2) = C (m - 2 + m - 1) := by congr 1; omega
    have ed2 : D (m - 2 + 1) = D (m - 1) := by congr 1; omega
    have ea : A (m - 2 + m) = A (2 * m - 2) := by congr 1; omega
    rw [ed1, eb1, ec1] at hc1; rw [eb2, ec2] at hc2; rw [ed2] at ho; rw [ea] at he
    linear_combination hc1 + hc2 - ho - he
  let δ : ℂ := A (m + 1) - A m
  have hA_step (t : ℕ) (ht : t ≤ m - 2) : A (t + m + 1) - A (t + m) = δ := by
    induction t with
    | zero => simp only [Nat.zero_add, δ]
    | succ k ih =>
      have ihk := ih (by omega)
      have hdiff : A (k + 1 + m + 1) - A (k + 1 + m) = A (k + 1 + m) - A (k + 1 + m - 1) := by
        by_cases hk : k + 1 ≤ m - 3
        · linear_combination -hRP_mid (k + 1) (by omega) hk - hCP_mid (k + 1) (by omega) hk
        · have hkm : k + 1 = m - 2 := by omega
          rw [hkm, show m - 2 + m + 1 = 2 * m - 1 by omega,
            show m - 2 + m - 1 = 2 * m - 3 by omega, show m - 2 + m = 2 * m - 2 by omega]
          linear_combination -hRP_m2 - hCP_m2
      rw [hdiff, show k + 1 + m - 1 = k + m by omega, show k + 1 + m = k + m + 1 by omega]
      exact ihk
  have hA_wrap : A m - A (2 * m - 1) = δ := by
    have h1 := hA_step (m - 2) (le_refl _)
    rw [show m - 2 + m + 1 = 2 * m - 1 by omega, show m - 2 + m = 2 * m - 2 by omega] at h1
    linear_combination h1 - hRP_m1 - hCP_m1
  have hA_lin (t : ℕ) (ht : t ≤ m - 1) : A (t + m) = A m + (t : ℂ) * δ := by
    induction t with
    | zero => simp
    | succ k ih =>
      have ihk := ih (by omega)
      have hs := hA_step k (by omega)
      rw [show k + 1 + m = k + m + 1 by omega]
      push_cast
      linear_combination ihk + hs
  have hδ0 : δ = 0 := by
    have hlast := hA_lin (m - 1) (le_refl _)
    rw [show m - 1 + m = 2 * m - 1 by omega] at hlast
    have qδ : (m : ℂ) * δ = 0 := by
      have hcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
      linear_combination -hlast - hA_wrap - congrArg (· * δ) hcast
    exact (mul_eq_zero.mp qδ).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  let β : ℂ := A m
  let α : ℂ := ex
  have hA_eq (j : ℕ) (h1 : m ≤ j) (h2 : j ≤ 2 * m - 1) : A j = β := by
    have := hA_lin (j - m) (by omega)
    rw [show j - m + m = j by omega, hδ0, mul_zero, add_zero] at this
    exact this
  let d : ℂ := D m
  have hD_m1 : D (m - 1) = d := by
    linear_combination hRP_m1 - hA_eq (2 * m - 1) (by omega) (by omega)
  have hD_m2 : D (m - 2) = d + α := by
    linear_combination hRP_m2 + hD_m1 - hA_eq (2 * m - 2) (by omega) (by omega) +
      hA_eq (2 * m - 1) (by omega) (by omega)
  have hD_lo (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ m - 2) : D t = d + α := by
    have hstep (k : ℕ) (hk : k ≤ m - 3) : D (m - 2 - k) = d + α := by
      induction k with
      | zero => simpa using hD_m2
      | succ j ih =>
        have ihj := ih (by omega)
        have hr := hRP_mid (m - 2 - (j + 1)) (by omega) (by omega)
        rw [show m - 2 - (j + 1) + 1 = m - 2 - j by omega] at hr
        linear_combination hr + ihj - hA_eq (m - 2 - (j + 1) + m) (by omega) (by omega) +
          hA_eq (m - 2 - (j + 1) + m + 1) (by omega) (by omega)
    have := hstep (m - 2 - t) (by omega)
    rwa [show m - 2 - (m - 2 - t) = t by omega] at this
  have hBm1 : B (m - 1) = -β := by linear_combination hcol_m
  have hB2m1 : B (2 * m - 1) = β - d := by
    have ho := hodd_col (m - 1) (by omega)
    rw [show m - 1 + m = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at ho
    linear_combination ho - hBm1
  have hC2m2 : C (2 * m - 2) = -α - β := by
    linear_combination heven_col_last - hA_eq (2 * m - 1) (by omega) (by omega)
  have hB2m2 : B (2 * m - 2) = α := by
    linear_combination hrow_hi (2 * m - 2) (by omega) (by omega) -
      hA_eq (2 * m - 2) (by omega) (by omega) - hC2m2
  have hC2m1 : C (2 * m - 1) = d - 2 * β := by
    linear_combination hrow_hi (2 * m - 1) (by omega) (by omega) -
      hA_eq (2 * m - 1) (by omega) (by omega) - hB2m1
  have hCm1 : C (m - 1) = β - d := by
    have he := heven_col 0 (by omega)
    rw [show 0 + 2 * m - 1 = 2 * m - 1 by omega, show 0 + m - 1 = m - 1 by omega, Nat.zero_add] at he
    linear_combination he - hC2m1
  have hC2m3 : C (2 * m - 3) = -α - β := by
    have hc := hcol_hi (2 * m - 1) (by omega) (by omega) (by omega)
    rw [show 2 * m - 1 - 1 = 2 * m - 2 by omega, show 2 * m - 1 - 2 = 2 * m - 3 by omega] at hc
    linear_combination hc - hA_eq (2 * m - 1) (by omega) (by omega) - hB2m2
  have hd_eq : d = α + β := by
    by_cases hm3 : m = 3
    · subst hm3
      have hB3 : B 3 = d - 2 * β - α := by
        linear_combination hcol_2m2 - hA_eq 4 (by omega) (by omega) - hCm1
      have hC3 : C 3 = β - 2 * d + α := by linear_combination hrow_m - hB3
      linear_combination (hC3 - hC2m3) / 2
    · have hcm1 := hcol_hi (m + 1) (by omega) (by omega) (by omega)
      rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hcm1
      have hBm : B m = d - 2 * β := by
        linear_combination hcm1 - hA_eq (m + 1) (by omega) (by omega) - hCm1
      have hCm : C m = β - 2 * d := by linear_combination hrow_m - hBm
      have hC_band (k : ℕ) (hk : k ≤ m - 4) : C (m + k) = β - 2 * d := by
        induction k with
        | zero => simpa using hCm
        | succ j ih =>
          have ihj := ih (by omega)
          have hcj := hcol_hi (m + j + 2) (by omega) (by omega) (by omega)
          have hrj := hrow_hi (m + j + 1) (by omega) (by omega)
          rw [show m + j + 2 - 1 = m + j + 1 by omega, show m + j + 2 - 2 = m + j by omega] at hcj
          rw [show m + (j + 1) = m + j + 1 by omega]
          linear_combination hrj - hcj + hA_eq (m + j + 2) (by omega) (by omega) -
            hA_eq (m + j + 1) (by omega) (by omega) + ihj
      have hC2m4 : C (2 * m - 4) = β - 2 * d := by
        have := hC_band (m - 4) (le_refl _)
        rwa [show m + (m - 4) = 2 * m - 4 by omega] at this
      have hB2m3 : B (2 * m - 3) = 2 * d - 2 * β - α := by
        linear_combination hcol_2m2 - hA_eq (2 * m - 2) (by omega) (by omega) - hC2m4
      have hC2m3' : C (2 * m - 3) = β - 2 * d + α := by
        linear_combination hrow_hi (2 * m - 3) (by omega) (by omega) -
          hA_eq (2 * m - 3) (by omega) (by omega) - hB2m3
      linear_combination (hC2m3' - hC2m3) / 2
  refine ⟨hA_eq, hd_eq, by linear_combination hD_m1 + hd_eq, ?_⟩
  intro t h1 h2
  linear_combination hD_lo t h1 h2 + hd_eq

-- Part 3e: Finish even fiber detection
private theorem q18 (m : ℕ) (q : 3 ≤ m) :
    let a := 2 * m
    let r := (a - 1) * (a - 1) - 1
    ∃ mark : Fin a ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin a → ℂ,
      (∀ t, x (mark t) ⟨0, by omega⟩ ≠ 0) ∧
      ∀ F : Fin a → Fin a × Fin a → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin a, (x s ij.1 * y s ij.2) * F t ij = 0) →
        (∀ t i, ∑ j, y (mark t) j * F t (i, j) = 0) →
        (∀ t j, ∑ i, x (mark t) i * F t (i, j) = 0) → (∑ t, F t) = 0 → F = 0 := by
  classical
  let _ : NeZero (2 * m) := ⟨by omega⟩
  refine q21 (2 * m) (by omega) (q8 m) (q7 m q) ?_
  intro s w g1 g2 g3 g4 hvan
  obtain ⟨hrow0, hrow_mid, hrow_m2, hrow_m, hrow_hi⟩ := q14 q w g1 g2
  obtain ⟨_, hcol_m, hcol_hi, _⟩ := q15 q w g1 g3
  obtain ⟨hodd_col, heven_col, heven_col_last⟩ := q16 q w g1 g4
  obtain ⟨hA_eq, hDm, hDm1, hD_lo⟩ := q17 q w g1 g2 g3 g4
  let B := q26 m q w
  let C := q27 m q w
  let D := q28 m q w
  let A := q29 m q w
  let α : ℂ := q30 m q w
  let β : ℂ := q29 m q w m
  have hC_miss : C (m - 2) = 0 := by
    apply g1
    simp only [q8, q4 q (show m - 2 < 2 * m by omega),
      q4 q (show m - 2 + 2 < 2 * m by omega)]
    omega
  have hBm1 : B (m - 1) = -β := by linear_combination hcol_m
  have hB2m1 : B (2 * m - 1) = -α := by
    have ho := hodd_col (m - 1) (by omega)
    rw [show m - 1 + m = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at ho
    linear_combination ho - hBm1 - hDm
  have hC2m2 : C (2 * m - 2) = -α - β := by
    linear_combination heven_col_last - hA_eq (2 * m - 1) (by omega) (by omega)
  have hB2m2 : B (2 * m - 2) = α := by
    linear_combination hrow_hi (2 * m - 2) (by omega) (by omega) -
      hA_eq (2 * m - 2) (by omega) (by omega) - hC2m2
  have hC2m1 : C (2 * m - 1) = α - β := by
    linear_combination hrow_hi (2 * m - 1) (by omega) (by omega) -
      hA_eq (2 * m - 1) (by omega) (by omega) - hB2m1
  have hCm1 : C (m - 1) = -α := by
    have he := heven_col 0 (by omega)
    rw [show 0 + 2 * m - 1 = 2 * m - 1 by omega, show 0 + m - 1 = m - 1 by omega, Nat.zero_add] at he
    linear_combination he - hC2m1
  have hC2m3 : C (2 * m - 3) = -α - β := by
    have hc := hcol_hi (2 * m - 1) (by omega) (by omega) (by omega)
    rw [show 2 * m - 1 - 1 = 2 * m - 2 by omega, show 2 * m - 1 - 2 = 2 * m - 3 by omega] at hc
    linear_combination hc - hA_eq (2 * m - 1) (by omega) (by omega) - hB2m2
  have hC_hi (j : ℕ) (h1 : m ≤ j) (h2 : j ≤ 2 * m - 4) : C j = -2 * α - β := by
    have hcm1 := hcol_hi (m + 1) (by omega) (by omega) (by omega)
    rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hcm1
    have hBm : B m = α - β := by
      linear_combination hcm1 - hA_eq (m + 1) (by omega) (by omega) - hCm1
    have hCm : C m = -2 * α - β := by linear_combination hrow_m - hBm - hDm
    have hband (k : ℕ) (hk : k ≤ m - 4) : C (m + k) = -2 * α - β := by
      induction k with
      | zero => simpa using hCm
      | succ t ih =>
        have iht := ih (by omega)
        have hct := hcol_hi (m + t + 2) (by omega) (by omega) (by omega)
        have hrt := hrow_hi (m + t + 1) (by omega) (by omega)
        rw [show m + t + 2 - 1 = m + t + 1 by omega, show m + t + 2 - 2 = m + t by omega] at hct
        rw [show m + (t + 1) = m + t + 1 by omega]
        linear_combination hrt - hct + hA_eq (m + t + 2) (by omega) (by omega) -
          hA_eq (m + t + 1) (by omega) (by omega) + iht
    have := hband (j - m) (by omega)
    rwa [show m + (j - m) = j by omega] at this
  have hB_hi (j : ℕ) (h1 : m + 1 ≤ j) (h2 : j ≤ 2 * m - 4) : B j = 2 * α := by
    linear_combination hrow_hi j (by omega) (by omega) - hA_eq j (by omega) (by omega) -
      hC_hi j (by omega) h2
  have hB2m3_eq (hm4 : 4 ≤ m) : B (2 * m - 3) = α := by
    linear_combination hrow_hi (2 * m - 3) (by omega) (by omega) -
      hA_eq (2 * m - 3) (by omega) (by omega) - hC2m3
  have hvan_nat (i j : ℕ) (hi : i < 2 * m) (hj : j < 2 * m)
      (hcol_s : i + j = s.val ∨ i + j = 2 * m + s.val) :
      w (q5 m q i, q5 m q j) = 0 := by
    apply hvan (q5 m q i, q5 m q j)
    rw [← ZMod.natCast_zmod_val s, q6 q _ _ s.val s.val_lt, q4 q hi, q4 q hj]
    exact hcol_s
  have hαβ : α = 0 ∧ β = 0 := by
    let sv : ℕ := s.val
    have hsv_lt : sv < 2 * m := s.val_lt
    rcases Nat.even_or_odd sv with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hβ : β = 0 := by
        have h1 : A (t + m) = 0 := hvan_nat (t + m) (t + m) (by omega) (by omega) (by omega)
        linear_combination h1 - hA_eq (t + m) (by omega) (by omega)
      refine ⟨?_, hβ⟩
      by_cases htm : t = m - 1
      · exact hvan_nat 0 (2 * m - 2) (by omega) (by omega) (by omega)
      · have hC0 : C (t + m - 1) = 0 := by
          have h1 := hvan_nat (t + m - 1) (t + m + 1) (by omega) (by omega) (by omega)
          have e : q5 m q (t + m - 1 + 2) = q5 m q (t + m + 1) := congrArg (q5 m q) (by omega)
          simpa only [C, q27, e] using h1
        by_cases ht0 : t = 0
        · rw [ht0, show 0 + m - 1 = m - 1 by omega] at hC0
          linear_combination -hC0 + hCm1
        · by_cases htm2 : t = m - 2
          · rw [htm2, show m - 2 + m - 1 = 2 * m - 3 by omega] at hC0
            linear_combination -hC0 + hC2m3 - hβ
          · linear_combination (-hC0 + hC_hi (t + m - 1) (by omega) (by omega) - hβ) / 2
    · have hD0 : D (t + 1) = 0 := by
        have h1 := hvan_nat (t + 1) t (by omega) (by omega) (by omega)
        have e : q5 m q (t + 1 - 1) = q5 m q t := congrArg (q5 m q) (by omega)
        simpa only [D, q28, e] using h1
      have hB_van (i : ℕ) (hi : i < 2 * m)
          (hsum : i + (q5 m q (i + 1)).val = sv ∨ i + (q5 m q (i + 1)).val = 2 * m + sv) :
          B i = 0 := by
        have h1 := hvan_nat i (q5 m q (i + 1)).val hi (q5 m q (i + 1)).isLt hsum
        have e : q5 m q (q5 m q (i + 1)).val = q5 m q (i + 1) := by ext; simp [q5]
        simpa only [B, q26, e] using h1
      have hα : α = 0 := by
        by_cases ht0 : t = 0
        · have hB0 : B 0 = 0 := hB_van 0 (by omega) (by rw [q4 q (by omega)]; omega)
          have he1 := heven_col 1 (by omega)
          rw [show 1 + 2 * m - 1 = 0 + 2 * m by omega, q25,
            show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega] at he1
          have ha1 := hA_eq (m + 1) (by omega) (by omega)
          by_cases hm3 : m = 3
          · subst hm3
            have hC0 : C 0 = α := by linear_combination he1 - hC2m3 - ha1
            linear_combination (hrow0 - hB0 - hC0) / 2
          · have hC0 : C 0 = 2 * α := by
              linear_combination he1 - hC_hi m (by omega) (by omega) - ha1
            linear_combination (hrow0 - hB0 - hC0) / 3
        · by_cases htm1 : t = m - 1
          · have hBm := hB_van (2 * m - 1) (by omega) (by rw [q3 q (by omega) (by omega)]; omega)
            linear_combination -hBm + hB2m1
          · by_cases htm2 : t = m - 2
            · have hBm := hB_van (2 * m - 2) (by omega) (by rw [q4 q (by omega)]; omega)
              linear_combination hBm - hB2m2
            · by_cases htm3 : t = m - 3
              · have hBm := hB_van (2 * m - 3) (by omega) (by rw [q4 q (by omega)]; omega)
                linear_combination hBm - hB2m3_eq (by omega)
              · have hBm := hB_van (t + m) (by omega) (by rw [q4 q (by omega)]; omega)
                linear_combination (hBm - hB_hi (t + m) (by omega) (by omega)) / 2
      refine ⟨hα, ?_⟩
      by_cases htm1 : t + 1 ≤ m - 2
      · linear_combination hD0 - hD_lo (t + 1) (by omega) htm1 - 2 * hα
      · by_cases htm2 : t + 1 = m - 1
        · rw [htm2] at hD0; linear_combination hD0 - hDm1 - hα
        · have htm3 : t + 1 = m := by omega
          rw [htm3] at hD0; linear_combination hD0 - hDm - hα
  obtain ⟨hα, hβ⟩ := hαβ
  have hA0 (i : ℕ) (h1 : m ≤ i) (h2 : i ≤ 2 * m - 1) : A i = 0 := by
    linear_combination hA_eq i h1 h2 + hβ
  have hD0 (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) : D i = 0 := by
    by_cases hle : i ≤ m - 2
    · linear_combination hD_lo i h1 hle + 2 * hα + hβ
    · by_cases hm1 : i = m - 1
      · rw [hm1]; linear_combination hDm1 + hα + hβ
      · rw [show i = m by omega]; linear_combination hDm + hα + hβ
  have hC_upper (j : ℕ) (h1 : m - 1 ≤ j) (h2 : j ≤ 2 * m - 1) : C j = 0 := by
    by_cases hj1 : j = m - 1
    · rw [hj1]; linear_combination hCm1 - hα
    · by_cases hj2 : j = 2 * m - 1
      · rw [hj2]; linear_combination hC2m1 + hα - hβ
      · by_cases hj3 : j = 2 * m - 2
        · rw [hj3]; linear_combination hC2m2 - hα - hβ
        · by_cases hj4 : j = 2 * m - 3
          · rw [hj4]; linear_combination hC2m3 - hα - hβ
          · linear_combination hC_hi j (by omega) (by omega) - 2 * hα - hβ
  have hC0 (i : ℕ) (hi : i ≤ 2 * m - 1) : C i = 0 := by
    by_cases hge : m - 1 ≤ i
    · exact hC_upper i hge hi
    · by_cases hm2 : i = m - 2
      · rw [hm2]; exact hC_miss
      · have he := heven_col (i + 1) (by omega)
        rw [show i + 1 + 2 * m - 1 = i + 2 * m by omega, q25,
          show i + 1 + m - 1 = i + m by omega, show i + 1 + m = i + m + 1 by omega] at he
        linear_combination he - hC_upper (i + m) (by omega) (by omega) -
          hA0 (i + m + 1) (by omega) (by omega)
  have hB0 (i : ℕ) (hi : i ≤ 2 * m - 1) : B i = 0 := by
    by_cases h0 : i = 0
    · rw [h0]; linear_combination hrow0 - hC0 0 (by omega) - hα
    · by_cases hmid : i ≤ m - 1
      · by_cases hm2 : i = m - 2
        · rw [hm2]; linear_combination hrow_m2 - hD0 (m - 2) (by omega) (by omega)
        · linear_combination hrow_mid i (by omega) hmid hm2 -
            hD0 i (by omega) (by omega) - hC0 i hi
      · by_cases hm0 : i = m
        · rw [hm0]
          linear_combination hrow_m - hA0 m (by omega) (by omega) -
            hD0 m (by omega) (by omega) - hC0 m (by omega)
        · linear_combination hrow_hi i (by omega) hi - hA0 i (by omega) hi - hC0 i hi
  funext ⟨i, j⟩
  rw [Pi.zero_apply]
  by_cases he : q8 m (i, j)
  · dsimp only [q8] at he
    rcases he with hB | ⟨_, hC⟩ | ⟨h1, h2, hD⟩ | ⟨h1, hA⟩ | ⟨h1, h2⟩
    · have := hB0 i.val (by omega)
      have e1 : q5 m q i.val = i := Fin.ext (q4 q i.isLt)
      have e2 : q5 m q (i.val + 1) = j := Fin.ext (by
        rcases hB with h | ⟨h1, h2⟩
        · rw [q4 q (by omega), h]
        · rw [q3 q (by omega) (by omega)]; omega)
      simpa only [B, q26, e1, e2] using this
    · have := hC0 i.val (by omega)
      have e1 : q5 m q i.val = i := Fin.ext (q4 q i.isLt)
      have e2 : q5 m q (i.val + 2) = j := Fin.ext (by
        rcases hC with h | h
        · rw [q4 q (by omega), h]
        · rw [q3 q (by omega) (by omega)]; omega)
      simpa only [C, q27, e1, e2] using this
    · have := hD0 i.val h1 h2
      have e1 : q5 m q i.val = i := Fin.ext (q4 q i.isLt)
      have e2 : q5 m q (i.val - 1) = j := Fin.ext (by rw [q4 q (by omega)]; omega)
      simpa only [D, q28, e1, e2] using this
    · have := hA0 i.val h1 (by omega)
      have e1 : q5 m q i.val = i := Fin.ext (q4 q i.isLt)
      have e2 : i = j := Fin.ext hA.symm
      simpa only [A, q29, e1, ← e2] using this
    · have e1 : q5 m q 0 = i := Fin.ext (by rw [q4 q (by omega)]; omega)
      have e2 : q5 m q (2 * m - 2) = j := Fin.ext (by rw [q4 q (by omega)]; omega)
      simpa only [α, q30, e1, e2] using hα
  · exact g1 (i, j) he

end OMA.SquareMarkedH1

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro a ha
  rcases Nat.even_or_odd a with ⟨m, q⟩ | hodd
  · have hm2 : a = 2 * m := by omega
    subst hm2
    by_cases h2 : m = 2
    · subst h2
      exact OMA.SquareMarkedH1.q19
    · exact OMA.SquareMarkedH1.q18 m (by omega)
  · exact OMA.SquareMarkedH1.q20 a ha hodd
