import OMAStatements.S_mo_247416
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.Sign

/-!
# Proof of mo-247416: When two marked-edge characteristic polynomials agree

Part 1 establishes the general rank-two determinant update identity over any
commutative ring by expanding via `Matrix.det_apply`. For each permutation,
at most two factors depend on `x`, yielding a quadratic expression whose `x^2`
coefficient comes precisely from permutations swapping `u` and `v`; reindexing
those permutations by `Equiv.Perm.ofSubtype` multiplied by `Equiv.swap u v`
gives `- minor A u v`.

Part 2 exhibits the six-vertex tree with edges `(0,3), (0,4), (0,5), (1,2), (2,5)`.
It is connected, has edges `(2,5)` and `(0,4)`, has no automorphism mapping `2`
to `0` or `4` (by neighbor counts: `deg 2 = 2`, `deg 0 = 3`, `deg 4 = 1`), and
has identical marked-edge characteristic polynomials for `(2,5)` and `(0,4)` by
Part 1 together with direct verification of the complementary principal minors
and edge-deleted determinants.
-/

namespace OMA.S_mo_247416

open Matrix

private lemma quad_update {R : Type} [CommRing R] (a b x : R) (p q : Prop)
    [Decidable p] [Decidable q] :
    (a + if p then x else 0) * (b + if q then x else 0) =
      a * b +
        x * ((a + if p then 1 else 0) * (b + if q then 1 else 0) - a * b -
          if p ∧ q then 1 else 0) +
        x ^ 2 * (if p ∧ q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> ring

private lemma sum_swap_eq_neg_minor {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (u v : V) (huv : u ≠ v) :
    ∑ σ : Equiv.Perm V,
      Equiv.Perm.sign σ •
        (if σ u = v ∧ σ v = u then
          ∏ i ∈ (Finset.univ.erase u).erase v, A (σ i) i
        else 0) = - minor A u v := by
  let P : V → Prop := fun i => ¬ (i = u ∨ i = v)
  have hmem : ∀ i : V, i ∈ (Finset.univ.erase u).erase v ↔ P i := by
    intro i
    simp [P, not_or, and_comm]
  let e : Equiv.Perm {i : V // P i} ≃ {σ : Equiv.Perm V // σ u = v ∧ σ v = u} :=
    { toFun := fun τ =>
        ⟨Equiv.Perm.ofSubtype τ * Equiv.swap u v, by
          constructor
          · simp [Equiv.Perm.ofSubtype_apply_of_not_mem, P]
          · simp [Equiv.Perm.ofSubtype_apply_of_not_mem, P]⟩
      invFun := fun σ =>
        (σ.1 * Equiv.swap u v).subtypePerm (by
          intro i
          simp only [P, not_or, Equiv.Perm.coe_mul, Function.comp_apply]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun h => ?_, fun h => ?_⟩
            · subst h
              exact h1 (by simp [σ.2.2])
            · subst h
              exact h2 (by simp [σ.2.1])
          · rintro ⟨hiu, hiv⟩
            have hsw : Equiv.swap u v i = i := Equiv.swap_apply_of_ne_of_ne hiu hiv
            rw [hsw]
            exact ⟨fun h => hiv (σ.1.injective (h.trans σ.2.2.symm)),
              fun h => hiu (σ.1.injective (h.trans σ.2.1.symm))⟩)
      left_inv := fun τ => by
        ext ⟨i, hi⟩
        simp
      right_inv := fun σ => by
        ext i
        by_cases hiu : i = u
        · subst hiu
          simp [Equiv.Perm.ofSubtype_apply_of_not_mem, P, σ.2.1]
        · by_cases hiv : i = v
          · subst hiv
            simp [Equiv.Perm.ofSubtype_apply_of_not_mem, P, σ.2.2]
          · have hi : P i := by simp [P, hiu, hiv]
            simp [Equiv.swap_apply_of_ne_of_ne hiu hiv,
              Equiv.Perm.ofSubtype_apply_of_mem _ hi] }
  let f : Equiv.Perm V → R := fun σ =>
    Equiv.Perm.sign σ • ∏ i ∈ (Finset.univ.erase u).erase v, A (σ i) i
  have h1 :
      ∑ σ : Equiv.Perm V,
        Equiv.Perm.sign σ •
          (if σ u = v ∧ σ v = u then
            ∏ i ∈ (Finset.univ.erase u).erase v, A (σ i) i
          else 0) =
      ∑ σ : {σ : Equiv.Perm V // σ u = v ∧ σ v = u}, f σ.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun σ : Equiv.Perm V => σ u = v ∧ σ v = u)
      (by intro σ; simp) f]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp [f]
  rw [h1]
  simp only [minor, Matrix.det_apply, ← Finset.sum_neg_distrib]
  symm
  refine Fintype.sum_equiv e
    (fun τ => -(Equiv.Perm.sign τ • ∏ i : {i : V // P i}, (A.toSquareBlockProp P) (τ i) i))
    (fun σ => f σ.1) fun τ => ?_
  have hsign : Equiv.Perm.sign (e τ).1 = - Equiv.Perm.sign τ := by
    change Equiv.Perm.sign (Equiv.Perm.ofSubtype τ * Equiv.swap u v) = - Equiv.Perm.sign τ
    rw [map_mul, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_swap huv]
    simp
  have hprod :
      ∏ i ∈ (Finset.univ.erase u).erase v, A ((e τ).1 i) i =
        ∏ i : {i : V // P i}, (A.toSquareBlockProp P) (τ i) i := by
    let g : V → R := fun i => A ((e τ).1 i) i
    calc
      ∏ i ∈ (Finset.univ.erase u).erase v, g i
          = ∏ i : {i : V // P i}, g i.1 :=
            Finset.prod_subtype ((Finset.univ.erase u).erase v) hmem g
      _ = ∏ i : {i : V // P i}, (A.toSquareBlockProp P) (τ i) i := by
            refine Finset.prod_congr rfl fun i _ => ?_
            have hiu : i.1 ≠ u := fun h => i.2 (Or.inl h)
            have hiv : i.1 ≠ v := fun h => i.2 (Or.inr h)
            change A ((Equiv.Perm.ofSubtype τ * Equiv.swap u v) i.1) i.1 = A (τ i).1 i.1
            simp [Equiv.swap_apply_of_ne_of_ne hiu hiv, Equiv.Perm.ofSubtype_apply_of_mem _ i.2]
  simp only [f, hsign, hprod, Units.neg_smul]

private lemma part1 (V R : Type) [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (u v : V) (x : R) (huv : u ≠ v) :
    (marked A u v x).det =
      A.det + x * ((marked A u v 1).det - A.det + minor A u v) -
        x ^ 2 * minor A u v := by
  let S : Finset V := (Finset.univ.erase u).erase v
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hprod_marked : ∀ (y : R) (σ : Equiv.Perm V),
      ∏ i : V, marked A u v y (σ i) i =
        (A (σ u) u + if σ u = v then y else 0) *
        (A (σ v) v + if σ v = u then y else 0) *
        ∏ i ∈ S, A (σ i) i := by
    intro y σ
    have hsplit : ∏ i : V, marked A u v y (σ i) i =
        marked A u v y (σ u) u * (marked A u v y (σ v) v *
          ∏ i ∈ S, marked A u v y (σ i) i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
    rw [hsplit, ← mul_assoc]
    have hu : marked A u v y (σ u) u = A (σ u) u + if σ u = v then y else 0 := by
      simp [marked, huv]
    have hv : marked A u v y (σ v) v = A (σ v) v + if σ v = u then y else 0 := by
      simp [marked, huv.symm]
    have hS : ∏ i ∈ S, marked A u v y (σ i) i = ∏ i ∈ S, A (σ i) i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i ≠ v ∧ i ≠ u := by
        simpa [S, Finset.mem_erase] using hi
      simp [marked, hi'.1, hi'.2]
    rw [hu, hv, hS]
  have hprod_A : ∀ σ : Equiv.Perm V,
      ∏ i : V, A (σ i) i =
        A (σ u) u * A (σ v) v * ∏ i ∈ S, A (σ i) i := by
    intro σ
    have h := hprod_marked 0 σ
    simpa [marked] using h
  have hterm : ∀ σ : Equiv.Perm V,
      ∏ i : V, marked A u v x (σ i) i =
        (∏ i : V, A (σ i) i) +
          x * ((∏ i : V, marked A u v 1 (σ i) i) - (∏ i : V, A (σ i) i) -
            if σ u = v ∧ σ v = u then ∏ i ∈ S, A (σ i) i else 0) +
          x ^ 2 * (if σ u = v ∧ σ v = u then ∏ i ∈ S, A (σ i) i else 0) := by
    intro σ
    rw [hprod_marked x σ, hprod_marked 1 σ, hprod_A σ,
      quad_update (A (σ u) u) (A (σ v) v) x (σ u = v) (σ v = u)]
    by_cases h : σ u = v ∧ σ v = u <;> simp [h] <;> ring
  have hdet :
      (marked A u v x).det =
        A.det +
          x * ((marked A u v 1).det - A.det -
            ∑ σ : Equiv.Perm V, Equiv.Perm.sign σ •
              if σ u = v ∧ σ v = u then ∏ i ∈ S, A (σ i) i else 0) +
          x ^ 2 * (∑ σ : Equiv.Perm V, Equiv.Perm.sign σ •
            if σ u = v ∧ σ v = u then ∏ i ∈ S, A (σ i) i else 0) := by
    simp only [Matrix.det_apply]
    have hsum :
        ∑ σ : Equiv.Perm V, Equiv.Perm.sign σ • ∏ i : V, marked A u v x (σ i) i =
        (∑ σ : Equiv.Perm V, Equiv.Perm.sign σ • ∏ i : V, A (σ i) i) +
          (∑ σ : Equiv.Perm V, Equiv.Perm.sign σ •
            (x * ((∏ i : V, marked A u v 1 (σ i) i) - (∏ i : V, A (σ i) i) -
              if σ u = v ∧ σ v = u then ∏ i ∈ S, A (σ i) i else 0))) +
          ∑ σ : Equiv.Perm V, Equiv.Perm.sign σ •
            (x ^ 2 * (if σ u = v ∧ σ v = u then ∏ i ∈ S, A (σ i) i else 0)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hterm σ, smul_add, smul_add]
    rw [hsum]
    have hmid :
        ∑ σ : Equiv.Perm V,
          Equiv.Perm.sign σ •
            (x * ((∏ i : V, marked A u v 1 (σ i) i) - (∏ i : V, A (σ i) i) -
              if σ u = v ∧ σ v = u then ∏ i ∈ S, A (σ i) i else 0)) =
        x * ((∑ σ : Equiv.Perm V, Equiv.Perm.sign σ • ∏ i : V, marked A u v 1 (σ i) i) -
          (∑ σ : Equiv.Perm V, Equiv.Perm.sign σ • ∏ i : V, A (σ i) i) -
          ∑ σ : Equiv.Perm V, Equiv.Perm.sign σ •
            if σ u = v ∧ σ v = u then ∏ i ∈ S, A (σ i) i else 0) := by
      simp only [Units.smul_def, zsmul_eq_mul, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    have hhi :
        ∑ σ : Equiv.Perm V,
          Equiv.Perm.sign σ •
            (x ^ 2 * (if σ u = v ∧ σ v = u then ∏ i ∈ S, A (σ i) i else 0)) =
        x ^ 2 * ∑ σ : Equiv.Perm V, Equiv.Perm.sign σ •
          if σ u = v ∧ σ v = u then ∏ i ∈ S, A (σ i) i else 0 := by
      simp only [Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [hmid, hhi]
  rw [hdet, sum_swap_eq_neg_minor A u v huv]
  ring

private def adj6 (i j : Fin 6) : Bool :=
  (i == 0 && (j == 3 || j == 4 || j == 5)) ||
  (j == 0 && (i == 3 || i == 4 || i == 5)) ||
  (i == 2 && (j == 1 || j == 5)) ||
  (j == 2 && (i == 1 || i == 5))

private def G6 : SimpleGraph (Fin 6) where
  Adj i j := adj6 i j = true
  symm := ⟨fun i j => by revert i j; decide⟩
  loopless := ⟨fun i => by revert i; decide⟩

private instance : DecidableRel G6.Adj :=
  fun i j => inferInstanceAs (Decidable (adj6 i j = true))

private lemma G6_connected : G6.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 6, G6.Reachable w 0 := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact (SimpleGraph.Adj.reachable (by decide : G6.Adj 1 2)).trans
        ((SimpleGraph.Adj.reachable (by decide : G6.Adj 2 5)).trans
          (SimpleGraph.Adj.reachable (by decide : G6.Adj 5 0)))
    · exact (SimpleGraph.Adj.reachable (by decide : G6.Adj 2 5)).trans
        (SimpleGraph.Adj.reachable (by decide : G6.Adj 5 0))
    · exact SimpleGraph.Adj.reachable (by decide : G6.Adj 3 0)
    · exact SimpleGraph.Adj.reachable (by decide : G6.Adj 4 0)
    · exact SimpleGraph.Adj.reachable (by decide : G6.Adj 5 0)
  exact (h0 u).trans (h0 v).symm

private lemma G6_aut_ne (σ : G6 ≃g G6) : σ 2 ≠ 0 ∧ σ 2 ≠ 4 := by
  constructor
  · intro h
    have h3 : G6.Adj 2 (σ.symm 3) := by
      have : G6.Adj (σ 2) (σ (σ.symm 3)) := by rw [h, σ.apply_symm_apply]; decide
      exact σ.map_rel_iff.mp this
    have h4 : G6.Adj 2 (σ.symm 4) := by
      have : G6.Adj (σ 2) (σ (σ.symm 4)) := by rw [h, σ.apply_symm_apply]; decide
      exact σ.map_rel_iff.mp this
    have h5 : G6.Adj 2 (σ.symm 5) := by
      have : G6.Adj (σ 2) (σ (σ.symm 5)) := by rw [h, σ.apply_symm_apply]; decide
      exact σ.map_rel_iff.mp this
    have h2n : ∀ x : Fin 6, G6.Adj 2 x → x = 1 ∨ x = 5 := by decide
    rcases h2n _ h3 with ha | ha <;> rcases h2n _ h4 with hb | hb <;> rcases h2n _ h5 with hc | hc
    · exact absurd (σ.symm.injective (ha.trans hb.symm)) (by decide)
    · exact absurd (σ.symm.injective (ha.trans hb.symm)) (by decide)
    · exact absurd (σ.symm.injective (ha.trans hc.symm)) (by decide)
    · exact absurd (σ.symm.injective (hb.trans hc.symm)) (by decide)
    · exact absurd (σ.symm.injective (hb.trans hc.symm)) (by decide)
    · exact absurd (σ.symm.injective (ha.trans hc.symm)) (by decide)
    · exact absurd (σ.symm.injective (ha.trans hb.symm)) (by decide)
    · exact absurd (σ.symm.injective (ha.trans hb.symm)) (by decide)
  · intro h
    have h1 : G6.Adj 4 (σ 1) := by
      rw [← h]
      exact σ.map_rel_iff.mpr (by decide : G6.Adj 2 1)
    have h5 : G6.Adj 4 (σ 5) := by
      rw [← h]
      exact σ.map_rel_iff.mpr (by decide : G6.Adj 2 5)
    have h4n : ∀ x : Fin 6, G6.Adj 4 x → x = 0 := by decide
    have e1 := h4n _ h1
    have e5 := h4n _ h5
    exact absurd (σ.injective (e1.trans e5.symm)) (by decide)

private lemma G6_minor_eq {R : Type} [CommRing R] (t : R) :
    minor (charMatrix G6 t) 2 5 = minor (charMatrix G6 t) 0 4 := by
  let e1 : {i : Fin 6 // ¬ (i = 2 ∨ i = 5)} ≃ Fin 4 :=
    { toFun := fun ⟨i, _⟩ => match i with
        | 0 => 0 | 3 => 1 | 4 => 2 | 1 => 3 | _ => 0
      invFun := fun j => match j with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨3, by decide⟩
        | 2 => ⟨4, by decide⟩ | 3 => ⟨1, by decide⟩
      left_inv := by
        rintro ⟨i, hi⟩
        fin_cases i <;> first | exact absurd (Or.inl rfl) hi | exact absurd (Or.inr rfl) hi | rfl
      right_inv := by intro j; fin_cases j <;> rfl }
  let e2 : {i : Fin 6 // ¬ (i = 0 ∨ i = 4)} ≃ Fin 4 :=
    { toFun := fun ⟨i, _⟩ => match i with
        | 2 => 0 | 1 => 1 | 5 => 2 | 3 => 3 | _ => 0
      invFun := fun j => match j with
        | 0 => ⟨2, by decide⟩ | 1 => ⟨1, by decide⟩
        | 2 => ⟨5, by decide⟩ | 3 => ⟨3, by decide⟩
      left_inv := by
        rintro ⟨i, hi⟩
        fin_cases i <;> first | exact absurd (Or.inl rfl) hi | exact absurd (Or.inr rfl) hi | rfl
      right_inv := by intro j; fin_cases j <;> rfl }
  simp only [minor]
  rw [← Matrix.det_reindex_self e1, ← Matrix.det_reindex_self e2]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlockProp,
      charMatrix, G6, adj6, e1, e2, Equiv.coe_fn_symm_mk] <;>
    simp

private lemma det_star4 {R : Type} [CommRing R] (t : R) :
    (!![t, 0, 0, -1;
        0, t, 0, -1;
        0, 0, t, -1;
        -1, -1, -1, t] : Matrix (Fin 4) (Fin 4) R).det = t ^ 4 - 3 * t ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

private lemma det_path5 {R : Type} [CommRing R] (t : R) :
    (!![t, -1, 0, 0, 0;
        -1, t, -1, 0, 0;
        0, -1, t, -1, 0;
        0, 0, -1, t, -1;
        0, 0, 0, -1, t] : Matrix (Fin 5) (Fin 5) R).det = t ^ 5 - 4 * t ^ 3 + 3 * t := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

private lemma G6_del25_det {R : Type} [CommRing R] (t : R) :
    (marked (charMatrix G6 t) 2 5 1).det = t ^ 6 - 4 * t ^ 4 + 3 * t ^ 2 := by
  let e : Fin 6 ≃ Fin 2 ⊕ Fin 4 :=
    { toFun := fun i => match i with
        | 1 => Sum.inl 0 | 2 => Sum.inl 1
        | 3 => Sum.inr 0 | 4 => Sum.inr 1 | 5 => Sum.inr 2 | 0 => Sum.inr 3
      invFun := fun s => match s with
        | Sum.inl 0 => 1 | Sum.inl 1 => 2
        | Sum.inr 0 => 3 | Sum.inr 1 => 4 | Sum.inr 2 => 5 | Sum.inr 3 => 0
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  rw [← Matrix.det_reindex_self e]
  have hM : Matrix.reindex e e (marked (charMatrix G6 t) 2 5 1) =
      Matrix.fromBlocks
        (!![t, -1; -1, t] : Matrix (Fin 2) (Fin 2) R)
        (0 : Matrix (Fin 2) (Fin 4) R)
        (0 : Matrix (Fin 4) (Fin 2) R)
        (!![t, 0, 0, -1; 0, t, 0, -1; 0, 0, t, -1; -1, -1, -1, t] : Matrix (Fin 4) (Fin 4) R) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [e, marked, charMatrix, G6, adj6]
  rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, det_star4]
  simp
  ring

private lemma G6_del04_det {R : Type} [CommRing R] (t : R) :
    (marked (charMatrix G6 t) 0 4 1).det = t ^ 6 - 4 * t ^ 4 + 3 * t ^ 2 := by
  let e : Fin 6 ≃ Fin 1 ⊕ Fin 5 :=
    { toFun := fun i => match i with
        | 4 => Sum.inl 0
        | 1 => Sum.inr 0 | 2 => Sum.inr 1 | 5 => Sum.inr 2 | 0 => Sum.inr 3 | 3 => Sum.inr 4
      invFun := fun s => match s with
        | Sum.inl 0 => 4
        | Sum.inr 0 => 1 | Sum.inr 1 => 2 | Sum.inr 2 => 5 | Sum.inr 3 => 0 | Sum.inr 4 => 3
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  rw [← Matrix.det_reindex_self e]
  have hM : Matrix.reindex e e (marked (charMatrix G6 t) 0 4 1) =
      Matrix.fromBlocks
        (!![t] : Matrix (Fin 1) (Fin 1) R)
        (0 : Matrix (Fin 1) (Fin 5) R)
        (0 : Matrix (Fin 5) (Fin 1) R)
        (!![t, -1, 0, 0, 0;
            -1, t, -1, 0, 0;
            0, -1, t, -1, 0;
            0, 0, -1, t, -1;
            0, 0, 0, -1, t] : Matrix (Fin 5) (Fin 5) R) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [e, marked, charMatrix, G6, adj6]
  rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one, det_path5]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
  ring

end OMA.S_mo_247416

theorem OMA.solution : type_of% @OMA.S_mo_247416.main := by
  refine ⟨fun V R _ _ _ A u v x huv => OMA.S_mo_247416.part1 V R A u v x huv, ?_⟩
  refine ⟨OMA.S_mo_247416.G6, OMA.S_mo_247416.G6_connected, by decide, by decide, ?_,
    OMA.S_mo_247416.G6_aut_ne⟩
  intro R _ t x
  rw [OMA.S_mo_247416.part1 (Fin 6) R (OMA.S_mo_247416.charMatrix OMA.S_mo_247416.G6 t) 2 5 x
      (by decide),
    OMA.S_mo_247416.part1 (Fin 6) R (OMA.S_mo_247416.charMatrix OMA.S_mo_247416.G6 t) 0 4 x
      (by decide),
    OMA.S_mo_247416.G6_minor_eq t,
    OMA.S_mo_247416.G6_del25_det t,
    OMA.S_mo_247416.G6_del04_det t]
