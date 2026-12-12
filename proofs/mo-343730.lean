import OMAStatements.S_mo_343730

-- Crux. For every m r k : Nat, polyPowCoeff m r k equals
-- Fintype.card {v : Fin r → Fin m // (∑ i : Fin r, (v i).val) = k}.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_343730
open scoped BigOperators

private theorem sumNat_eq_sum_range (f : Nat → Nat) (n : Nat) :
    sumNat f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, Finset.sum_range_succ, ih]

private def tupleDegree {m r : Nat} (v : Fin r → Fin m) : Nat :=
  ∑ i, (v i).val

private abbrev DegreeFiber (m r k : Nat) :=
  {v : Fin r → Fin m // tupleDegree v = k}

private theorem tupleDegree_cons {m r : Nat} (a : Fin m) (v : Fin r → Fin m) :
    tupleDegree (Fin.cons a v) = a.val + tupleDegree v := by
  simp [tupleDegree, Fin.sum_univ_succ]

private def splitDegreeFiber (m r k : Nat) :
    DegreeFiber m (r + 1) k ≃
      (Σ a : Fin m, {v : Fin r → Fin m // a.val + tupleDegree v = k}) where
  toFun v := ⟨v.val 0, Fin.tail v.val, by
    rw [← tupleDegree_cons, Fin.cons_self_tail]
    exact v.property⟩
  invFun w := ⟨Fin.cons w.1 w.2.val, (tupleDegree_cons _ _).trans w.2.property⟩
  left_inv v := Subtype.ext (Fin.cons_self_tail v.val)
  right_inv w := by
    rcases w with ⟨a, v, hv⟩
    congr

private theorem headFiberCard {m r : Nat} (a : Fin m) (k : Nat) :
    Fintype.card {v : Fin r → Fin m // a.val + tupleDegree v = k} =
      if a.val ≤ k then Fintype.card (DegreeFiber m r (k - a.val)) else 0 := by
  split
  next ha =>
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro v
    omega
  next ha =>
    letI : IsEmpty {v : Fin r → Fin m // a.val + tupleDegree v = k} :=
      ⟨fun v => by have hv := v.property; omega⟩
    exact Fintype.card_of_isEmpty

private theorem coeff_eq_card (m r k : Nat) :
    polyPowCoeff m r k = Fintype.card (DegreeFiber m r k) := by
  induction r generalizing k with
  | zero =>
    rw [polyPowCoeff]
    split
    next hk =>
      subst k
      symm
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨Fin.elim0, by simp [tupleDegree]⟩, ?_⟩
      intro v
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    next hk =>
      letI : IsEmpty (DegreeFiber m 0 k) := ⟨fun v => by
        have hv := v.property
        simp [tupleDegree] at hv
        omega⟩
      exact Fintype.card_of_isEmpty.symm
  | succ r ih =>
    rw [polyPowCoeff, sumNat_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
      Fintype.card_congr (splitDegreeFiber m r k), Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro a _
    rw [headFiberCard, ih]

private theorem tupleDegree_rev_add {m r : Nat} (v : Fin r → Fin m) :
    tupleDegree (fun i => (v i).rev) + tupleDegree v = r * (m - 1) := by
  simp only [tupleDegree, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin r, (m - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := (v i).isLt
      rw [Fin.val_rev]
      omega
    _ = _ := by simp [nsmul_eq_mul]

private theorem tupleDegree_le {m r : Nat} (v : Fin r → Fin m) :
    tupleDegree v ≤ r * (m - 1) := by
  have h := tupleDegree_rev_add v
  omega

private theorem coeff_vanish {m r k : Nat} (hk : r * (m - 1) < k) :
    polyPowCoeff m r k = 0 := by
  rw [coeff_eq_card]
  letI : IsEmpty (DegreeFiber m r k) := ⟨fun v => by
    have hv := v.property
    have hle := tupleDegree_le v.val
    omega⟩
  exact Fintype.card_of_isEmpty

private theorem coeff_total (m r : Nat) :
    sumNat (polyPowCoeff m r) (r * (m - 1) + 1) = m ^ r := by
  let degree (v : Fin r → Fin m) : Fin (r * (m - 1) + 1) :=
    ⟨tupleDegree v, Nat.lt_succ_of_le (tupleDegree_le v)⟩
  let e : (Σ j : Fin (r * (m - 1) + 1), DegreeFiber m r j.val) ≃ (Fin r → Fin m) :=
    (Equiv.sigmaCongrRight fun j => Equiv.subtypeEquivRight fun v =>
      by simp [degree, Fin.ext_iff]).trans (Equiv.sigmaFiberEquiv degree)
  rw [sumNat_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp_rw [coeff_eq_card]
  rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

private theorem coeff_symmetric {m r k : Nat} (hk : k ≤ r * (m - 1)) :
    polyPowCoeff m r k = polyPowCoeff m r (r * (m - 1) - k) := by
  simp only [coeff_eq_card]
  apply Fintype.card_congr
  exact {
    toFun v := ⟨fun i => (v.val i).rev, by
      have hv := v.property
      have h := tupleDegree_rev_add v.val
      omega⟩
    invFun v := ⟨fun i => (v.val i).rev, by
      have hv := v.property
      have h := tupleDegree_rev_add v.val
      omega⟩
    left_inv v := Subtype.ext (funext fun i => Fin.rev_rev (v.val i))
    right_inv v := Subtype.ext (funext fun i => Fin.rev_rev (v.val i)) }

private theorem lineLattice_nondegenerate (d : Int) (hd : d ≥ 2) (a b : Int)
    (hw : ∀ w : Int × Int, lineLatticePair d (a, b) w = 0) : a = 0 ∧ b = 0 := by
  have h₁ : d * a + b = 0 := by simpa [lineLatticePair] using hw (1, 0)
  have h₂ : a + (2 - d) * b = 0 := by simpa [lineLatticePair] using hw (0, 1)
  have hb : ((d - 1) * (d - 1)) * b = 0 := by linear_combination h₁ - d * h₂
  have hd' : d - 1 ≠ 0 := by omega
  have hb' : b = 0 := (mul_eq_zero.mp hb).resolve_left (mul_ne_zero hd' hd')
  exact ⟨by simpa [hb'] using h₂, hb'⟩

private theorem comp3_involutive (a : Fin 3) : comp3 (comp3 a) = a := by
  apply Fin.ext
  change 2 - (2 - a.val) = a.val
  have ha := a.isLt
  omega

private theorem compMono_involutive (m : Mono4) : compMono (compMono m) = m := by
  rcases m with ⟨a, b, c, d⟩
  simp [compMono, comp3_involutive]

private theorem monoDeg_comp_add (m : Mono4) : monoDeg (compMono m) + monoDeg m = 8 := by
  rcases m with ⟨a, b, c, d⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  change (2 - a.val) + (2 - b.val) + (2 - c.val) + (2 - d.val) +
    (a.val + b.val + c.val + d.val) = 8
  omega

private theorem sumFin3_eq_sum {K : Type} [CommRing K] (f : Fin 3 → K) :
    sumFin3 f = ∑ i, f i := by
  rw [Fin.sum_univ_three]
  rfl

private theorem socle_nonzero {K : Type} [CommRing K] (f : Mono4 → K)
    (hf : ∀ m : Mono4, monoDeg m ≠ 4 → f m = 0)
    (hnz : ∃ m₀ : Mono4, f m₀ ≠ 0) :
    ∃ g : Mono4 → K,
      (∀ m : Mono4, monoDeg m ≠ 4 → g m = 0) ∧ soclePairing f g ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := hnz
  let g (m : Mono4) : K := if m = compMono m₀ then 1 else 0
  refine ⟨g, ?_, ?_⟩
  · have hdeg : monoDeg m₀ = 4 := by
      by_contra h
      exact hm₀ (hf m₀ h)
    have hcomp : monoDeg (compMono m₀) = 4 := by
      have h := monoDeg_comp_add m₀
      omega
    intro m hm
    have hne : m ≠ compMono m₀ := fun h => hm (h ▸ hcomp)
    simp [g, hne]
  · have term (m : Mono4) : f m * g (compMono m) = if m = m₀ then f m else 0 := by
      by_cases h : m = m₀
      · simp [g, h]
      · have hne : compMono m ≠ compMono m₀ := by
          intro he
          apply h
          simpa only [compMono_involutive] using congrArg compMono he
        simp [g, h, hne]
    suffices soclePairing f g = f m₀ by simpa only [this] using hm₀
    rcases m₀ with ⟨a, b, c, d⟩
    simp only [soclePairing, sumFin3_eq_sum, term, Prod.mk.injEq, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem OMA.solution : type_of% @OMA.S_mo_343730.main := by
  refine ⟨⟨?_, by decide⟩, ⟨by decide, by decide, by decide, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro d hd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, lineLattice_nondegenerate d hd⟩
    all_goals dsimp [lineLatticePair] <;> ring
  · intro d _
    have hbound : d - 1 - 1 = d - 2 := Nat.sub_sub d 1 1
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      exact coeff_vanish (m := d - 1) (r := 4) (by simpa only [hbound] using hk)
    · simpa only [jacDim, hbound] using coeff_total (d - 1) 4
    · intro k hk
      simpa only [jacDim, hbound] using
        (coeff_symmetric (m := d - 1) (r := 4) (k := k) (by simpa only [hbound] using hk))
  · intro T V11 V02 ivhs z02 h v γ
    exact h (ivhs v γ)
  · intro K _ f hf hnz
    exact socle_nonzero f hf hnz
  · intro K _ f₂ g₂ F₃
    simp
