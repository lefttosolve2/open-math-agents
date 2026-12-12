import OMAReductions.R_opg_3_edge_coloring_conjecture_R1_H2_R1

/-!
A pentagon in a cubic graph with a nowhere-zero four-flow contains an edge
whose signed residue modulo four occurs just once around the pentagon. A
circulation around the pentagon makes exactly that residue zero. Tutte's
integer flow lifting theorem then supplies an actual four-flow off this edge.
The first hypothesis asks only for the integer circulation form of the
lifting theorem. The other hypothesis has girth at least six.
-/

namespace OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R2

open OMA.S_opg_3_edge_coloring_conjecture
open OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1

private theorem unique_residue :
    ∀ c : Fin 5 → ZMod 4, (∀ i, c i ≠ c (i + 1)) →
      ∃ i, ∀ j, c j = c i → j = i := by
  intro c h
  by_contra! noUnique
  have nonNeighbor : ∀ i j : Fin 5, j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      j = i + 2 ∨ j = i + 3 := by decide
  have repeats (i : Fin 5) : c (i + 2) = c i ∨ c (i + 3) = c i := by
    obtain ⟨j, heq, hne⟩ := noUnique i
    have hnext : j ≠ i + 1 := by
      rintro rfl
      exact h i heq.symm
    have hprev : i ≠ j + 1 := by
      intro eq
      exact h j (eq ▸ heq)
    obtain rfl | rfl := nonNeighbor i j hne hnext hprev
    · exact Or.inl heq
    · exact Or.inr heq
  have h01 : c 0 ≠ c 1 := h 0
  have h12 : c 1 ≠ c 2 := h 1
  have h23 : c 2 ≠ c 3 := h 2
  have h34 : c 3 ≠ c 4 := h 3
  have h40 : c 4 ≠ c 0 := h 4
  have r0 : c 2 = c 0 ∨ c 3 = c 0 := repeats 0
  have r1 : c 3 = c 1 ∨ c 4 = c 1 := repeats 1
  have r2 : c 4 = c 2 ∨ c 0 = c 2 := repeats 2
  have r3 : c 0 = c 3 ∨ c 1 = c 3 := repeats 3
  have r4 : c 1 = c 4 ∨ c 2 = c 4 := repeats 4
  grind

private theorem small_zero_residue (n : ℤ) (h : |n| < 4) : (n : ZMod 4) = 0 ↔ n = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, abs_lt] at *
  omega

private theorem shift_pentagon (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (hdeg : ∀ v, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (f : E → ℤ) (hf : ∀ d, 0 < |f d| ∧ |f d| < 4) (hfCons : IsConservative src tgt f)
    (p : Fin 5 ↪ V) (hp : ∀ i, (underlying src tgt).Adj (p i) (p (i + 1))) :
    ∃ e : E, ∃ g : E → ℤ, IsConservative src tgt g ∧
      (g e : ZMod 4) = 0 ∧ ∀ d, d ≠ e → (g d : ZMod 4) ≠ 0 := by
  classical
  have hNext : ∀ i : Fin 5, i ≠ i + 1 := by decide
  have hex (i : Fin 5) : ∃ e : E,
      (src e = p i ∧ tgt e = p (i + 1)) ∨ (src e = p (i + 1) ∧ tgt e = p i) := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp (hp i) with ⟨_, ⟨e, he⟩ | ⟨e, he⟩⟩
    · exact ⟨e, Or.inl he⟩
    · exact ⟨e, Or.inr he⟩
  choose ed hed using hex
  have hEnds (i : Fin 5) : s(src (ed i), tgt (ed i)) = s(p i, p (i + 1)) := by
    rcases hed i with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simp [hs, ht]
    · rw [hs, ht, Sym2.eq_swap]
  have hInj : Function.Injective ed := by
    intro i j heq
    have h := (hEnds i).symm.trans ((congrArg (fun e => s(src e, tgt e)) heq).trans (hEnds j))
    rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
    · exact p.injective h₁
    · have hbad : ∀ k : Fin 5, k ≠ (k + 1) + 1 := by decide
      exact (hbad i ((p.injective h₁).trans (congrArg (fun k : Fin 5 => k + 1) (p.injective h₂)).symm)).elim
  let sign (i : Fin 5) : ℤ := if src (ed i) = p i then 1 else -1
  let signed (i : Fin 5) : ℤ := sign i * f (ed i)
  have hColor (i : Fin 5) : (signed i : ZMod 4) ≠ (signed (i + 1) : ZMod 4) := by
    have hd := cubic_two_edge_diff V E src tgt hdeg f hf hfCons (p i) (p (i + 1))
      (p ((i + 1) + 1)) (fun h => hNext i (p.injective h)) (fun h => hNext (i + 1) (p.injective h))
      (ed i) (ed (i + 1)) (fun h => hNext i (hInj h)) (hed i) (hed (i + 1))
    change 0 < |signed (i + 1) - signed i| ∧ |signed (i + 1) - signed i| < 4 at hd
    intro heq
    have hz : ((signed (i + 1) - signed i : ℤ) : ZMod 4) = 0 := by
      rw [Int.cast_sub, heq, sub_self]
    have hz' := (small_zero_residue _ hd.2).mp hz
    simpa [hz'] using hd.1
  obtain ⟨k, hk⟩ := unique_residue (fun i => (signed i : ZMod 4)) hColor
  let rim (d : E) : ℤ := ∑ i : Fin 5, if d = ed i then sign i else 0
  have rimNet (v : V) :
      (∑ d : E, ((if tgt d = v then (1 : ℤ) else 0) -
        (if src d = v then 1 else 0)) * rim d) = 0 := by
    simp only [rim, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (i : Fin 5) := dir_edge_net V E src tgt (p i) (p (i + 1))
      (fun h => hNext i (p.injective h)) (ed i) (hed i) v
    simp_rw [show ∀ i : Fin 5, (∑ d : E, ((if tgt d = v then (1 : ℤ) else 0) -
      (if src d = v then 1 else 0)) * (if d = ed i then sign i else 0)) =
        (if p (i + 1) = v then 1 else 0) - (if p i = v then 1 else 0) from hterm]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (if p 1 = v then (1 : ℤ) else 0) - (if p 0 = v then 1 else 0) +
      (((if p 2 = v then 1 else 0) - (if p 1 = v then 1 else 0)) +
      (((if p 3 = v then 1 else 0) - (if p 2 = v then 1 else 0)) +
      (((if p 4 = v then 1 else 0) - (if p 3 = v then 1 else 0)) +
      ((if p 0 = v then 1 else 0) - (if p 4 = v then 1 else 0))))) = 0
    ring
  let g (d : E) : ℤ := f d - signed k * rim d
  have hgCons : IsConservative src tgt g := by
    apply (isConservative_iff V E src tgt _).mpr
    intro v
    have hfNet := (isConservative_iff V E src tgt _).mp hfCons v
    calc
      _ = (∑ d : E, ((if tgt d = v then (1 : ℤ) else 0) - (if src d = v then 1 else 0)) * f d) -
          signed k * (∑ d : E, ((if tgt d = v then (1 : ℤ) else 0) - (if src d = v then 1 else 0)) * rim d) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by dsimp [g]; ring
      _ = 0 := by rw [hfNet, rimNet, mul_zero, sub_zero]
  have onRim (i : Fin 5) : rim (ed i) = sign i := by
    unfold rim
    rw [Finset.sum_eq_single i (fun j _ hji => if_neg (fun h => hji (hInj h).symm)) (by simp)]
    simp
  have rimColor (i : Fin 5) : (g (ed i) : ZMod 4) = 0 ↔
      (signed i : ZMod 4) = (signed k : ZMod 4) := by
    change ((f (ed i) - signed k * rim (ed i) : ℤ) : ZMod 4) = 0 ↔ _
    rw [onRim]
    by_cases hs : src (ed i) = p i
    · simp [signed, sign, hs, sub_eq_zero]
    · simp [signed, sign, hs, neg_eq_iff_add_eq_zero, sub_neg_eq_add]
  refine ⟨ed k, g, hgCons, (rimColor k).2 rfl, ?_⟩
  intro d hd hz
  by_cases hout : ∃ i, d = ed i
  · obtain ⟨i, rfl⟩ := hout
    exact hd (congrArg ed (hk i ((rimColor i).1 hz)))
  · have hzero : rim d = 0 := Finset.sum_eq_zero fun i _ => if_neg (fun h => hout ⟨i, h⟩)
    have hcast : (f d : ZMod 4) = 0 := by simpa [g, hzero] using hz
    exact (abs_pos.mp (hf d).1) ((small_zero_residue _ (hf d).2).mp hcast)

/-- Bounded representatives of an integral circulation modulo four. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (f : E → ℤ), IsConservative src tgt f →
    ∃ g : E → ℤ, IsConservative src tgt g ∧
      ∀ e, |g e| < 4 ∧ (g e : ZMod 4) = (f e : ZMod 4)

/-- The remaining case, with no cycle of length less than six. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    ¬ (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ src e₁ ≠ tgt e₁ ∧
      ((src e₂ = src e₁ ∧ tgt e₂ = tgt e₁) ∨ (src e₂ = tgt e₁ ∧ tgt e₂ = src e₁))) →
    (underlying src tgt).CliqueFree 3 →
    ¬ (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) →
    ¬ (∃ p : Fin 5 ↪ V, ∀ i, (underlying src tgt).Adj (p i) (p (i + 1))) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ e : E, ∃ g : E → ℤ, g e = 0 ∧ (∀ d, d ≠ e → 0 < |g d| ∧ |g d| < 4) ∧
        IsConservative src tgt g

theorem main : H1 → H2 → OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1.H2 := by
  intro lift rest V E _ _ _ src tgt connected card degree simple triangle square flow
  by_cases pentagon : ∃ p : Fin 5 ↪ V, ∀ i, (underlying src tgt).Adj (p i) (p (i + 1))
  · obtain ⟨p, hp⟩ := pentagon
    obtain ⟨f, bounds, conservative⟩ := flow
    obtain ⟨e, g, gCons, ge, gd⟩ := shift_pentagon V E src tgt degree f bounds conservative p hp
    obtain ⟨h, hCons, hh⟩ := lift V E src tgt g gCons
    refine ⟨e, h, (small_zero_residue _ (hh e).1).mp ((hh e).2.trans ge), ?_, hCons⟩
    intro d hd
    refine ⟨abs_pos.mpr ?_, (hh d).1⟩
    intro hz
    exact gd d hd ((hh d).2.symm.trans (by simp [hz]))
  · exact rest V E src tgt connected card degree simple triangle square pentagon flow

end OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R2
