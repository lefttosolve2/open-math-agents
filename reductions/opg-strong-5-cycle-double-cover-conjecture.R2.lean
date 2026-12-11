import OMAStatements.S_opg_strong_5_cycle_double_cover_conjecture
import Mathlib

/-!
Reduction of the strong `5`-cycle double cover conjecture
(`opg-strong-5-cycle-double-cover-conjecture`) by proving the cubic handshaking identity
`2 * |E| = 3 * |V|` (forcing `Even |V|`), discharging `|V| = 2` (the `3`-edge dipole multigraph,
where any circuit `C` has size `2` and extends to an explicit `5`-CDC using the three `2`-element
subsets plus two empty sets), and splitting `|V| = 4` (`H1`) from `6 ≤ |V|` (`H2`).
-/

namespace OMA.R_opg_strong_5_cycle_double_cover_conjecture_R2

open OMA.S_opg_strong_5_cycle_double_cover_conjecture

private lemma handshaking_cubic {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v, (Finset.univ.filter fun e => v ∈ ends e).card = 3) :
    2 * Fintype.card E = 3 * Fintype.card V := by
  have hdouble :
      ∑ v : V, (Finset.univ.filter fun e : E => v ∈ ends e).card =
      ∑ e : E, (Finset.univ.filter fun v : V => v ∈ ends e).card := by
    calc
      ∑ v : V, (Finset.univ.filter fun e : E => v ∈ ends e).card
          = ∑ v : V, ∑ e : E, if v ∈ ends e then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ e : E, ∑ v : V, if v ∈ ends e then 1 else 0 := Finset.sum_comm
      _ = ∑ e : E, (Finset.univ.filter fun v : V => v ∈ ends e).card := by
            apply Finset.sum_congr rfl
            intro e _
            rw [Finset.sum_boole, Nat.cast_id]
  have hlhs : ∑ v : V, (Finset.univ.filter fun e : E => v ∈ ends e).card = 3 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ => hcubic v), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hrhs : ∑ e : E, (Finset.univ.filter fun v : V => v ∈ ends e).card = 2 * Fintype.card E := by
    have heach : ∀ e : E, (Finset.univ.filter fun v : V => v ∈ ends e).card = 2 := by
      intro e
      have hnd := hloop e
      generalize hEq : ends e = p at hnd ⊢
      induction p using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hset : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
          ext v; simp [Sym2.mem_iff]
        rw [hset, Finset.card_pair hab]
    rw [Finset.sum_congr rfl (fun e _ => heach e), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

private lemma discharge_card_two {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v, (Finset.univ.filter fun e => v ∈ ends e).card = 3)
    (hV2 : Fintype.card V = 2) (C : Finset E) (hC : IsCircuit ends C) :
    ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
      (∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i := by
  have hE3 : Fintype.card E = 3 := by
    have hh := handshaking_cubic ends hloop hcubic
    omega
  let eqV : Fin 2 ≃ V := (Fintype.equivFinOfCardEq hV2).symm
  let u : V := eqV 0
  let w : V := eqV 1
  have huw : u ≠ w := fun h => absurd (eqV.injective h) (by decide)
  have hallV : ∀ x : V, x = u ∨ x = w := by
    intro x
    have hx : eqV (eqV.symm x) = x := eqV.apply_symm_apply x
    match h01 : eqV.symm x with
    | ⟨0, _⟩ => left; rw [← hx, h01]; rfl
    | ⟨1, _⟩ => right; rw [← hx, h01]; rfl
  have hends_all : ∀ e : E, ends e = s(u, w) := by
    intro e
    have hnd := hloop e
    generalize hEq : ends e = p at hnd ⊢
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      rcases hallV a with rfl | rfl <;> rcases hallV b with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hab
  have hisEven_iff : ∀ S : Finset E, IsEven ends S ↔ Even S.card := by
    intro S
    constructor
    · intro h
      have hu := h u
      have hfilt : S.filter (fun e => u ∈ ends e) = S := by
        ext e; simp [hends_all e]
      rwa [hfilt] at hu
    · intro hev v
      have hfilt : S.filter (fun e => v ∈ ends e) = S := by
        ext e
        rcases hallV v with rfl | rfl <;> simp [hends_all e]
      rwa [hfilt]
  have hCcard : C.card = 2 := by
    have hpos : 0 < C.card := Finset.card_pos.mpr hC.1
    have hle3 : C.card ≤ 3 := by simpa [hE3] using Finset.card_le_univ C
    have hev : Even C.card := (hisEven_iff C).mp hC.2.1
    obtain ⟨m, hm⟩ := hev
    omega
  obtain ⟨e₀, e₁, he01, hCeq⟩ := Finset.card_eq_two.mp hCcard
  have hex_e2 : ∃ e₂ : E, e₂ ≠ e₀ ∧ e₂ ≠ e₁ := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset E) ⊆ {e₀, e₁} := by
      intro e _
      by_cases h0 : e = e₀
      · simp [h0]
      · simp [hno e h0]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, hE3, Finset.card_pair he01] at hle
    omega
  obtain ⟨e₂, he20, he21⟩ := hex_e2
  have hallE : ∀ e : E, e = e₀ ∨ e = e₁ ∨ e = e₂ := by
    intro e
    by_contra hnone
    push Not at hnone
    have h4 : ({e, e₀, e₁, e₂} : Finset E).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair he21.symm]
      · simp [he01, he20.symm]
      · simp [hnone.1, hnone.2.1, hnone.2.2]
    have hle := Finset.card_le_univ ({e, e₀, e₁, e₂} : Finset E)
    rw [h4, hE3] at hle
    omega
  let D : Fin 5 → Finset E := ![{e₀, e₁}, {e₀, e₂}, {e₁, e₂}, ∅, ∅]
  refine ⟨D, ?_, ?_, ⟨0, by simp [D, hCeq]⟩⟩
  · intro i
    rw [hisEven_iff]
    fin_cases i
    · simp [D, Finset.card_pair he01]
    · simp [D, Finset.card_pair he20.symm]
    · simp [D, Finset.card_pair he21.symm]
    · simp [D]
    · simp [D]
  · intro e
    rcases hallE e with he | he | he
    · rw [he]
      have hfilt : Finset.univ.filter (fun i : Fin 5 => e₀ ∈ D i) = {0, 1} := by
        ext i; fin_cases i <;> simp [D, he01, he20.symm]
      rw [hfilt]; decide
    · rw [he]
      have hfilt : Finset.univ.filter (fun i : Fin 5 => e₁ ∈ D i) = {0, 2} := by
        ext i; fin_cases i <;> simp [D, he01.symm, he21.symm]
      rw [hfilt]; decide
    · rw [he]
      have hfilt : Finset.univ.filter (fun i : Fin 5 => e₂ ∈ D i) = {1, 2} := by
        ext i; fin_cases i <;> simp [D, he20, he21]
      rw [hfilt]; decide

/-- Smallest remaining cubic order `|V| = 4` (`|E| = 6`) for the strong `5`-cycle double cover
conjecture. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    Fintype.card V = 4 → Fintype.card E = 6 →
    (∀ e, ¬ (ends e).IsDiag) →
    (∀ v, (Finset.univ.filter fun e => v ∈ ends e).card = 3) → Bridgeless ends →
    ∀ C : Finset E, IsCircuit ends C →
      ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
        (∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i

/-- Higher even cubic orders `6 ≤ |V|` (`Even |V|`, `2 * |E| = 3 * |V|`) for the strong
`5`-cycle double cover conjecture. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    6 ≤ Fintype.card V → Even (Fintype.card V) → 2 * Fintype.card E = 3 * Fintype.card V →
    (∀ e, ¬ (ends e).IsDiag) →
    (∀ v, (Finset.univ.filter fun e => v ∈ ends e).card = 3) → Bridgeless ends →
    ∀ C : Finset E, IsCircuit ends C →
      ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
        (∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i

theorem main : H1 → H2 → type_of% @OMA.S_opg_strong_5_cycle_double_cover_conjecture.main := by
  intro h1 h2 V E _ _ _ _ ends hloop hcubic hbr C hC
  have hhand := handshaking_cubic ends hloop hcubic
  have hev : Even (Fintype.card V) := by
    refine ⟨Fintype.card E - Fintype.card V, ?_⟩
    omega
  have hV2 : 2 ≤ Fintype.card V := by
    obtain ⟨e₀, _⟩ := hC.1
    have hnd := hloop e₀
    generalize hEq : ends e₀ = p at hnd
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hle := Finset.card_le_univ ({a, b} : Finset V)
      rwa [Finset.card_pair hab] at hle
  obtain ⟨m, hm⟩ := hev
  have hm_pos : 1 ≤ m := by omega
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
  · exact discharge_card_two ends hloop hcubic (by omega) C hC
  · exact h1 V E ends (by omega) (by omega) hloop hcubic hbr C hC
  · exact h2 V E ends (by omega) ⟨m, hm⟩ hhand hloop hcubic hbr C hC

end OMA.R_opg_strong_5_cycle_double_cover_conjecture_R2
