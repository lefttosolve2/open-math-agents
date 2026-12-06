import OMAStatements.S_mo_347257
import Mathlib

/-!
# Occupancy recurrence for coupon-collector / multi-draw counts (MathOverflow 347257)

Proves `OMA.S_mo_347257.main` by proving the exact natural-number cardinality
identity `(Finset.univ.filter (fun word => reached k m (c + frequency word))).card =
successfulWords k m t c` for all initial count vectors `c : Fin r → ℕ` by induction
on `t`, splitting `Fin (t + 1) → Fin r` via `Fin.cons` / `(w 0, Fin.tail w)`.
-/

namespace OMA.P_mo_347257

private def splitWord {r t : ℕ} : (Fin (t + 1) → Fin r) ≃ Fin r × (Fin t → Fin r) where
  toFun w := (w 0, fun j => w j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv w := by
    ext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => rfl
  right_inv p := by
    rcases p with ⟨d, w⟩
    ext1
    · rfl
    · ext i; rfl

private lemma frequency_cons {r t : ℕ} (d : Fin r) (w : Fin t → Fin r) (i : Fin r) :
    OMA.S_mo_347257.frequency (Fin.cons d w) i =
      (if i = d then 1 else 0) + OMA.S_mo_347257.frequency w i := by
  unfold OMA.S_mo_347257.frequency
  rw [Fin.sum_univ_succ]
  rfl

private lemma card_reached_eq (r k m : ℕ) :
    ∀ (t : ℕ) (c : Fin r → ℕ),
      (Finset.univ.filter (fun word : Fin t → Fin r =>
        OMA.S_mo_347257.reached k m (fun i => c i + OMA.S_mo_347257.frequency word i))).card =
        OMA.S_mo_347257.successfulWords k m t c
  | 0, c => by
    have hfreq : ∀ (w : Fin 0 → Fin r) (i : Fin r), OMA.S_mo_347257.frequency w i = 0 := by
      intro w i; simp [OMA.S_mo_347257.frequency]
    unfold OMA.S_mo_347257.successfulWords
    by_cases h : OMA.S_mo_347257.reached k m c
    · have huniv : Finset.univ.filter (fun word : Fin 0 → Fin r =>
          OMA.S_mo_347257.reached k m (fun i => c i + OMA.S_mo_347257.frequency word i)) =
          Finset.univ := by
        ext word; simp [hfreq word, h]
      rw [huniv]
      simp [h]
    · have hempty : Finset.univ.filter (fun word : Fin 0 → Fin r =>
          OMA.S_mo_347257.reached k m (fun i => c i + OMA.S_mo_347257.frequency word i)) = ∅ := by
        ext word; simp [hfreq word, h]
      rw [hempty, Finset.card_empty]
      simp [h]
  | t + 1, c => by
    have hbij :
        (Finset.univ.filter (fun word : Fin (t + 1) → Fin r =>
          OMA.S_mo_347257.reached k m (fun i => c i + OMA.S_mo_347257.frequency word i))).card =
        (Finset.univ.filter (fun p : Fin r × (Fin t → Fin r) =>
          OMA.S_mo_347257.reached k m
            (fun i => OMA.S_mo_347257.update c p.1 i + OMA.S_mo_347257.frequency p.2 i))).card := by
      refine Finset.card_bij (fun w _ => splitWord w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hleft : splitWord.symm (splitWord w) = w := splitWord.left_inv w
        have hfreq : (fun i => OMA.S_mo_347257.update c (splitWord w).1 i +
            OMA.S_mo_347257.frequency (splitWord w).2 i) =
            (fun i => c i + OMA.S_mo_347257.frequency w i) := by
          ext i
          have hweq : w = Fin.cons (splitWord w).1 (splitWord w).2 := hleft.symm
          conv_rhs => rw [hweq]
          rw [frequency_cons]
          unfold OMA.S_mo_347257.update
          ring
        rw [hfreq]
        exact hw
      · intro w₁ _ w₂ _ h
        exact splitWord.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨splitWord.symm p, ?_, splitWord.right_inv p⟩
        have hfreq : (fun i => c i + OMA.S_mo_347257.frequency (splitWord.symm p) i) =
            (fun i => OMA.S_mo_347257.update c p.1 i + OMA.S_mo_347257.frequency p.2 i) := by
          ext i
          change c i + OMA.S_mo_347257.frequency (Fin.cons p.1 p.2) i = _
          rw [frequency_cons]
          unfold OMA.S_mo_347257.update
          ring
        rw [hfreq]
        exact hp
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    unfold OMA.S_mo_347257.successfulWords
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.card_filter]
    exact card_reached_eq r k m t (OMA.S_mo_347257.update c d)

end OMA.P_mo_347257

theorem OMA.solution : type_of% @OMA.S_mo_347257.main := by
  intro r k m t _ _
  have h := OMA.P_mo_347257.card_reached_eq r k m t 0
  simp only [Pi.zero_apply, zero_add] at h
  rw [h]
