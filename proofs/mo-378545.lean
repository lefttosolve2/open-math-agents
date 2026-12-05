import OMAStatements.S_mo_378545
import Mathlib

namespace OMA.Aux378545

open OMA.S_mo_378545

theorem count_eq {w e : ℕ} (H : OMA.S_mo_378545.Graph w e) (k : ℕ) (s : Finset (Fin e)) :
    (Finset.univ.filter fun c : Fin w → Fin k => ∀ i ∈ s, c (H.left i) = c (H.right i)).card
      = k ^ components H s := by
  classical
  have e1 : {c : Fin w → Fin k // ∀ i ∈ s, c (H.left i) = c (H.right i)} ≃
      (Quot (joined H s) → Fin k) :=
    { toFun := fun c => Quot.lift c.1 (by
        rintro a b ⟨i, hi, rfl, rfl⟩
        exact c.2 i hi)
      invFun := fun g => ⟨fun a => g (Quot.mk _ a), fun i hi =>
        congrArg g (Quot.sound ⟨i, hi, rfl, rfl⟩)⟩
      left_inv := fun c => Subtype.ext (funext fun a => rfl)
      right_inv := fun g => funext fun q => Quot.inductionOn q (fun a => rfl) }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e1, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]
  rfl

theorem whitney {w e : ℕ} (H : OMA.S_mo_378545.Graph w e) (k : ℕ) : (properCount H k : ℤ) =
    ∑ s : Finset (Fin e), (-1 : ℤ) ^ s.card * (k : ℤ) ^ (components H s) := by
  classical
  have h1 : ∀ c : Fin w → Fin k,
      (if ∀ i, c (H.left i) ≠ c (H.right i) then (1 : ℤ) else 0) =
        ∑ s : Finset (Fin e),
          if (∀ i ∈ s, c (H.left i) = c (H.right i)) then (-1 : ℤ) ^ s.card else 0 := by
    intro c
    have h2 := Finset.sum_powerset_neg_one_pow_card
      (x := Finset.univ.filter fun i => c (H.left i) = c (H.right i))
    rw [← Finset.sum_filter]
    have h3 : (Finset.univ.filter fun s : Finset (Fin e) =>
        ∀ i ∈ s, c (H.left i) = c (H.right i)) =
        (Finset.univ.filter fun i => c (H.left i) = c (H.right i)).powerset := by
      ext s
      simp [Finset.subset_iff]
    rw [h3, h2]
    have h4 : (Finset.univ.filter fun i => c (H.left i) = c (H.right i)) = ∅ ↔
        ∀ i, c (H.left i) ≠ c (H.right i) := by
      simp [Finset.filter_eq_empty_iff]
    by_cases hc : ∀ i, c (H.left i) ≠ c (H.right i)
    · rw [if_pos hc, if_pos (h4.mpr hc)]
    · rw [if_neg hc, if_neg (fun h => hc (h4.mp h))]
  unfold properCount
  rw [Finset.natCast_card_filter, Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter, Finset.sum_const, count_eq H k s]
  simp [mul_comm]

theorem part1 (v w u e : ℕ) (G : OMA.S_mo_378545.Graph v e) (H : OMA.S_mo_378545.Graph w e)
    (J : OMA.S_mo_378545.Graph u e)
    (hH : abstractDual G H) (hJ : abstractDual G J) (k : ℕ) :
    properCount H k = properCount J k := by
  obtain ⟨h1, h2⟩ := hH
  obtain ⟨j1, j2⟩ := hJ
  have hwu : (w : ℤ) = u := by
    have a1 := h2 Finset.univ
    have a2 := j2 Finset.univ
    unfold OMA.S_mo_378545.rank at a1 a2
    rw [h1] at a1
    rw [j1] at a2
    push_cast at a1 a2
    linarith
  have hcomp : ∀ s, components H s = components J s := by
    intro s
    have a1 := h2 s
    have a2 := j2 s
    unfold OMA.S_mo_378545.rank at a1 a2
    have a3 : (components H s : ℤ) = components J s := by linarith
    exact_mod_cast a3
  have e3 : (properCount H k : ℤ) = properCount J k := by
    rw [whitney H k, whitney J k]
    exact Finset.sum_congr rfl (fun s _ => by rw [hcomp s])
  exact_mod_cast e3

set_option maxRecDepth 100000 in
theorem tm1 : torusMap ![1,2,4,5,6,7,3,0] ![0,1,0,2,2,0,0,2] := by
  unfold OMA.S_mo_378545.torusMap
  decide +kernel

set_option maxRecDepth 100000 in
theorem tm2 : torusMap ![2,6,4,5,1,7,3,0] ![0,1,1,2,2,1,0,2] := by
  unfold OMA.S_mo_378545.torusMap
  decide +kernel

set_option maxRecDepth 100000 in
theorem pc1 : properCount (faceGraph ![0,1,0,2,2,0,0,2]) 1 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pc2 : 0 < properCount (faceGraph ![0,1,0,2,2,0,0,2]) 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pc3 : properCount (faceGraph ![0,1,1,2,2,1,0,2]) 2 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pc4 : 0 < properCount (faceGraph ![0,1,1,2,2,1,0,2]) 3 := by
  decide +kernel

end OMA.Aux378545

open OMA.S_mo_378545 OMA.Aux378545

theorem OMA.solution : type_of% @OMA.S_mo_378545.main := by
  refine ⟨fun v w u e G H J hH hJ k => part1 v w u e G H J hH hJ k,
    fun w e H k => whitney H k, ?_⟩
  exact ⟨_, _, _, _, tm1, tm2, pc1, pc2, pc3, pc4⟩
