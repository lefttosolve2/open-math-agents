import OMAStatements.S_mo_281878
import Mathlib

open OMA.S_mo_281878

theorem OMA.solution : type_of% @OMA.S_mo_281878.main := by
  classical
  intro n m src dst c x hx
  constructor
  · intro hver i
    by_contra hdisconnected
    let v (j : Option (Fin n)) : ℝ :=
      if Relation.EqvGen (tight src dst c x) none j then 0 else 1
    have hvnone : v none = 0 := if_pos (Relation.EqvGen.refl _)
    have hvi : v i = 1 := if_neg hdisconnected
    have hvr (j) : 0 ≤ v j ∧ v j ≤ 1 := by
      unfold v
      split <;> norm_num
    have hsync (e : Fin m) (he : x (dst e) - x (src e) = c e) : v (dst e) = v (src e) := by
      have heq : Relation.EqvGen (tight src dst c x) (src e) (dst e) :=
        Relation.EqvGen.rel _ _ ⟨e, rfl, rfl, he⟩
      have hiff : Relation.EqvGen (tight src dst c x) none (dst e) ↔
          Relation.EqvGen (tight src dst c x) none (src e) :=
        ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ heq),
          fun h => Relation.EqvGen.trans _ _ _ h heq⟩
      simp [v, hiff]
    let S : Finset (Fin m) :=
      Finset.univ.filter (fun e => x (dst e) - x (src e) < c e)
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ S, δ ≤ c e - (x (dst e) - x (src e)) := by
      by_cases hS : S.Nonempty
      · obtain ⟨e, he, hmin⟩ := Finset.exists_min_image S
          (fun e => c e - (x (dst e) - x (src e))) hS
        refine ⟨_, sub_pos.mpr ?_, hmin⟩
        simpa [S] using he
      · exact ⟨1, zero_lt_one, fun e he => (hS ⟨e, he⟩).elim⟩
    obtain ⟨δ, hδ, hb⟩ := hδ
    have hpert (t : ℝ) (ht : |t| ≤ δ) : feasible src dst c (fun j => x j + t * v j) := by
      refine ⟨by simp [hx.1, hvnone], ?_⟩
      intro e
      change (x (dst e) + t * v (dst e)) - (x (src e) + t * v (src e)) ≤ c e
      rcases (hx.2 e).lt_or_eq with hs | he
      · have hd : |v (dst e) - v (src e)| ≤ 1 := by
          rw [abs_le]
          obtain ⟨h₁, h₂⟩ := hvr (dst e)
          obtain ⟨h₃, h₄⟩ := hvr (src e)
          constructor <;> linarith
        have ha : t * (v (dst e) - v (src e)) ≤ δ := calc
          _ ≤ |t * (v (dst e) - v (src e))| := le_abs_self _
          _ = |t| * |v (dst e) - v (src e)| := abs_mul _ _
          _ ≤ |t| := mul_le_of_le_one_right (abs_nonneg _) hd
          _ ≤ δ := ht
        have he := hb e (by simp [S, hs])
        linear_combination ha + he
      · rw [hsync e he]
        linarith
    have hplus := hpert δ (by simp [abs_of_pos hδ])
    have hminus := hpert (-δ) (by simp [abs_of_pos hδ])
    have h := congrFun (hver _ _ hplus hminus (fun j => by ring)) i
    change x i + δ * v i = x i at h
    rw [hvi] at h
    linarith
  · intro hconn y z hy hz hmid
    have hconst (a b : Option (Fin n))
        (h : Relation.EqvGen (tight src dst c x) a b) : y a - x a = y b - x b := by
      induction h with
      | rel a b h =>
        obtain ⟨e, rfl, rfl, he⟩ := h
        have h₁ := hy.2 e
        have h₂ := hz.2 e
        have h₃ := hmid (src e)
        have h₄ := hmid (dst e)
        linarith
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    funext i
    have h := hconst none i (hconn i)
    rw [hx.1, hy.1] at h
    linarith
