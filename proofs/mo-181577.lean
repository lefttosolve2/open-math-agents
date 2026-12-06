import OMAStatements.S_mo_181577
import Mathlib

-- Problem: On a problem of sphere-packing for Reed-Solomon codes
-- Upstream: formal-conjectures statements/mo-181577.lean:0 (declaration OMA.S_mo_181577.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)

namespace OMA.S_mo_181577.Pf

open Finset Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Words whose disagreement set with `c` is exactly `s`: there are `(q - 1) ^ #s` of them. -/
lemma card_supp_eq {n : ℕ} (c : Fin n → F) (s : Finset (Fin n)) :
    #{r : Fin n → F | ∀ j, (c j ≠ r j ↔ j ∈ s)} = (Fintype.card F - 1) ^ #s := by
  have h : ({r : Fin n → F | ∀ j, (c j ≠ r j ↔ j ∈ s)} : Finset (Fin n → F)) =
      Fintype.piFinset (fun j => if j ∈ s then (univ.erase (c j)) else {c j}) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j ∈ s
      · rw [if_pos hj]
        exact mem_erase.2 ⟨fun e => ((h j).2 hj) e.symm, mem_univ _⟩
      · rw [if_neg hj, mem_singleton]
        by_contra hne
        exact hj ((h j).1 (Ne.symm hne))
    · intro h j
      specialize h j
      by_cases hj : j ∈ s
      · rw [if_pos hj] at h
        simp only [hj, iff_true]
        exact fun e => (mem_erase.1 h).1 e.symm
      · rw [if_neg hj] at h
        simp only [hj, iff_false, not_not]
        exact (mem_singleton.1 h).symm
  rw [h, Fintype.card_piFinset]
  have hc : ∀ j, #(if j ∈ s then (univ.erase (c j)) else ({c j} : Finset F))
      = if j ∈ s then Fintype.card F - 1 else 1 := by
    intro j
    split_ifs
    · rw [card_erase_of_mem (mem_univ _), card_univ]
    · rw [card_singleton]
  simp_rw [hc]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- Words at Hamming distance exactly `i` from `c`. -/
lemma card_sphere {n : ℕ} (c : Fin n → F) (i : ℕ) :
    #{r : Fin n → F | hammingDist c r = i} = n.choose i * (Fintype.card F - 1) ^ i := by
  rw [card_eq_sum_card_fiberwise (f := fun r => ({j | c j ≠ r j} : Finset (Fin n)))
    (t := powersetCard i univ)]
  · have hb : ∀ b ∈ powersetCard i (univ : Finset (Fin n)),
        #{a ∈ ({r : Fin n → F | hammingDist c r = i} : Finset _) |
          ({j | c j ≠ a j} : Finset (Fin n)) = b} = (Fintype.card F - 1) ^ i := by
      intro b hb
      rw [mem_powersetCard] at hb
      rw [← hb.2, ← card_supp_eq c b]
      congr 1
      ext r
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩ j
        rw [← h]
        simp
      · intro h
        have hset : ({j | c j ≠ r j} : Finset (Fin n)) = b := by
          ext j
          simp [h j]
        refine ⟨?_, hset⟩
        rw [hammingDist, hset, hb.2]
    rw [sum_congr rfl hb, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro r hr
    rw [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, (mem_filter.1 (mem_coe.1 hr)).2⟩

/-- Words at Hamming distance at most `e` from `c`. -/
lemma card_ball {n : ℕ} (c : Fin n → F) (e : ℕ) :
    #{r : Fin n → F | hammingDist c r ≤ e}
      = ∑ i ∈ range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  rw [card_eq_sum_card_fiberwise (f := fun r => hammingDist c r) (t := range (e + 1))]
  · refine sum_congr rfl fun i hi => ?_
    rw [← card_sphere c i]
    congr 1
    ext r
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact Nat.lt_succ_iff.1 (mem_range.1 hi)
  · intro r hr
    exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 (mem_coe.1 hr)).2))

lemma ncard_sphere {n : ℕ} (c : Fin n → F) (i : ℕ) :
    Set.ncard {r : Fin n → F | hammingDist c r = i} = n.choose i * (Fintype.card F - 1) ^ i := by
  rw [← card_sphere c i, ← Set.ncard_coe_finset]
  congr 1
  ext r
  simp

lemma ncard_ball {n : ℕ} (c : Fin n → F) (e : ℕ) :
    Set.ncard {r : Fin n → F | hammingDist c r ≤ e}
      = ∑ i ∈ range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  rw [← card_ball c e, ← Set.ncard_coe_finset]
  congr 1
  ext r
  simp

/-- Evaluation of the polynomial with coefficient vector `a` at the points `α`. -/
noncomputable def evalMap (n k : ℕ) (α : Fin n → F) (a : Fin (k + 1) → F) : Fin n → F :=
  fun i => (((degreeLTEquiv F (k + 1)).symm a : degreeLT F (k + 1)) : F[X]).eval (α i)

lemma rs_eq_range {n k : ℕ} (α : Fin n → F) :
    RS n k α = Set.range (evalMap n k α) := by
  ext c
  simp only [RS, Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨p, hp, hc⟩
    refine ⟨degreeLTEquiv F (k + 1) ⟨p, mem_degreeLT.2 hp⟩, ?_⟩
    funext i
    simp only [evalMap, LinearEquiv.symm_apply_apply]
    exact (hc i).symm
  · rintro ⟨a, rfl⟩
    exact ⟨_, mem_degreeLT.1 ((degreeLTEquiv F (k + 1)).symm a).2, fun i => rfl⟩

lemma evalMap_inj {n k : ℕ} (α : Fin n → F) (hα : Function.Injective α) (hkn : k + 1 ≤ n) :
    Function.Injective (evalMap n k α) := by
  intro a b hab
  apply (degreeLTEquiv F (k + 1)).symm.injective
  apply Subtype.ext
  have hle : ((k + 1 : ℕ) : WithBot ℕ) ≤ ((#(univ : Finset (Fin n)) : ℕ) : WithBot ℕ) := by
    rw [card_univ, Fintype.card_fin]
    exact_mod_cast hkn
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (univ : Finset (Fin n))
    (fun x _ y _ h => hα h)
  · exact lt_of_lt_of_le (mem_degreeLT.1 ((degreeLTEquiv F (k + 1)).symm a).2) hle
  · exact lt_of_lt_of_le (mem_degreeLT.1 ((degreeLTEquiv F (k + 1)).symm b).2) hle
  · intro i _
    exact congrFun hab i

lemma ncard_rs {n k : ℕ} (α : Fin n → F) (hα : Function.Injective α) (hkn : k + 1 ≤ n) :
    Set.ncard (RS n k α) = Fintype.card F ^ (k + 1) := by
  rw [rs_eq_range, ← Set.image_univ, Set.ncard_image_of_injective _ (evalMap_inj α hα hkn),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Double counting of the pairs `(r, c)` with `c ∈ S` and `P c r`. -/
lemma double_count {n : ℕ} (S : Set (Fin n → F)) (P : (Fin n → F) → (Fin n → F) → Prop) (N : ℕ)
    (hN : ∀ c, Set.ncard {r : Fin n → F | P c r} = N) :
    ∑ r : Fin n → F, Set.ncard {c : Fin n → F | c ∈ S ∧ P c r} = Set.ncard S * N := by
  classical
  have h1 : ∀ r, Set.ncard {c : Fin n → F | c ∈ S ∧ P c r}
      = ∑ c ∈ S.toFinset, if P c r then 1 else 0 := by
    intro r
    have hs : {c : Fin n → F | c ∈ S ∧ P c r} = ↑(S.toFinset.filter (fun c => P c r)) := by
      ext c
      simp
    rw [hs, Set.ncard_coe_finset, card_filter]
  have h3 : ∀ c, Set.ncard {r : Fin n → F | P c r} = ∑ r, if P c r then 1 else 0 := by
    intro c
    have hs : {r : Fin n → F | P c r} = ↑(univ.filter (fun r => P c r)) := by
      ext r
      simp
    rw [hs, Set.ncard_coe_finset, card_filter]
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [← h3, hN]
  rw [sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']

end OMA.S_mo_181577.Pf

open OMA.S_mo_181577.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hkn
  have hRS := ncard_rs α hα hkn
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have key1 : (∑ r : Fin n → F, Set.ncard {c : Fin n → F | c ∈ OMA.S_mo_181577.RS n k α ∧
      hammingDist c r ≤ e})
      = Set.ncard (OMA.S_mo_181577.RS n k α) *
          ∑ i ∈ Finset.range (e + 1), n.choose i * (Fintype.card F - 1) ^ i :=
    double_count _ (fun c r => hammingDist c r ≤ e) _ (fun c => ncard_ball c e)
  have key2 : (∑ r : Fin n → F, Set.ncard {c : Fin n → F | c ∈ OMA.S_mo_181577.RS n k α ∧
      hammingDist c r = e})
      = Set.ncard (OMA.S_mo_181577.RS n k α) * (n.choose e * (Fintype.card F - 1) ^ e) :=
    double_count _ (fun c r => hammingDist c r = e) _ (fun c => ncard_sphere c e)
  constructor
  · rw [← Nat.cast_sum, key1, hRS]
    push_cast [Nat.cast_sub hq]
    ring
  · rw [← Nat.cast_sum, key2, hRS]
    push_cast [Nat.cast_sub hq]
    ring
