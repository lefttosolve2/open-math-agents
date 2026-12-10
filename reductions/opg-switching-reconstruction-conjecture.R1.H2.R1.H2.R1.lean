import OMAReductions.R_opg_switching_reconstruction_conjecture_R1_H2_R1
import Mathlib

/-!
The first cross moment equates the numbers of outside vertices adjacent to both
switched vertices and to neither. If these two types can be matched by pairs of
twins in the outside graph, swap the matched twins and the switched vertices.
This permutation supplies the required isomorphism. Hall's theorem locates the
remaining obstruction in the outside twin relation.
-/

namespace OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1_H2_R1

open OMA.S_opg_switching_reconstruction_conjecture Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def Outside (u v x : V) : Prop := x ≠ u ∧ x ≠ v

private def Both (u v : V) : Finset V :=
  univ.filter fun x => Outside u v x ∧ G.Adj u x ∧ G.Adj v x

private def Neither (u v : V) : Finset V :=
  univ.filter fun x => Outside u v x ∧ ¬ G.Adj u x ∧ ¬ G.Adj v x

omit [DecidableEq V] in
private lemma mem_both {u v x : V} : x ∈ Both G u v ↔ Outside u v x ∧ G.Adj u x ∧ G.Adj v x := by
  classical
  simp [Both]

omit [DecidableEq V] in
private lemma mem_neither {u v x : V} :
    x ∈ Neither G u v ↔ Outside u v x ∧ ¬ G.Adj u x ∧ ¬ G.Adj v x := by
  classical
  simp [Neither]

private def Twins (u v x y : V) : Prop :=
  ∀ z, Outside u v z → z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)

private def choices (u v : V) (x : Both G u v) : Finset (Neither G u v) :=
  univ.filter fun y => Twins G u v x.val y.val

omit [DecidableEq V] in
private lemma mem_choices {u v : V} {x : Both G u v} {y : Neither G u v} :
    y ∈ choices G u v x ↔ Twins G u v x.val y.val := by
  classical
  simp [choices]

private def HasDeck (u v : V) : Prop :=
  ∃ σ : V ≃ V, ∀ x, Nonempty (switch G x ≃g switch (switch (switch G u) v) (σ x))

private def Given (A : Matrix V V ℚ) (u v : V) : Prop :=
  16 ≤ Fintype.card V ∧ Fintype.card V % 4 = 0 ∧
    (∀ x y, A x y = if x=y then 0 else if G.Adj x y then 1 else -1) ∧
    u ≠ v ∧ ¬ Irreducible A.charpoly ∧
    (∀ r < Fintype.card V, (∑ x, ∑ y, (if x=u ∨ x=v then (1 : ℚ) else 0) * (A^r) x y *
      (1-(if y=u ∨ y=v then (1 : ℚ) else 0))) = 0) ∧ HasDeck G u v

private lemma balanced (A : Matrix V V ℚ) (u v : V) (h : Given G A u v) :
    (Both G u v).card = (Neither G u v).card := by
  classical
  obtain ⟨hn, _, hA, huv, _, hm, _⟩ := h
  specialize hm 1 (by omega)
  rw [pow_one, sum_comm] at hm
  let j (y : V) : ℚ := 1 - (if y=u ∨ y=v then 1 else 0)
  change (∑ y, ∑ x, (if x=u ∨ x=v then (1 : ℚ) else 0) * A x y * j y) = 0 at hm
  have hx (x y : V) : (if x=u ∨ x=v then (1 : ℚ) else 0) * A x y * j y =
      (if x=u then A u y*j y else 0) + (if x=v then A v y*j y else 0) := by
    by_cases hxu : x=u <;> by_cases hxv : x=v <;> simp_all
  simp_rw [hx, sum_add_distrib] at hm
  simp only [sum_ite_eq', mem_univ, if_true] at hm
  have hy (y : V) : A u y*j y + A v y*j y =
      (if y ∈ Both G u v then (2 : ℚ) else 0) - (if y ∈ Neither G u v then 2 else 0) := by
    by_cases hyu : y=u
    · simp [j, hyu, mem_both, mem_neither, Outside]
    by_cases hyv : y=v
    · simp [j, hyv, mem_both, mem_neither, Outside]
    by_cases hu : G.Adj u y <;> by_cases hv : G.Adj v y <;>
      norm_num [j, hyu, hyv, Ne.symm hyu, Ne.symm hyv, hu, hv, mem_both, mem_neither, Outside, hA]
  rw [← sum_add_distrib] at hm
  simp_rw [hy] at hm
  rw [sum_sub_distrib] at hm
  have count (S : Finset V) : (∑ y, if y ∈ S then (2 : ℚ) else 0) = 2 * (S.card : ℚ) := by
    rw [← sum_filter]
    have he : univ.filter (· ∈ S) = S := by ext y; simp
    rw [he]
    simp [mul_comm]
  rw [count, count] at hm
  have heq : ((Both G u v).card : ℚ) = ((Neither G u v).card : ℚ) := by linarith
  exact_mod_cast heq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/104abdef4167c8a272bcd3a108909e3465e81782/reductions/opg-switching-reconstruction-conjecture.R1.H2.R1.lean#L50 (via LTS Wiki)
private lemma switch_pair_adj {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y) :
    (switch (switch G u) v).Adj x y ↔
      if (x=u ∨ x=v) ↔ (y=u ∨ y=v) then G.Adj x y else ¬ G.Adj x y := by
  simp only [OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1.switch_adj]
  by_cases xu : x=u <;> by_cases xv : x=v <;> by_cases yu : y=u <;> by_cases yv : y=v <;>
    simp_all

private lemma iso_of_matching {u v : V} (huv : u ≠ v) (e : Both G u v ≃ Neither G u v)
    (he : ∀ x, Twins G u v x.val (e x).val) : Nonempty (G ≃g switch (switch G u) v) := by
  classical
  let P := Both G u v
  let N := Neither G u v
  let f (x : V) : V :=
    if x=u then v else if x=v then u else
    if hp : x ∈ P then (e ⟨x,hp⟩).val else if hn : x ∈ N then (e.symm ⟨x,hn⟩).val else x
  have disj (x : V) (hp : x ∈ P) (hn : x ∈ N) : False :=
    (mem_neither G |>.mp hn).2.1 ((mem_both G |>.mp hp).2.1)
  have fu : f u = v := by simp [f]
  have fv : f v = u := by simp [f, huv.symm]
  have fp (x : P) : f x.val = (e x).val := by
    have hx := (mem_both G |>.mp x.property).1
    simp [f, hx.1, hx.2, x.property]
  have fn (x : N) : f x.val = (e.symm x).val := by
    have hx := (mem_neither G |>.mp x.property).1
    have hn : x.val ∉ P := fun hp => disj x.val hp x.property
    simp only [f, if_neg hx.1, if_neg hx.2, dif_neg hn, dif_pos x.property]
    rfl
  have fm (x : V) (hx : Outside u v x) (hp : x ∉ P) (hn : x ∉ N) : f x = x := by
    simp [f, hx.1, hx.2, hp, hn]
  have inv : Function.Involutive f := by
    intro x
    by_cases hxu : x=u
    · simp only [hxu, fu, fv]
    by_cases hxv : x=v
    · simp only [hxv, fv, fu]
    by_cases hp : x ∈ P
    · change f (f (⟨x,hp⟩ : P).val) = _
      rw [fp, fn]
      simp
    by_cases hn : x ∈ N
    · change f (f (⟨x,hn⟩ : N).val) = _
      rw [fn, fp]
      simp
    rw [fm x ⟨hxu,hxv⟩ hp hn, fm x ⟨hxu,hxv⟩ hp hn]
  have fout (x : V) (hx : Outside u v x) : Outside u v (f x) := by
    by_cases hp : x ∈ P
    · have hp' := fp ⟨x,hp⟩
      exact hp'.symm ▸ (mem_neither G |>.mp (e ⟨x,hp⟩).property).1
    by_cases hn : x ∈ N
    · have hn' := fn ⟨x,hn⟩
      exact hn'.symm ▸ (mem_both G |>.mp (e.symm ⟨x,hn⟩).property).1
    rw [fm x hx hp hn]
    exact hx
  have fpair (x : V) : (f x=u ∨ f x=v) ↔ (x=u ∨ x=v) := by
    have iffout : Outside u v (f x) ↔ Outside u v x :=
      ⟨fun hx => inv x ▸ fout (f x) hx, fout x⟩
    simpa only [Outside, not_and_or, not_ne_iff] using not_congr iffout
  have fcross (z : V) (hz : Outside u v z) :
      (G.Adj v (f z) ↔ ¬ G.Adj u z) ∧ (G.Adj u (f z) ↔ ¬ G.Adj v z) := by
    by_cases hp : z ∈ P
    · have hf := fp ⟨z,hp⟩
      rw [hf]
      have h₁ := (mem_both G |>.mp hp).2
      have h₂ := (mem_neither G |>.mp (e ⟨z,hp⟩).property).2
      simp [h₁.1, h₁.2, h₂.1, h₂.2]
    by_cases hn : z ∈ N
    · have hf := fn ⟨z,hn⟩
      rw [hf]
      have h₁ := (mem_neither G |>.mp hn).2
      have h₂ := (mem_both G |>.mp (e.symm ⟨z,hn⟩).property).2
      simp [h₁.1, h₁.2, h₂.1, h₂.2]
    rw [fm z hz hp hn]
    simp only [P, mem_both, hz, true_and] at hp
    simp only [N, mem_neither, hz, true_and] at hn
    tauto
  have ftwin (x : V) (hx : Outside u v x) : Twins G u v x (f x) := by
    by_cases hp : x ∈ P
    · have h := he ⟨x,hp⟩
      have hfp := fp ⟨x,hp⟩
      rwa [← hfp] at h
    by_cases hn : x ∈ N
    · have h := he (e.symm ⟨x,hn⟩)
      have hfn := fn ⟨x,hn⟩
      simp only [e.apply_symm_apply, ← hfn] at h
      exact fun z hz hzx hzf => (h z hz hzf hzx).symm
    rw [fm x hx hp hn]
    exact fun _ _ _ _ => Iff.rfl
  have fadj (x y : V) (hx : Outside u v x) (hy : Outside u v y) (hxy : x ≠ y) :
      G.Adj (f x) (f y) ↔ G.Adj x y := by
    by_cases h : f x = y
    · have h' : f y = x := by rw [← h, inv]
      rw [h, h', G.adj_comm]
    have h' : f y ≠ x := fun heq => h ((congrArg f heq).symm.trans (inv y))
    have h₁ := ftwin x hx (f y) (fout y hy) h' (inv.injective.ne hxy).symm
    have h₂ := ftwin y hy x hx hxy (Ne.symm h')
    exact h₁.symm.trans ((G.adj_comm _ _).trans (h₂.symm.trans (G.adj_comm _ _)))
  refine ⟨{ toEquiv := ⟨f, f, inv, inv⟩, map_rel_iff' := ?_ }⟩
  intro x y
  change (switch (switch G u) v).Adj (f x) (f y) ↔ G.Adj x y
  by_cases hxy : x=y
  · subst y
    simp
  rw [switch_pair_adj G huv (inv.injective.ne hxy)]
  simp only [fpair]
  by_cases hx : x=u ∨ x=v <;> by_cases hy : y=u ∨ y=v <;> simp only [hx, hy, iff_self,
    false_iff, iff_false, not_true_eq_false, if_true, if_false]
  · rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
    · exact (hxy (hxu.trans hyu.symm)).elim
    · rw [hxu, hyv, fu, fv, G.adj_comm v u]
    · rw [hxv, hyu, fv, fu, G.adj_comm u v]
    · exact (hxy (hxv.trans hyv.symm)).elim
  · have hy' : Outside u v y := not_or.mp hy
    rcases hx with rfl | rfl
    · rw [fu, (fcross y hy').1, not_not]
    · rw [fv, (fcross y hy').2, not_not]
  · have hx' : Outside u v x := not_or.mp hx
    rw [G.adj_comm (f x), G.adj_comm x]
    rcases hy with rfl | rfl
    · rw [fu, (fcross x hx').1, not_not]
    · rw [fv, (fcross x hx').2, not_not]
  · exact fadj x y (not_or.mp hx) (not_or.mp hy) hxy

/-- A common-neighbor vertex has no outside twin of the opposite type. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Matrix V V ℚ) (u v : V), Given G A u v →
    (Both G u v).card = (Neither G u v).card →
    (∃ x, choices G u v x = ∅) → Nonempty (G ≃g switch (switch G u) v)

/-- Every common-neighbor vertex has a twin of the opposite type, but at least two compete for too few twins. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Matrix V V ℚ) (u v : V), Given G A u v →
    (Both G u v).card = (Neither G u v).card →
    (∀ x, (choices G u v x).Nonempty) →
    (∃ S : Finset (Both G u v), 2 ≤ S.card ∧ (S.biUnion (choices G u v)).card < S.card) →
    Nonempty (G ≃g switch (switch G u) v)

theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1.H2 := by
  classical
  intro hiso hcomp V _ _ G _ hn hm A hA u v huv hir hmom hdeck
  have hG : Given G A u v := ⟨hn, hm, hA, huv, hir, hmom, hdeck⟩
  have hbal := balanced G A u v hG
  by_cases h : ∀ S : Finset (Both G u v), S.card ≤ (S.biUnion (choices G u v)).card
  · obtain ⟨f,hfinj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' (choices G u v)).mp h
    have hcard : Fintype.card (Both G u v) = Fintype.card (Neither G u v) := by simpa using hbal
    have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj,hcard⟩
    exact iso_of_matching G huv (Equiv.ofBijective f hbij) (fun x => (mem_choices G).mp (hf x))
  push Not at h
  obtain ⟨S,hS⟩ := h
  by_cases hnone : ∃ x, choices G u v x = ∅
  · exact hiso V G A u v hG hbal hnone
  have hsome (x : Both G u v) : (choices G u v x).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun hx => hnone ⟨x,hx⟩)
  have h2 : 2 ≤ S.card := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨y,hy⟩ := hsome x
    have hy' := card_pos.mpr (show (S.biUnion (choices G u v)).Nonempty from
      ⟨y,mem_biUnion.mpr ⟨x,hx,hy⟩⟩)
    omega
  exact hcomp V G A u v hG hbal hsome ⟨S,h2,hS⟩

end

end OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1_H2_R1
