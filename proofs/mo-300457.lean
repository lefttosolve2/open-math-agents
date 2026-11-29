import OMAStatements.S_mo_300457
import Mathlib

/-! Proof. Give every vertex the rank of its subtree: the ordinal rank `Acc.rank` for the
"child of" relation when the vertex is accessible (no infinite descending branch below it),
and `⊤` otherwise. If `rk x ≤ rk y` then every child of `x` has a child of `y` of at least its
rank (for accessible `y` through `Acc.rank_eq`, otherwise along a child with an infinite branch).
Choosing such children recursively along the depth from the root gives an embedding whenever the
root ranks compare, and ranks in `WithTop Ordinal` are totally ordered. -/

namespace OMA.P300457

open OMA.S_mo_300457

universe u

variable {A B : Type u}

def R (τ : RTree A) (c x : A) : Prop := ∃ hc : c ≠ τ.root, τ.parent ⟨c, hc⟩ = x

open Classical in
noncomputable def rk (τ : RTree A) (x : A) : WithTop Ordinal.{u} :=
  if h : Acc (R τ) x then (h.rank : WithTop Ordinal.{u}) else ⊤

lemma rk_acc {τ : RTree A} {x : A} (h : Acc (R τ) x) : rk τ x = (h.rank : WithTop Ordinal.{u}) := by
  unfold rk; rw [dif_pos h]

lemma rk_nacc {τ : RTree A} {x : A} (h : ¬ Acc (R τ) x) : rk τ x = ⊤ := by
  unfold rk; rw [dif_neg h]

lemma child_exists (τ : RTree A) (θ : RTree B) {x : A} {y : B} (hxy : rk τ x ≤ rk θ y) {c : A}
    (hc : R τ c x) : ∃ d, R θ d y ∧ rk τ c ≤ rk θ d := by
  by_cases hy : Acc (R θ) y
  · have hx : Acc (R τ) x := by
      by_contra hx
      rw [rk_nacc hx, rk_acc hy] at hxy
      exact absurd hxy (by simp)
    rw [rk_acc hx, rk_acc hy, WithTop.coe_le_coe] at hxy
    have hlt : (hx.inv hc).rank < hy.rank := lt_of_lt_of_le (hx.rank_lt_of_rel hc) hxy
    rw [hy.rank_eq] at hlt
    have hbdd : BddAbove (Set.range fun b : { b // R θ b y } => Order.succ (hy.inv b.2).rank) :=
      Ordinal.bddAbove_range _
    by_cases hne : Nonempty { b // R θ b y }
    swap
    · have : IsEmpty { b // R θ b y } := not_nonempty_iff.mp hne
      rw [ciSup_of_empty] at hlt
      exact absurd hlt (not_lt_bot)
    obtain ⟨⟨d, hd⟩, hlt'⟩ := (lt_ciSup_iff hbdd).mp hlt
    refine ⟨d, hd, ?_⟩
    rw [rk_acc (hx.inv hc), rk_acc (hy.inv hd), WithTop.coe_le_coe]
    exact Order.lt_succ_iff.mp hlt'
  · have : ∃ d, R θ d y ∧ ¬ Acc (R θ) d := by
      by_contra hno
      push Not at hno
      exact hy ⟨y, fun d hd => hno d hd⟩
    obtain ⟨d, hd, hnd⟩ := this
    exact ⟨d, hd, by rw [rk_nacc hnd]; exact le_top⟩

open Classical in
noncomputable def depth (τ : RTree A) (x : A) : ℕ := Nat.find (τ.reach x)

lemma depth_parent (τ : RTree A) (x : A) (hx : x ≠ τ.root) :
    depth τ (τ.parent ⟨x, hx⟩) < depth τ x := by
  classical
  unfold depth
  have hspec := Nat.find_spec (τ.reach x)
  set n := Nat.find (τ.reach x) with hn
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0] at hspec; exact hx hspec
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  rw [hm, Function.iterate_succ_apply] at hspec
  rw [dif_neg hx] at hspec
  have : Nat.find (τ.reach (τ.parent ⟨x, hx⟩)) ≤ m := Nat.find_min' _ hspec
  omega

open Classical in
noncomputable def emb (τ : RTree A) (θ : RTree B) (h0 : rk τ τ.root ≤ rk θ θ.root) (x : A) :
    {y : B // rk τ x ≤ rk θ y ∧ (x = τ.root ↔ y = θ.root)} :=
  if hx : x = τ.root then ⟨θ.root, by subst hx; exact ⟨h0, by simp⟩⟩
  else
    have hc : R τ x (τ.parent ⟨x, hx⟩) := ⟨hx, rfl⟩
    have hex := child_exists τ θ (emb τ θ h0 (τ.parent ⟨x, hx⟩)).2.1 hc
    ⟨Classical.choose hex, (Classical.choose_spec hex).2,
      ⟨fun h => absurd h hx, fun h => absurd h (Classical.choose_spec hex).1.1⟩⟩
termination_by depth τ x
decreasing_by exact depth_parent τ x hx

lemma emb_spec (τ : RTree A) (θ : RTree B) (h0 : rk τ τ.root ≤ rk θ θ.root) (x : A)
    (hx : x ≠ τ.root) : R θ (emb τ θ h0 x).1 (emb τ θ h0 (τ.parent ⟨x, hx⟩)).1 := by
  rw [emb]; rw [dif_neg hx]
  exact (Classical.choose_spec (child_exists τ θ (emb τ θ h0 (τ.parent ⟨x, hx⟩)).2.1 ⟨hx, rfl⟩)).1

lemma embeds_of_le (τ : RTree A) (θ : RTree B) (h0 : rk τ τ.root ≤ rk θ θ.root) :
    Embeds τ θ := by
  refine ⟨fun x => (emb τ θ h0 x).1, fun x => (emb τ θ h0 x).2.2, fun x hx hy => ?_⟩
  obtain ⟨hd, hpar⟩ := emb_spec τ θ h0 x hx
  exact hpar.symm

theorem main' : ∀ {A B : Type u} (τ : RTree A) (θ : RTree B), Embeds τ θ ∨ Embeds θ τ := by
  intro A B τ θ
  rcases le_total (rk τ τ.root) (rk θ θ.root) with h | h
  · exact Or.inl (embeds_of_le τ θ h)
  · exact Or.inr (embeds_of_le θ τ h)


end OMA.P300457

theorem OMA.solution : type_of% @OMA.S_mo_300457.main := OMA.P300457.main'
