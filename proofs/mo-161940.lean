import OMAStatements.S_mo_161940
import Mathlib
theorem OMA.stays_mem {G : Type*} [Group G] (S A : Set G) :
    ∀ (w : List G) (u : G), OMA.S_mo_161940.stays S A u w → u ∈ A
  | [], _, h => h
  | _ :: _, _, h => h.1

theorem OMA.w2walk {G : Type*} [Group G] (S A : Set G) :
    ∀ (w : List G) (x : G) (hx : x ∈ A), OMA.S_mo_161940.stays S A x w →
      ∀ (y : A), x * w.prod = y →
      ∃ walk : ((OMA.S_mo_161940.cayley S).induce A).Walk ⟨x, hx⟩ y,
        walk.length = w.length := by
  intro w
  induction w with
  | nil =>
    intro x hx _ y hy
    have e : (⟨x, hx⟩ : A) = y := Subtype.ext (by simpa using hy)
    subst e
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons s w ih =>
    intro x hx hst y hy
    obtain ⟨-, hs, hst'⟩ := hst
    have hxs : x * s ∈ A := OMA.stays_mem S A w (x * s) hst'
    obtain ⟨walk, hlen⟩ := ih (x * s) hxs hst' y (by rw [← hy, List.prod_cons, mul_assoc])
    have hadj : ((OMA.S_mo_161940.cayley S).induce A).Adj ⟨x, hx⟩ ⟨x * s, hxs⟩ := by
      show OMA.S_mo_161940.Letter S (x⁻¹ * (x * s))
      rw [inv_mul_cancel_left]; exact hs
    exact ⟨SimpleGraph.Walk.cons hadj walk, by simp [hlen]⟩

theorem OMA.walk2w {G : Type*} [Group G] (S A : Set G) (x y : A)
    (walk : ((OMA.S_mo_161940.cayley S).induce A).Walk x y) :
    ∃ w : List G, OMA.S_mo_161940.stays S A x w ∧ (x : G) * w.prod = y ∧
      w.length = walk.length := by
  induction walk with
  | nil => exact ⟨[], Subtype.prop _, by simp, rfl⟩
  | @cons a b c h p ih =>
    obtain ⟨w, hw1, hw2, hw3⟩ := ih
    refine ⟨((a : G)⁻¹ * b) :: w, ⟨a.2, h, ?_⟩, ?_, by simp [hw3]⟩
    · rw [mul_inv_cancel_left]; exact hw1
    · rw [List.prod_cons, ← mul_assoc, mul_inv_cancel_left]; exact hw2

theorem OMA.solution : type_of% @OMA.S_mo_161940.main := by
  intro G _ S A u v
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨w, hst, hprod, rfl⟩
    obtain ⟨walk, hlen⟩ := OMA.w2walk S A w u u.2 hst v hprod
    rw [← hlen]; exact SimpleGraph.edist_le walk
  · by_cases hr : ((OMA.S_mo_161940.cayley S).induce A).Reachable u v
    · obtain ⟨walk, hwalk⟩ := hr.exists_walk_length_eq_edist
      obtain ⟨w, h1, h2, h3⟩ := OMA.walk2w S A u v walk
      apply sInf_le
      exact ⟨w, h1, h2, by rw [h3, hwalk]⟩
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]; exact le_top
