import OMAStatements.S_mo_161940

namespace OMA.Helpers

open OMA.S_mo_161940

variable {G : Type*} [Group G] (S A : Set G)

theorem m161_stays_mem : ∀ (w : List G) (u : G), stays S A u w → u ∈ A := by
  intro w u h
  cases w with
  | nil => exact h
  | cons s w => exact h.1

theorem m161_walk_to_word (a b : A) (p : ((cayley S).induce A).Walk a b) :
    ∃ w : List G, stays S A a w ∧ (a : G) * w.prod = b ∧ w.length = p.length := by
  induction p with
  | @nil x => exact ⟨[], x.2, by simp, rfl⟩
  | @cons x c y h q ih =>
    obtain ⟨w, hw, hprod, hlen⟩ := ih
    refine ⟨((x : G)⁻¹ * c) :: w, ⟨x.2, h, ?_⟩, ?_, by simp [hlen]⟩
    · rw [mul_inv_cancel_left]; exact hw
    · rw [List.prod_cons, ← mul_assoc, mul_inv_cancel_left]; exact hprod

theorem m161_word_to_walk : ∀ (w : List G) (a : G) (ha : a ∈ A) (b : A),
    stays S A a w → a * w.prod = b →
    ∃ p : ((cayley S).induce A).Walk ⟨a, ha⟩ b, p.length = w.length := by
  intro w
  induction w with
  | nil =>
    intro a ha b _ hprod
    simp only [List.prod_nil, mul_one] at hprod
    have : (⟨a, ha⟩ : A) = b := Subtype.ext hprod
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons s w ih =>
    intro a ha b hst hprod
    obtain ⟨-, hlet, hrest⟩ := hst
    have has : a * s ∈ A := m161_stays_mem S A w (a * s) hrest
    rw [List.prod_cons, ← mul_assoc] at hprod
    obtain ⟨p, hp⟩ := ih (a * s) has b hrest hprod
    have hadj : ((cayley S).induce A).Adj ⟨a, ha⟩ ⟨a * s, has⟩ := by
      show Letter S (a⁻¹ * (a * s))
      rw [inv_mul_cancel_left]; exact hlet
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_161940.main := by
  intro G _ S A u v
  rw [SimpleGraph.edist_eq_sInf]
  congr 1
  ext n
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨w, hw, hprod, hlen⟩ := OMA.Helpers.m161_walk_to_word S A u v p
    exact ⟨w, hw, hprod, by rw [hlen]⟩
  · rintro ⟨w, hw, hprod, rfl⟩
    obtain ⟨p, hp⟩ := OMA.Helpers.m161_word_to_walk S A w u u.2 v hw hprod
    exact ⟨p, by rw [hp]⟩
