import OMAStatements.S_arxiv_1803_06728
import Mathlib

namespace OMA.X_arxiv_1803_06728
open OMA.S_arxiv_1803_06728

lemma hdir_pm (y : ℤ) : hdir y = 1 ∨ hdir y = -1 := by
  unfold hdir; split_ifs <;> simp

lemma vdir_pm (x : ℤ) : vdir x = 1 ∨ vdir x = -1 := by
  unfold vdir; split_ifs <;> simp

lemma vdir_shift (x y : ℤ) : vdir (x + hdir y) = - vdir x := by
  unfold vdir hdir; split_ifs <;> omega

lemma hdir_shift (x y : ℤ) : hdir (y + vdir x) = - hdir y := by
  unfold vdir hdir; split_ifs <;> omega

/-- The common second in-neighbour of `hstep p` and `vstep p`. -/
def c (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + hdir p.2, p.2 + vdir p.1)

lemma in_h (p r : ℤ × ℤ) (h : hstep (r) = hstep p ∨ vstep r = hstep p) : r = p ∨ r = c p := by
  obtain ⟨r1, r2⟩ := r
  obtain ⟨p1, p2⟩ := p
  simp only [hstep, vstep, c, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h2; left; omega
  · right
    subst h1
    have := vdir_shift p1 p2
    constructor <;> omega

lemma in_v (p r : ℤ × ℤ) (h : hstep (r) = vstep p ∨ vstep r = vstep p) : r = p ∨ r = c p := by
  obtain ⟨r1, r2⟩ := r
  obtain ⟨p1, p2⟩ := p
  simp only [hstep, vstep, c, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    subst h2
    have := hdir_shift p1 p2
    constructor <;> omega
  · subst h1; left; omega

lemma h_ne_v (p : ℤ × ℤ) : hstep p ≠ vstep p := by
  intro h
  have := congrArg Prod.fst h
  simp only [hstep, vstep] at this
  rcases hdir_pm p.2 with h' | h' <;> omega

end OMA.X_arxiv_1803_06728

open OMA.S_arxiv_1803_06728 OMA.X_arxiv_1803_06728 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_06728.main := by
  intro n ω hstepω hinj ⟨i, hi, hωi⟩ ⟨j, hj, hωj⟩
  have key : hstep (ω n) = ω 0 ∨ vstep (ω n) = ω 0 := by
    rcases Nat.eq_zero_or_pos i with h0 | hipos
    · subst h0; exact Or.inl hωi.symm
    rcases Nat.eq_zero_or_pos j with h0 | hjpos
    · subst h0; exact Or.inr hωj.symm
    exfalso
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hi' : ω i' = c (ω n) := by
      rcases in_h (ω n) (ω i') (by rw [← hωi]; exact (hstepω i' (by omega)).imp Eq.symm Eq.symm) with h | h
      · exact absurd (hinj _ (by omega) _ le_rfl h) (by omega)
      · exact h
    have hj' : ω j' = c (ω n) := by
      rcases in_v (ω n) (ω j') (by rw [← hωj]; exact (hstepω j' (by omega)).imp Eq.symm Eq.symm) with h | h
      · exact absurd (hinj _ (by omega) _ le_rfl h) (by omega)
      · exact h
    have hij : i' = j' := hinj _ (by omega) _ (by omega) (hi'.trans hj'.symm)
    subst hij
    exact h_ne_v (ω n) (hωi.symm.trans hωj)
  refine ⟨key, ?_⟩
  rcases key with h | h
  · rw [← h]; simp only [hstep]
    rcases hdir_pm (ω n).2 with h' | h' <;> rw [h'] <;> simp
  · rw [← h]; simp only [vstep]
    rcases vdir_pm (ω n).1 with h' | h' <;> rw [h'] <;> simp
