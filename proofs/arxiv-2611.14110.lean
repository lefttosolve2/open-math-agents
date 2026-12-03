import OMAStatements.S_arxiv_2611_14110
import Mathlib

private lemma distinguish {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (e : R →ₗ[k] k) (h : ∀ v : R, (∀ c, e (v * c) = 0) → v = 0)
    {x y : R} (q : ∀ c, e (x * c) = e (y * c)) : x = y := by
  apply sub_eq_zero.mp
  apply h
  intro c
  rw [sub_mul, map_sub, q c, sub_self]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V W _ _ _ _ _ e f he hf
  constructor
  · intro a b v h
    exact distinguish e he h
  · intro F h₂ h₃
    have hm (a b : V) : F (a * b) = F a * F b := by
      apply distinguish f hf
      intro c
      obtain ⟨d, rfl⟩ := F.surjective c
      exact (h₂ (a * b) d).trans (h₃ a b d).symm
    refine ⟨hm, ?_⟩
    obtain ⟨a, ha⟩ := F.surjective 1
    simpa [ha] using (hm 1 a).symm
