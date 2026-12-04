import OMAStatements.S_arxiv_2211_00570

namespace OMA.P_arxiv_2211_00570

open OMA.S_arxiv_2211_00570

theorem solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r _
  dsimp only
  have hn_ne : ((2 * r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * r)
  constructor
  · intro τ
    funext p q
    unfold meridian thetaSection
    rw [← Complex.exp_add]
    congr 1
    field_simp [hn_ne]
    ring
  · intro f p q
    unfold meridian longitude
    dsimp only
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← mul_assoc,
      ← Complex.exp_add]
    congr 1
    congr 1
    field_simp [hn_ne]
    ring

end OMA.P_arxiv_2211_00570

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main :=
  OMA.P_arxiv_2211_00570.solution
