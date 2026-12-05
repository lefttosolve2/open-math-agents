import OMAStatements.S_arxiv_1803_06728
import Mathlib

namespace ManAux
open OMA.S_arxiv_1803_06728

theorem hdir_pm (y : ℤ) : hdir y = 1 ∨ hdir y = -1 := by
  unfold hdir; split_ifs <;> simp

theorem vdir_pm (x : ℤ) : vdir x = 1 ∨ vdir x = -1 := by
  unfold vdir; split_ifs <;> simp

theorem hdir_shift (y e : ℤ) (he : e = 1 ∨ e = -1) : hdir (y + e) = - hdir y := by
  unfold hdir; rcases he with rfl | rfl <;> split_ifs <;> omega

theorem vdir_shift (x e : ℤ) (he : e = 1 ∨ e = -1) : vdir (x + e) = - vdir x := by
  unfold vdir; rcases he with rfl | rfl <;> split_ifs <;> omega

theorem pred_h (p q : ℤ × ℤ) (h : q = hstep p ∨ q = vstep p) (r : ℤ × ℤ) (hr : hstep r = q) :
    p = r ∨ p = (r.1 + hdir r.2, r.2 - vdir (r.1 + hdir r.2)) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨r1, r2⟩ := r
  subst hr
  simp only [hstep, vstep, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; subst h2; constructor <;> omega
  · right; subst h1; constructor <;> omega

theorem pred_v (p q : ℤ × ℤ) (h : q = hstep p ∨ q = vstep p) (r : ℤ × ℤ) (hr : vstep r = q) :
    p = r ∨ p = (r.1 - hdir (r.2 + vdir r.1), r.2 + vdir r.1) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨r1, r2⟩ := r
  subst hr
  simp only [hstep, vstep, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; subst h2; constructor <;> omega
  · left; subst h1; constructor <;> omega

end ManAux

open OMA.S_arxiv_1803_06728 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_06728.main := by
  intro n ω hst hinj ⟨i, hi, hhi⟩ ⟨j, hj, hvj⟩
  rcases hω : ω n with ⟨r1, r2⟩
  have hne : ∀ k < n, ω k ≠ ω n := fun k hk h => by
    have := hinj k hk.le n le_rfl h; omega
  have hcorner : (r1 + hdir r2, r2 - vdir (r1 + hdir r2)) =
      (r1 - hdir (r2 + vdir r1), r2 + vdir r1) := by
    have a := ManAux.hdir_shift r2 (vdir r1) (ManAux.vdir_pm r1)
    have b := ManAux.vdir_shift r1 (hdir r2) (ManAux.hdir_pm r2)
    rw [a, b]; simp
  have key : i = 0 ∨ j = 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have Hi := ManAux.pred_h (ω i') (ω (i' + 1)) (hst i' (by omega)) (ω n) hhi.symm
    have Hj := ManAux.pred_v (ω j') (ω (j' + 1)) (hst j' (by omega)) (ω n) hvj.symm
    rw [hω] at Hi Hj
    rcases Hi with Hi | Hi
    · exact hne i' (by omega) (Hi.trans hω.symm)
    rcases Hj with Hj | Hj
    · exact hne j' (by omega) (Hj.trans hω.symm)
    have e : ω i' = ω j' := by rw [Hi, Hj, hcorner]
    have := hinj i' (by omega) j' (by omega) e
    subst this
    have h2 := hhi.symm.trans hvj
    rw [hω] at h2
    simp only [hstep, vstep, Prod.mk.injEq] at h2
    rcases ManAux.vdir_pm r1 with h | h <;> omega
  have hpm := ManAux.hdir_pm r2
  have hpv := ManAux.vdir_pm r1
  rw [hω] at hhi hvj
  rcases key with rfl | rfl
  · refine ⟨Or.inl hhi.symm, ?_⟩
    rw [hhi]
    simp only [hstep]
    rcases hpm with h | h <;> rw [h] <;> simp
  · refine ⟨Or.inr hvj.symm, ?_⟩
    rw [hvj]
    simp only [vstep]
    rcases hpv with h | h <;> rw [h] <;> simp
