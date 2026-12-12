import OMAReductions.R_mo_282017_R1

namespace OMA.R_mo_282017_R1_H1_R1

open OMA.S_mo_282017

/-- The first two Ramsey rows. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → R 1 n = 1 ∧ R 2 n = n

/-- The strict inequality away from the first two Ramsey rows. -/
def H2 : Prop :=
  ∀ r s : ℕ, 3 ≤ r → 3 ≤ s →
    R (r - 1) s + R r (s - 1) < R r s + R (r - 1) (s - 1)

lemma swap_arrows {r s n : ℕ} (h : Arrows r s n) : Arrows s r n := by
  intro G
  simpa only [compl_compl, or_comm] using h Gᶜ

lemma ramsey_symm (r s : ℕ) : R r s = R s r := by
  unfold R
  congr 2
  ext n
  exact ⟨swap_arrows, swap_arrows⟩

lemma boundary (rows : H1) (s : ℕ) (hs : 2 ≤ s) :
    R (2 - 1) s + R 2 (s - 1) < R 2 s + R (2 - 1) (s - 1) := by
  change R 1 s + R 2 (s - 1) < R 2 s + R 1 (s - 1)
  rw [(rows s (by omega)).1, (rows (s - 1) (by omega)).2,
    (rows s (by omega)).2, (rows (s - 1) (by omega)).1]
  omega

theorem main : H1 → H2 → OMA.R_mo_282017_R1.H1 := by
  intro rows interior r s hr hs
  by_cases r2 : r = 2
  · subst r
    exact boundary rows s hs
  by_cases s2 : s = 2
  · subst s
    have h := boundary rows r hr
    rw [ramsey_symm (2 - 1) r, ramsey_symm 2 (r - 1),
      ramsey_symm 2 r, ramsey_symm (2 - 1) (r - 1), add_comm] at h
    exact h
  exact interior r s (by omega) (by omega)

end OMA.R_mo_282017_R1_H1_R1
