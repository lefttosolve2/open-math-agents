import OMAStatements.S_oeis_a358798
import Mathlib

namespace OMA.A358798proof
open OMA.S_oeis_a358798

theorem thm : type_of% @OMA.S_oeis_a358798.main := by
  rintro ⟨a, h1, h2, h⟩ e he4 heven
  choose E hE hP using h
  have mono : ∀ n m x, n ≤ m → Covered a n x → Covered a m x := by
    rintro n m x hnm ⟨i, j, hi1, hin, hj1, hjn, hij⟩
    exact ⟨i, j, hi1, by omega, hj1, by omega, hij⟩
  have mem : ∀ n x, 4 ≤ x → Even x → ¬ Covered a n x → x ∈ missing a n := by
    intro n x h4 hev hnc
    simp only [missing, Set.mem_setOf_eq]
    exact ⟨h4, hev, hnc⟩
  have stepc : ∀ n, Covered a (n+3) (E n) := by
    intro n
    have hc := (hP n).1
    simp only [Set.mem_setOf_eq, CanAppend] at hc
    rcases hc.2 with hpp | ⟨i, hi1, hin, hi⟩
    · exact ⟨n+3, n+3, by omega, le_refl _, by omega, le_refl _, hpp⟩
    · exact ⟨i, n+3, hi1, by omega, by omega, le_refl _, hi⟩
  have inc : ∀ n, E n < E (n+1) := by
    intro n
    have hm := (hE (n+1)).1
    simp only [missing, Set.mem_setOf_eq] at hm
    obtain ⟨h4, hev, hnc⟩ := hm
    have hne : E (n+1) ≠ E n := by
      intro heq
      apply hnc
      rw [heq]
      exact stepc n
    have hle : E n ≤ E (n+1) :=
      (hE n).2 (mem _ _ h4 hev (fun hc => hnc (mono _ _ _ (by omega) hc)))
    omega
  have grow : ∀ n, n ≤ E n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := inc n; omega
  have hprime : ∀ i, 1 ≤ i → (a i).Prime := by
    intro i hi
    rcases i with _ | _ | _ | k
    · omega
    · show (a 1).Prime
      rw [h1]; exact Nat.prime_two
    · show (a 2).Prime
      rw [h2]; exact Nat.prime_three
    · show (a (k+3)).Prime
      have hc := (hP k).1
      simp only [Set.mem_setOf_eq, CanAppend] at hc
      exact hc.1
  have hc : Covered a (e+1+2) e := by
    by_contra hnc
    have h3 := (hE (e+1)).2 (mem _ _ he4 heven hnc)
    have h4 := grow (e+1)
    omega
  obtain ⟨i, j, hi1, -, hj1, -, hij⟩ := hc
  exact ⟨a i, a j, hprime i hi1, hprime j hj1, hij⟩

end OMA.A358798proof

theorem OMA.solution : type_of% @OMA.S_oeis_a358798.main := OMA.A358798proof.thm
