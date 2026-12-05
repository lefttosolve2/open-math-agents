import OMAStatements.S_mo_191071
import Mathlib

namespace MO191071Proof

open OMA.S_mo_191071

private lemma not_isJonsson_aleph0 : ¬ IsJonsson Cardinal.aleph0 := by
  intro hJ
  have hmk : Cardinal.mk ℕ = Cardinal.aleph0 := by simp
  rcases hJ ℕ Unit (fun _ => 1) (fun _ x => x 0 - 1) hmk with ⟨S, hne, hclosed, hcard⟩
  have hinf : S.Infinite := by
    intro hfin
    have hlt : Cardinal.mk S < Cardinal.aleph0 :=
      Cardinal.lt_aleph0_iff_finite.mpr hfin.to_subtype
    rw [hcard] at hlt
    exact lt_irrefl _ hlt
  have hex : ∃ m : ℕ, m ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)
  rcases hex with ⟨m, hm⟩
  have hbdd : ∃ n ∈ S, m ≤ n := by
    by_contra hlt
    push Not at hlt
    have hsub : S ⊆ Set.Iio m := fun x hx => hlt x hx
    exact hinf ((Set.finite_Iio m).subset hsub)
  rcases hbdd with ⟨n, hnS, hmn⟩
  have hdown : ∀ d k : ℕ, k + d ∈ S → k ∈ S := by
    intro d
    induction d with
    | zero =>
      intro k hk
      simpa using hk
    | succ d ih =>
      intro k hk
      apply ih k
      have hstep := hclosed () (fun _ => k + d + 1) (fun _ => by simpa [add_assoc] using hk)
      simpa using hstep
  have hmS : m ∈ S := hdown (n - m) m (by rwa [Nat.add_sub_of_le hmn])
  exact hm hmS

end MO191071Proof

theorem OMA.solution : type_of% @OMA.S_mo_191071.main :=
  MO191071Proof.not_isJonsson_aleph0
