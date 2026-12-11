import Mathlib

/-! # More general form of Fourier inversion formula
Source: https://mathoverflow.net/questions/325252

For arbitrary modules the requested Fourier transform need not exist. We state
its necessary trivial-representation component, directly on orbit maps: the
coefficient P(a) is additive in a, unchanged by translating the orbit, and is a
when a is fixed by the group. Thus P is the normalized trivial Fourier component.
Even this necessary component fails for a finite group (hence a compact Lie
group) and an ordinary integral module. Actions are specified by additive maps
and the identity and composition laws. -/
namespace OMA.S_mo_325252

theorem main :
    ∀ (G A : Type) [Group G] [Finite G] [AddCommGroup A]
      (α : G → A →+ A),
      (∀ a, α 1 a = a) →
      (∀ g h a, α (g * h) a = α g (α h a)) →
      ∃ P : A →+ A,
        (∀ g a, P (α g a) = P a) ∧
        (∀ a, (∀ g, α g a = a) → P a = a) := by sorry

end OMA.S_mo_325252
