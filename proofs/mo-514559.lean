import OMAStatements.S_mo_514559

namespace OMA.P_mo_514559
open OMA.S_mo_514559

theorem ivt (z : ℕ) : ∀ n a b, a + b = n → ∀ v,
    v ≤ min (min (a + b) (a + z)) (min (b + z) ((a + b + z) / 2)) →
    ∃ a' b', a' ≤ a ∧ b' ≤ b ∧
      min (min (a' + b') (a' + z)) (min (b' + z) ((a' + b' + z) / 2)) = v := by
  intro n
  induction n with
  | zero =>
    intro a b hab v hv
    exact ⟨a, b, le_refl _, le_refl _, by omega⟩
  | succ n ih =>
    intro a b hab v hv
    by_cases he : min (min (a + b) (a + z)) (min (b + z) ((a + b + z) / 2)) = v
    · exact ⟨a, b, le_refl _, le_refl _, he⟩
    · rcases Nat.eq_zero_or_pos a with ha | ha
      · obtain ⟨a', b', h1, h2, h3⟩ := ih a (b - 1) (by omega) v (by omega)
        exact ⟨a', b', h1, by omega, h3⟩
      · obtain ⟨a', b', h1, h2, h3⟩ := ih (a - 1) b (by omega) v (by omega)
        exact ⟨a', b', by omega, h2, h3⟩

theorem formula_ok :
    IsNimberFunction (fun x y z => min (min (x + y) (x + z)) (min (y + z) ((x + y + z) / 2))) := by
  intro x y z
  refine ⟨?_, ?_⟩
  · intro x' y' z' hm
    simp only
    rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
  · intro v hv
    simp only at hv ⊢
    -- choose the two largest piles
    by_cases hxy : x ≤ y ∧ x ≤ z
    · -- reduce y and z
      obtain ⟨a', b', h1, h2, h3⟩ := ivt x ((y - 1) + (z - 1)) (y - 1) (z - 1) rfl v (by omega)
      refine ⟨x, a', b', Or.inr (Or.inr ⟨rfl, by omega, by omega⟩), ?_⟩
      omega
    · by_cases hyx : y ≤ x ∧ y ≤ z
      · obtain ⟨a', b', h1, h2, h3⟩ := ivt y ((x - 1) + (z - 1)) (x - 1) (z - 1) rfl v (by omega)
        refine ⟨a', y, b', Or.inr (Or.inl ⟨by omega, rfl, by omega⟩), ?_⟩
        omega
      · obtain ⟨a', b', h1, h2, h3⟩ := ivt z ((x - 1) + (y - 1)) (x - 1) (y - 1) rfl v (by omega)
        refine ⟨a', b', z, Or.inl ⟨by omega, by omega, rfl⟩, ?_⟩
        omega

theorem unique (g h : ℕ → ℕ → ℕ → ℕ) (hg : IsNimberFunction g) (hh : IsNimberFunction h) :
    ∀ n x y z, x + y + z = n → g x y z = h x y z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hn
    have key : ∀ x' y' z', IsMove x y z x' y' z' → g x' y' z' = h x' y' z' := by
      intro x' y' z' hm
      apply ih (x' + y' + z') _ x' y' z' rfl
      rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
    rcases lt_trichotomy (g x y z) (h x y z) with hlt | heq | hgt
    · obtain ⟨x', y', z', hm, hv⟩ := (hh x y z).2 _ hlt
      exact absurd (by rw [key x' y' z' hm]; exact hv) ((hg x y z).1 x' y' z' hm)
    · exact heq
    · obtain ⟨x', y', z', hm, hv⟩ := (hg x y z).2 _ hgt
      exact absurd (by rw [← key x' y' z' hm]; exact hv) ((hh x y z).1 x' y' z' hm)

end OMA.P_mo_514559

theorem OMA.solution : type_of% @OMA.S_mo_514559.main := by
  intro g
  constructor
  · intro hg x y z
    exact OMA.P_mo_514559.unique g _ hg OMA.P_mo_514559.formula_ok _ x y z rfl
  · intro hg
    have : g = fun x y z => min (min (x + y) (x + z)) (min (y + z) ((x + y + z) / 2)) := by
      funext x y z; exact hg x y z
    rw [this]; exact OMA.P_mo_514559.formula_ok
