import OMAStatements.S_mo_315142
open OMA.S_mo_315142
namespace OMAAux_S_mo_315142

theorem main_aux :
  ∀ (E I J : Type) [AddCommGroup E] [Module ℚ E] [Fintype I] [Fintype J]
    (even : I → E) (odd : J → E) (w : E ≃ₗ[ℚ] E)
    (σ : Equiv.Perm I) (τ : Equiv.Perm J)
    (ne : I → Prop) (no : J → Prop) [DecidablePred ne] [DecidablePred no],
    (∀ i, w (even i) = if ne i then -even (σ i) else even (σ i)) →
    (∀ j, w (odd j) = if no j then -odd (τ j) else odd (τ j)) →
    let ρ := (1 / 2 : ℚ) • ((∑ i, even i) - ∑ j, odd j)
    w ρ = ρ + (∑ j, if no j then odd (τ j) else 0) -
      (∑ i, if ne i then even (σ i) else 0)  := by
  intro E I J _ _ _ _ even odd w σ τ ne no _ _ he ho ρ
  have key : ∀ {K : Type} [Fintype K] (f : K → E) (p : Equiv.Perm K) (q : K → Prop) [DecidablePred q],
      (∑ i, if q i then -f (p i) else f (p i)) = (∑ i, f i) - (2:ℚ) • ∑ i, if q i then f (p i) else 0 := by
    intro K _ f p q _
    rw [← Equiv.sum_comp p f, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs
    · rw [two_smul]; abel
    · rw [smul_zero, sub_zero]
  show w ((1 / 2 : ℚ) • ((∑ i, even i) - ∑ j, odd j))
    = (1 / 2 : ℚ) • ((∑ i, even i) - ∑ j, odd j) + (∑ j, if no j then odd (τ j) else 0) -
      (∑ i, if ne i then even (σ i) else 0)
  rw [map_smul, map_sub, map_sum, map_sum, Finset.sum_congr rfl (fun i _ => he i),
    Finset.sum_congr rfl (fun j _ => ho j), key even σ ne, key odd τ no]
  module
end OMAAux_S_mo_315142

theorem OMA.solution : type_of% @OMA.S_mo_315142.main := by exact @OMAAux_S_mo_315142.main_aux
