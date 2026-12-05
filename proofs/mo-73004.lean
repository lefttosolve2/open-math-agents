import OMAStatements.S_mo_73004
open OMA.S_mo_73004
open scoped BigOperators
namespace OMAAux_S_mo_73004
open scoped BigOperators
theorem main_aux :
    (∀ (n : ℕ), 2 ≤ n → ∀ (perms : Set (Equiv.Perm (Fin n))),
      ∃ f g : (Fin n → Bool) → ℝ,
        Invariant perms f ∧ Invariant perms g ∧
        ∃ s t : Fin n → Bool, f s = f t ∧ g s ≠ g t) ∧
    (∀ n : ℕ, ∃ f : (Fin n → Bool) → ℝ,
      Invariant {1} f ∧
      ∀ reps : Finset (Fin n → Bool),
        (∀ s, ∃ t ∈ reps, f t = f s) → reps.card = 2 ^ n)  := by
  constructor
  · intro n hn perms
    refine ⟨fun _ => 0, fun s => ∑ i, if s i then (1:ℝ) else 0, fun _ _ _ => rfl, ?_, fun _ => false, fun _ => true, rfl, ?_⟩
    · intro p _ s
      exact Equiv.sum_comp p (fun i => if s i then (1:ℝ) else 0)
    · have h0 : (0:ℝ) ≠ n := by
        exact_mod_cast (show 0 ≠ n by omega)
      simpa using h0
  · intro n
    let e := Fintype.equivFin (Fin n → Bool)
    refine ⟨fun s => ((e s).val : ℝ), ?_, fun reps h => ?_⟩
    · intro p hp s
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rfl
    · have : reps = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro s
        obtain ⟨t, ht, h2⟩ := h s
        have h3 : ((e t).val : ℝ) = ((e s).val : ℝ) := h2
        have : t = s := e.injective (Fin.ext (Nat.cast_injective h3))
        rwa [this] at ht
      rw [this]
      simp
end OMAAux_S_mo_73004

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by exact @OMAAux_S_mo_73004.main_aux
