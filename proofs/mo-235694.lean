import OMAStatements.S_mo_235694

-- Problem: two of left translation, right translation and inversion need not give the third
-- (MathOverflow 235694)
-- Upstream: formal-conjectures statements/mo-235694.lean (declaration OMA.S_mo_235694.main)
-- Credit: @yhay81
-- Counterexample to "left and right translations continuous imply inversion continuous": the
-- integers (written multiplicatively) whose open sets are the upward closed sets. Translations are
-- monotone, hence continuous; inversion sends the open set {n ≥ 0} back to {n ≤ 0}, not open.

namespace OMA.P235694

/-- The topology on `Multiplicative ℤ` whose open sets are the upward closed sets. -/
def T : TopologicalSpace (Multiplicative ℤ) where
  IsOpen s := ∀ a b : Multiplicative ℤ, a ∈ s → Multiplicative.toAdd a ≤ Multiplicative.toAdd b → b ∈ s
  isOpen_univ := fun _ _ _ _ => Set.mem_univ _
  isOpen_inter := fun s t hs ht a b hab h => ⟨hs a b hab.1 h, ht a b hab.2 h⟩
  isOpen_sUnion := fun S hS a b ha h => by
    obtain ⟨s, hsS, has⟩ := Set.mem_sUnion.1 ha
    exact Set.mem_sUnion.2 ⟨s, hsS, hS s hsS a b has h⟩

theorem cont_of_mono (f : Multiplicative ℤ → Multiplicative ℤ)
    (hf : ∀ a b, Multiplicative.toAdd a ≤ Multiplicative.toAdd b →
      Multiplicative.toAdd (f a) ≤ Multiplicative.toAdd (f b)) :
    @Continuous _ _ T T f := by
  rw [@continuous_def _ _ T T]
  intro s hs a b ha hab
  exact hs (f a) (f b) ha (hf a b hab)

end OMA.P235694

open OMA.P235694 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235694.main) := by
  intro h
  have hL : ∀ g : Multiplicative ℤ, @Continuous _ _ T T fun x => g * x := fun g =>
    cont_of_mono _ fun a b hab => by simpa using hab
  have hR : ∀ g : Multiplicative ℤ, @Continuous _ _ T T fun x => x * g := fun g =>
    cont_of_mono _ fun a b hab => by simpa using hab
  have hI := (@h (Multiplicative ℤ) _ T).1 hL hR
  rw [@continuous_def _ _ T T] at hI
  have hopen : @IsOpen _ T {x : Multiplicative ℤ | 0 ≤ Multiplicative.toAdd x} :=
    fun a b ha hab => le_trans ha hab
  have := hI _ hopen (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) (by simp) (by simp)
  simp at this
