import OMAStatements.S_arxiv_2411_16307

open OMA.S_arxiv_2411_16307

namespace OMA.X_arxiv_2411_16307

private abbrev Table := List (Fin 19 × Fin 19 × Fin 19)

private instance tripleDec (T : Table) (a b c : Fin 19) : Decidable (IsTriple T a b c) := by
  unfold IsTriple
  letI : Decidable ((a,b,c) ∈ T) := inferInstance
  letI : Decidable ((a,c,b) ∈ T) := inferInstance
  letI : Decidable ((b,a,c) ∈ T) := inferInstance
  letI : Decidable ((b,c,a) ∈ T) := inferInstance
  letI : Decidable ((c,a,b) ∈ T) := inferInstance
  letI : Decidable ((c,b,a) ∈ T) := inferInstance
  infer_instance

private def uniqueTests (T : Table) : Prop :=
  ∀ a b : Fin 19, a ≠ b → (Finset.univ.filter fun c => IsTriple T a b c).card = 1

private instance (T : Table) : Decidable (uniqueTests T) := by
  unfold uniqueTests
  infer_instance

private theorem from_tests (T : Table) (h : uniqueTests T)
    (hd : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) : IsSTS T := by
  refine ⟨hd, fun a b hab => ?_⟩
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp (h a b hab)
  have he (d : Fin 19) : IsTriple T a b d ↔ d = c := by
    have hh := Finset.ext_iff.mp hc d
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hh
  exact ⟨c,(he c).mpr rfl,fun d hd => (he d).mp hd⟩

private def fastVeblen (T : Table) (x : Fin 19) : Prop :=
  ∀ a b : Fin 19, IsTriple T x a b → ∀ c d : Fin 19, IsTriple T x c d →
    ∀ t : Fin 19, IsTriple T t a c → IsTriple T t b d

private instance (T : Table) (x : Fin 19) : Decidable (fastVeblen T x) := by
  unfold fastVeblen
  infer_instance

private theorem fast_iff (T : Table) (x : Fin 19) : fastVeblen T x ↔ IsVeblenPoint T x := by
  constructor
  · intro h a b c d t ha hc ht
    exact h a b ha c d hc t ht
  · intro h a b ha c d hc t ht
    exact h a b c d t ha hc ht

end OMA.X_arxiv_2411_16307

open OMA.X_arxiv_2411_16307 in
set_option maxRecDepth 23000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16307.main := by
  intro T h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;>
    refine ⟨from_tests _ (by decide +kernel) (by decide +kernel), by decide, ?_⟩
  all_goals
    simp only [← fast_iff]
    decide +kernel
