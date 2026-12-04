import OMAStatements.S_mo_293009
import Mathlib

private lemma scalar_act (A V : Type) [CommRing A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    [IsSimpleModule A V] [FiniteDimensional ℂ V] (a : A) :
    ∃ c : ℂ, ∀ x : V, a • x = c • x := by
  letI : Nontrivial V := IsSimpleModule.nontrivial A V
  let f : Module.End ℂ V := Algebra.lsmul ℂ ℂ V a
  obtain ⟨c, hc⟩ := f.exists_eigenvalue
  obtain ⟨v, hv, hn⟩ := hc.exists_hasEigenvector
  let S : Submodule A V := {
    carrier := {x | a • x = c • x}
    zero_mem' := by simp
    add_mem' := by intro x y hx hy; change a • x = c • x at hx; change a • y = c • y at hy; simpa [smul_add, hx, hy]
    smul_mem' := by intro b x hx; change a • x = c • x at hx; change a • b • x = c • b • x; rw [smul_comm a b, hx, smul_comm c b] }
  have h : S ≠ ⊥ := by
    intro e
    have hm : v ∈ S := Module.End.mem_eigenspace_iff.mp hv
    exact hn (by simpa [e] using hm)
  have ht : S = ⊤ := (eq_bot_or_eq_top S).resolve_left h
  exact ⟨c, fun x => show x ∈ S from ht ▸ Submodule.mem_top⟩

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by
  intro A V _ _ _ _ _ _ _ _
  letI : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply (finrank_eq_one_iff_of_nonzero v hv).2
  apply top_unique
  intro w _
  have h : Submodule.span A {v} ≠ ⊥ := by simpa using hv
  have hw : w ∈ Submodule.span A {v} := by rw [(eq_bot_or_eq_top _).resolve_left h]; trivial
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨c, hc⟩ := scalar_act A V a
  exact Submodule.mem_span_singleton.mpr ⟨c, (hc v).symm.trans ha⟩
