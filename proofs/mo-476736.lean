import OMAStatements.S_mo_476736
import Mathlib

/-!
Proof for mo-476736. k = 1: a 1-spanning set contains a generator of every line, and distinct lines
need distinct generators, so it has at least as many elements as the projective space, whose size
is (p^n - 1)/(p - 1); one representative per line suffices. k = n: the only n-dimensional subspace
is the whole space, spanned by n vectors only if they are linearly independent (hence distinct);
the standard basis suffices.
-/

open OMA.S_mo_476736

theorem OMA.solution : type_of% @OMA.S_mo_476736.main := by
  intro n p hp hn
  have := Fact.mk hp
  classical
  set V := Fin n → ZMod p
  have hfr : Module.finrank (ZMod p) V = n := Module.finrank_fin_fun _
  constructor
  · have : Finite (Projectivization (ZMod p) V) :=
      (Projectivization.finite_iff_of_finite (ZMod p) V).2 inferInstance
    let : Fintype (Projectivization (ZMod p) V) := Fintype.ofFinite _
    have hcard : Nat.card (Projectivization (ZMod p) V) = (p ^ n - 1) / (p - 1) := by
      rw [Projectivization.card'']
      simp [V]
    -- upper bound
    set S0 : Finset V := Finset.univ.image (fun x : Projectivization (ZMod p) V => x.rep)
    have hS0 : KSpanning n p 1 S0 := by
      intro W hW
      refine ⟨fun _ => (Projectivization.mk'' W hW).rep, fun _ => ?_, ?_⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rw [Set.range_const, ← Projectivization.submodule_eq, Projectivization.submodule_mk'']
    have hS0c : S0.card ≤ Nat.card (Projectivization (ZMod p) V) := by
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_image_le
    -- lower bound
    have hlow : ∀ S : Finset V, KSpanning n p 1 S →
        Nat.card (Projectivization (ZMod p) V) ≤ S.card := by
      intro S hS
      have h1 : ∀ x : Projectivization (ZMod p) V, ∃ s : S,
          Submodule.span (ZMod p) {(s : V)} = x.submodule := by
        intro x
        obtain ⟨v, hv, hspan⟩ := hS x.submodule x.finrank_submodule
        refine ⟨⟨v 0, hv 0⟩, ?_⟩
        rw [← hspan]
        congr 1
        ext y
        simp [eq_comm, Set.mem_range, Fin.exists_fin_one]
      choose f hf using h1
      have hinj : Function.Injective f := by
        intro x y hxy
        apply Projectivization.submodule_injective
        rw [← hf x, ← hf y, hxy]
      have := Nat.card_le_card_of_injective f hinj
      simpa [Nat.card_eq_fintype_card] using this
    rw [← hcard]
    apply le_antisymm
    · exact (Nat.sInf_le (s := {c : ℕ | ∃ S, KSpanning n p 1 S ∧ S.card = c}) ⟨S0, hS0, rfl⟩).trans hS0c
    · apply le_csInf (s := {c : ℕ | ∃ S, KSpanning n p 1 S ∧ S.card = c}) ⟨_, ⟨S0, hS0, rfl⟩⟩
      rintro c ⟨S, hS, rfl⟩
      exact hlow S hS
  · set S0 : Finset V := Finset.univ.image (fun i => Pi.basisFun (ZMod p) (Fin n) i)
    have hS0 : KSpanning n p n S0 := by
      intro W hW
      have hW' : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hW, hfr])
      refine ⟨fun i => Pi.basisFun (ZMod p) (Fin n) i, fun i => ?_, ?_⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rw [hW']
        exact (Pi.basisFun (ZMod p) (Fin n)).span_eq
    have hlow : ∀ S : Finset V, KSpanning n p n S → n ≤ S.card := by
      intro S hS
      obtain ⟨v, hv, hspan⟩ := hS ⊤ (by rw [finrank_top, hfr])
      have hli : LinearIndependent (ZMod p) v :=
        linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by rw [Fintype.card_fin, hfr])
      have hinj : Function.Injective (fun i => (⟨v i, hv i⟩ : S)) := by
        intro i j hij
        exact hli.injective (congrArg Subtype.val hij)
      have := Nat.card_le_card_of_injective _ hinj
      simpa [Nat.card_eq_fintype_card] using this
    show sInf {c : ℕ | ∃ S, KSpanning n p n S ∧ S.card = c} = n
    apply le_antisymm
    · exact (Nat.sInf_le (s := {c : ℕ | ∃ S, KSpanning n p n S ∧ S.card = c}) ⟨S0, hS0, rfl⟩).trans (by
        refine Finset.card_image_le.trans ?_
        simp)
    · apply le_csInf (s := {c : ℕ | ∃ S, KSpanning n p n S ∧ S.card = c}) ⟨_, ⟨S0, hS0, rfl⟩⟩
      rintro c ⟨S, hS, rfl⟩
      exact hlow S hS
