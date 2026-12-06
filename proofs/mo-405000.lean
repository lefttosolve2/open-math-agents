import OMAStatements.S_mo_405000
import Mathlib

/-!
# Proof for MathOverflow 405000: Non-extension of complete Boolean embeddings

Proves all seven conjuncts of `OMA.S_mo_405000.main`:
1. `ClosedInf P` (finite nonempty subsets of `Bool` stabilize/have nonempty intersection).
2. `ClosedInf (Atoms s)` for any `s : Set EZ` (antitone sequences of singletons are constant).
3. Choice on families into `P`.
4. Injectivity of `stage n` (from surjectivity of prefix restriction `pref n`).
5. Coherence `stage n (trunc h ⁻¹' s) = stage m s`.
6. Closedness and atomic density of every fiber `stage n {a}`.
7. Nonexistence of a `CompleteLatticeHom` `F` extending all `stage n`:
   for `allTrue := fun _ => true`, `{allTrue} = ⨅ n, C n` forces
   `F {allTrue} = ⋂ n, stage n {fun _ => true} = ∅ = F ∅`, contradicting injectivity.
-/

namespace OMA.P_mo_405000

open OMA.S_mo_405000 Set

lemma closedInf_atoms (c : Set EZ) : ClosedInf (Atoms c) := by
  intro f hf
  obtain ⟨x₀, _, hx₀⟩ := (f 0).2
  have hconst : ∀ n : ℕ, f n = f 0 := fun n => by
    obtain ⟨x, _, hx⟩ := (f n).2
    have hsub : ({x} : Set EZ) ⊆ {x₀} := by
      have hle : (f n).1 ⊆ (f 0).1 := hf (Nat.zero_le n)
      rwa [hx, hx₀] at hle
    rw [singleton_subset_iff, mem_singleton_iff] at hsub
    exact Subtype.ext (by rw [hx, hx₀, hsub])
  refine ⟨f 0, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [hconst n]
  · intro q hq
    exact hq ⟨0, rfl⟩

end OMA.P_mo_405000

/-- Verifies all structural properties and refutes a global complete-lattice extension `F`. -/
theorem OMA.solution : type_of% @OMA.S_mo_405000.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    let S_inf : Set Bool := ⋂ n : ℕ, (f n).1
    have hSne : S_inf.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hfalse : ∃ n₁, false ∉ (f n₁).1 := by
        by_contra h1
        push Not at h1
        have : false ∈ S_inf := Set.mem_iInter.mpr h1
        rw [h] at this
        exact this
      have htrue : ∃ n₂, true ∉ (f n₂).1 := by
        by_contra h2
        push Not at h2
        have : true ∈ S_inf := Set.mem_iInter.mpr h2
        rw [h] at this
        exact this
      obtain ⟨n₁, hn₁⟩ := hfalse
      obtain ⟨n₂, hn₂⟩ := htrue
      obtain ⟨b, hb⟩ := (f (max n₁ n₂)).2
      cases b
      · exact hn₁ (hf (le_max_left n₁ n₂) hb)
      · exact hn₂ (hf (le_max_right n₁ n₂) hb)
    refine ⟨⟨S_inf, hSne⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact Set.iInter_subset (fun m => (f m).1) n
    · intro q hq
      exact Set.subset_iInter fun n => hq ⟨n, rfl⟩
  · exact OMA.P_mo_405000.closedInf_atoms Set.univ
  · intro I p
    exact ⟨fun i => Classical.choose (p i).2, fun i => Classical.choose_spec (p i).2⟩
  · intro n
    have hsurj : Function.Surjective (OMA.S_mo_405000.pref n) := by
      intro a
      let x : ℕ → Bool := fun k => if h : k < n then a ⟨k, h⟩ else false
      have hx : ∃ N : ℕ, ∀ k ≥ N, x k = false := ⟨n, fun k hk => by
        simp [x, Nat.not_lt.mpr hk]⟩
      refine ⟨⟨x, hx⟩, ?_⟩
      ext i
      simp [OMA.S_mo_405000.pref, x, i.isLt]
    exact Set.preimage_injective.mpr hsurj
  · intro m n h s
    rfl
  · intro n a
    refine ⟨OMA.P_mo_405000.closedInf_atoms _, fun t ⟨x, hxt⟩ ht => ?_⟩
    exact ⟨⟨{x}, x, ht hxt, rfl⟩, Set.singleton_subset_iff.mpr hxt⟩
  · rintro ⟨F, hFinj, hFstage⟩
    let allTrue : ℕ → Bool := fun _ => true
    let C : ℕ → Set (ℕ → Bool) := fun n =>
      (fun (x : ℕ → Bool) (i : Fin n) => x i) ⁻¹' {fun _ => true}
    have hsing : ({allTrue} : Set (ℕ → Bool)) = ⨅ n : ℕ, C n := by
      rw [Set.iInf_eq_iInter]
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage, C]
      constructor
      · rintro rfl n
        rfl
      · intro hx
        funext k
        have hk := congrFun (hx (k + 1)) ⟨k, Nat.lt_succ_self k⟩
        simpa [allTrue] using hk
    have hF_empty : F {allTrue} = ∅ := by
      rw [hsing, map_iInf, Set.iInf_eq_iInter]
      ext y
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨N, hN⟩ := y.2
      refine ⟨N + 1, ?_⟩
      rw [hFstage (N + 1) {fun _ => true}]
      intro hy
      change OMA.S_mo_405000.pref (N + 1) y = fun _ => true at hy
      have hval := congrFun hy ⟨N, Nat.lt_succ_self N⟩
      have hfalse := hN N le_rfl
      simp [OMA.S_mo_405000.pref, hfalse] at hval
    have hF_bot : F ∅ = ∅ := map_bot F
    have heq := hFinj (hF_empty.trans hF_bot.symm)
    exact Set.singleton_ne_empty allTrue heq
