import OMAStatements.S_mo_433010
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _ chars
  have hset : chars = {f : A → ZMod 2 | f 0 = 0 ∧ (∀ a b, f (a + b) = f a + f b)
      ∧ ∀ a b, f (a * b) = f a * f b} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨map_zero g, map_add g, map_mul g⟩
    · rintro ⟨h0, hadd, hmul⟩
      exact ⟨{ toFun := f, map_mul' := hmul, map_zero' := h0, map_add' := hadd }, rfl⟩
  have hpair : ∀ a b : A, Continuous (fun f : A → ZMod 2 => (f a, f b)) :=
    fun a b => (continuous_apply a).prodMk (continuous_apply b)
  have hadd : ∀ a b : A, Continuous (fun f : A → ZMod 2 => f a + f b) := fun a b =>
    (continuous_of_discreteTopology (f := fun p : ZMod 2 × ZMod 2 => p.1 + p.2)).comp (hpair a b)
  have hmulc : ∀ a b : A, Continuous (fun f : A → ZMod 2 => f a * f b) := fun a b =>
    (continuous_of_discreteTopology (f := fun p : ZMod 2 × ZMod 2 => p.1 * p.2)).comp (hpair a b)
  have hclosed : IsClosed chars := by
    rw [hset]
    have e : {f : A → ZMod 2 | f 0 = 0 ∧ (∀ a b, f (a + b) = f a + f b)
        ∧ ∀ a b, f (a * b) = f a * f b}
        = {f | f 0 = 0} ∩ ((⋂ a, ⋂ b, {f | f (a + b) = f a + f b})
          ∩ (⋂ a, ⋂ b, {f | f (a * b) = f a * f b})) := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const)
      (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter (fun a => isClosed_iInter (fun b =>
        isClosed_eq (continuous_apply _) (hadd a b)))
    · exact isClosed_iInter (fun a => isClosed_iInter (fun b =>
        isClosed_eq (continuous_apply _) (hmulc a b)))
  refine ⟨hclosed, hclosed.isCompact, ?_⟩
  intro f g hfg
  apply DFunLike.ext
  intro a
  have h1 : f a = 0 ↔ g a = 0 := Set.ext_iff.mp hfg a
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz (f a) with h | h <;> rcases hz (g a) with h' | h'
  · rw [h, h']
  · rw [h1.mp h] at h'
    exact absurd h' (by decide)
  · rw [h1.mpr h'] at h
    exact absurd h (by decide)
  · rw [h, h']
