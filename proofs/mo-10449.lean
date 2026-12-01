import OMAStatements.S_mo_10449
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Push


/-!
# A counterexample in each prime characteristic

Take two copies of the ring of sequences in an algebraically closed field.
The subring of pairs which eventually agree is reduced and proper. One
idempotent generates the overring together with the base. Coordinate
idempotents witness tightness. The extension property for the overring
is proved by lying over, an algebraic embedding, and coordinatewise lifting.
-/

namespace OMA.S_mo_10449

universe u

open Function Ideal

private theorem closedField_tic (k : Type) [Field k] [IsAlgClosed k] :
    TotallyIntegrallyClosed.{u} k := by
  intro A B _ _ i hi hint f
  let : Algebra A B := i.toAlgebra
  let : Algebra.IsIntegral A B := ⟨hint⟩
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, _, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := B) (RingHom.ker f) ⊥ (by
      change Ideal.comap i ⊥ ≤ _
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot i).1 hi]
      exact bot_le)
  let : Q.IsPrime := hQ
  let P := Q.comap (algebraMap A B)
  let j : (A ⧸ P) →+* k := Ideal.Quotient.lift P f (by intro a ha; exact (show a ∈ RingHom.ker f from he ▸ ha))
  have hj : Injective j := by
    rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [show P = RingHom.ker f from he]; exact hx)
  let : Algebra (A ⧸ P) k := j.toAlgebra
  let : IsDomain (A ⧸ P) := hj.isDomain j
  let : Module.IsTorsionFree (A ⧸ P) k := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  let : Algebra (A ⧸ P) (B ⧸ Q) := Ideal.quotientAlgebra
  let : Module.IsTorsionFree (A ⧸ P) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.algebraMap_quotient_injective
  let h : (B ⧸ Q) →ₐ[A ⧸ P] k := IsAlgClosed.lift
  refine ⟨h.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  exact h.commutes (Ideal.Quotient.mk P a)

private abbrev Ambient (k : Type) := (ℕ → k) × (ℕ → k)

private def glued (k : Type) [Field k] : Subring (Ambient k) where
  carrier := {x | ∃ N : ℕ, ∀ n ≥ N, x.1 n = x.2 n}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  one_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨N, h⟩ ⟨M, h'⟩
    exact ⟨max N M, fun n hn => congrArg₂ (· + ·)
      (h n (le_trans (le_max_left ..) hn)) (h' n (le_trans (le_max_right ..) hn))⟩
  mul_mem' := by
    rintro a b ⟨N, h⟩ ⟨M, h'⟩
    exact ⟨max N M, fun n hn => congrArg₂ (· * ·)
      (h n (le_trans (le_max_left ..) hn)) (h' n (le_trans (le_max_right ..) hn))⟩
  neg_mem' := by
    rintro a ⟨N,h⟩
    exact ⟨N, fun n hn => congrArg Neg.neg (h n hn)⟩

private theorem glued_ne_top (k : Type) [Field k] : glued k ≠ ⊤ := by
  intro he
  have hx : ((1,0) : Ambient k) ∈ glued k := he.symm ▸ Subring.mem_top _
  obtain ⟨N,h⟩ := hx
  exact one_ne_zero (h N le_rfl)

private theorem glued_finite (k : Type) [Field k] : Module.Finite (glued k) (Ambient k) := by
  let L := glued k
  let E : Ambient k := (1,0)
  let F : L × L →ₗ[L] Ambient k :=
    ((Algebra.linearMap L (Ambient k)).comp (LinearMap.fst L L L)) +
    E • ((Algebra.linearMap L (Ambient k)).comp (LinearMap.snd L L L))
  apply Module.Finite.of_surjective F
  intro x
  let a : L := ⟨(x.2,x.2), 0, fun _ _ => rfl⟩
  let b : L := ⟨(x.1-x.2,x.1-x.2), 0, fun _ _ => rfl⟩
  refine ⟨(a,b), ?_⟩
  apply Prod.ext <;> funext n
  · change x.2 n + 1 * (x.1 n - x.2 n) = x.1 n
    simp
  · change x.2 n + 0 * (x.1 n - x.2 n) = x.2 n
    simp

private theorem glued_tight (k : Type) [Field k] : Tight (glued k) := by
  intro I hI
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hs : ∃ n : ℕ, x.1 n ≠ 0 ∨ x.2 n ≠ 0 := by
    by_contra! hh
    exact hne (Prod.ext (funext fun i => (hh i).1) (funext fun i => (hh i).2))
  obtain ⟨n,hn⟩ := hs
  let e : ℕ → k := fun j => if j=n then 1 else 0
  let z : Ambient k := (e,e) * x
  refine ⟨z, I.mul_mem_left _ hx, ⟨n+1, ?_⟩, ?_⟩
  · intro m hm
    change e m * x.1 m = e m * x.2 m
    simp [e, show m ≠ n by omega]
  · intro hz
    rcases hn with h|h
    · exact h (by simpa [z,e] using congrArg (fun a : Ambient k => a.1 n) hz)
    · exact h (by simpa [z,e] using congrArg (fun a : Ambient k => a.2 n) hz)

private theorem seq_tic {k : Type} [Field k] [IsAlgClosed k] :
    TotallyIntegrallyClosed.{u} (ℕ → k) := by
  intro A B _ _ i hi hh f
  have h n := closedField_tic k A B i hi hh ((Pi.evalRingHom (fun _ : ℕ => k) n).comp f)
  choose g hg using h
  refine ⟨RingHom.pi g, ?_⟩
  ext a n
  exact DFunLike.congr_fun (hg n) a

private theorem ambient_tic {k : Type} [Field k] [IsAlgClosed k] :
    TotallyIntegrallyClosed.{u} (Ambient k) := by
  intro A B _ _ i hi hh f
  obtain ⟨g,hg⟩ := seq_tic (k:=k) A B i hi hh ((RingHom.fst _ _).comp f)
  obtain ⟨h,hh⟩ := seq_tic (k:=k) A B i hi hh ((RingHom.snd _ _).comp f)
  refine ⟨g.prod h, ?_⟩
  apply RingHom.ext
  intro a
  exact Prod.ext (DFunLike.congr_fun hg a) (DFunLike.congr_fun hh a)

theorem counterexample (p : ℕ) (hp : p.Prime) :
    ∃ (K : Type) (_ : CommRing K) (L : Subring K),
      IsReduced L ∧ CharP L p ∧ L ≠ ⊤ ∧ Module.Finite L K ∧ IsTotalIntegralClosure.{u} L := by
  let : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ZMod p)
  let : Module.Finite (glued k) (Ambient k) := glued_finite k
  have hred : IsReduced (glued k) := by
    constructor
    rintro x ⟨m,h⟩
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · apply eq_zero_of_pow_eq_zero (n := m)
      exact congrArg (fun z : glued k => z.val.1 i) h
    · apply eq_zero_of_pow_eq_zero (n := m)
      exact congrArg (fun z : glued k => z.val.2 i) h
  have hc : CharP (glued k) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).2
    apply Subtype.ext
    apply Prod.ext <;> funext n <;> exact CharP.cast_eq_zero k p
  exact ⟨Ambient k, inferInstance, glued k, hred, hc,
    glued_ne_top k, inferInstance, inferInstance, glued_tight k, ambient_tic⟩

end OMA.S_mo_10449

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_10449.main) := by
  intro h
  obtain ⟨K, c, L, hr, hc, hn, hf, ht⟩ := OMA.S_mo_10449.counterexample 2 Nat.prime_two
  let : CommRing K := c
  let : CharP L 2 := hc
  let : CharZero L := h K L hr ht hf hn
  have hcast := CharP.cast_eq_zero L 2
  exact Nat.succ_ne_zero 1 (Nat.cast_injective (R := L) (hcast.trans Nat.cast_zero.symm))

