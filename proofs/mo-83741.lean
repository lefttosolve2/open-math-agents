import OMAStatements.S_mo_83741
import Mathlib
open OMA.S_mo_83741
open IsLocalRing
private noncomputable def red (R : Type) [CommRing R] [IsLocalRing R] (n : ℕ) : F R n →ₗ[R] F (ResidueField R) n := LinearMap.pi fun i => (Algebra.linearMap R (ResidueField R)).comp (LinearMap.proj i)
private theorem onto (R : Type) [CommRing R] [IsLocalRing R] (n : ℕ) : Function.Surjective (red R n) := by
 intro y
 choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
 exact ⟨x, funext hx⟩
theorem OMA.solution : type_of% @OMA.S_mo_83741.main := by
 classical
 intro R M _ _ _ _ _ _ b r p d hp hd
 constructor
 · intro h ⟨q,hq⟩
   let A := q.comp d
   let L := (Pi.basisFun (ResidueField R) (Fin r)).constr (ResidueField R) (fun i => A (Pi.single i 1))
   have fac : L.restrictScalars R ∘ₗ red R r = A := by
     apply (Pi.basisFun R (Fin r)).ext
     intro i
     rw [Pi.basisFun_apply]
     change L (red R r (Pi.single i 1)) = _
     have he : red R r (Pi.single i 1) = (Pi.basisFun (ResidueField R) (Fin r)) i := by
       ext j
       by_cases e : i = j <;> simp [red, Pi.single_apply, e, eq_comm]
     rw [he, Module.Basis.constr_basis]
   have hs : Function.Surjective L := by
     intro y
     obtain ⟨x,hx⟩ := (hq.comp hd.1) y
     exact ⟨red R r x, (LinearMap.congr_fun fac x).trans hx⟩
   have hh := LinearMap.finrank_le_finrank_of_surjective hs
   exact (Nat.not_le_of_lt h) (by simpa [Module.finrank_pi] using hh)
 · intro h
   by_contra! hb
   let e := Fin.castLEEmb hb
   let T : F R r →ₗ[R] F (ResidueField R) b := LinearMap.pi fun i => (LinearMap.proj (e i)).comp (red R r)
   have ht : LinearMap.ker d ≤ LinearMap.ker T := by
     intro x hx
     ext i
     exact Ideal.Quotient.eq_zero_iff_mem.mpr (hd.2 x hx (e i))
   let Q := (LinearMap.quotKerEquivOfSurjective d hd.1).symm.toLinearMap
   refine h ⟨(LinearMap.ker d).liftQ T ht ∘ₗ Q, ?_⟩
   intro y
   let z : F (ResidueField R) r := Function.extend e y 0
   obtain ⟨x,hx⟩ := onto R r z
   refine ⟨d x, ?_⟩
   have hQ : Q (d x) = (LinearMap.ker d).mkQ x := (LinearEquiv.symm_apply_eq _).mpr rfl
   change (LinearMap.ker d).liftQ T ht (Q (d x)) = y
   rw [hQ]
   change T x = y
   ext i
   change red R r x (e i) = y i
   rw [hx]
   exact e.injective.extend_apply _ _ _
