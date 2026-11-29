import OMAStatements.S_mo_403284
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  classical
  let L := AlgebraicClosure K
  let e : K →+* L := algebraMap K L
  let i : Fin n := ⟨0, by omega⟩
  let a : Fin n → K := fun _ => 0
  have hb : ∃ b : Fin n → K, MvPolynomial.eval b f ≠ MvPolynomial.eval a f := by
    by_contra! h
    apply hf (MvPolynomial.eval a f)
    apply MvPolynomial.funext
    intro x
    simpa using h x
  obtain ⟨b, hb⟩ := hb
  let line : Fin n → L[X] := fun j => C (e (a j)) + C (e (b j - a j)) * X
  let p : L[X] := MvPolynomial.eval₂Hom (C.comp e) line f
  have h_eval (t : L) : p.eval t =
      MvPolynomial.eval₂ e (fun j => e (a j) + e (b j - a j) * t) f := by
    change evalRingHom t (MvPolynomial.eval₂Hom (C.comp e) line f) = _
    rw [MvPolynomial.map_eval₂Hom]
    have hc : (evalRingHom t).comp (C.comp e) = e := by
      ext x
      simp
    simp [hc, line]
  have h0 : p.eval 0 = e (MvPolynomial.eval a f) := by
    rw [h_eval]
    simpa using
      (MvPolynomial.map_eval₂Hom (RingHom.id K) a e f).symm
  have h1 : p.eval 1 = e (MvPolynomial.eval b f) := by
    rw [h_eval]
    simpa [add_sub_cancel] using
      (MvPolynomial.map_eval₂Hom (RingHom.id K) b e f).symm
  have hp : 0 < p.natDegree := by
    by_contra! h
    have heq : p.eval 1 = p.eval 0 := by
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)]
      simp
    exact hb (e.injective (h1.symm.trans (heq.trans h0)))
  let q : L[X] := p.comp (X ^ 2)
  have hq : 2 ≤ q.natDegree := by
    simpa [q, natDegree_comp] using (show 2 ≤ p.natDegree * 2 by omega)
  have hqn : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hqu : ¬ IsUnit q := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  have hqi : ¬ Irreducible q := fun h => by
    have hd := IsAlgClosed.degree_eq_one_of_irreducible L h
    have hd' : q.natDegree = 1 := by
      rw [degree_eq_natDegree hqn] at hd
      exact WithBot.coe_eq_coe.mp hd
    omega
  let into : L[X] →+* MvPolynomial (Fin n) L :=
    eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
  let out : MvPolynomial (Fin n) L →+* L[X] :=
    MvPolynomial.eval₂Hom C (fun _ => X)
  have retract (g : L[X]) : out (into g) = g := by
    have h : out.comp into = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro c
        simp [out, into]
      · simp [out, into]
    exact RingHom.congr_fun h g
  let u : Fin n → MvPolynomial (Fin n) K := fun j =>
    MvPolynomial.C (a j) + MvPolynomial.C (b j - a j) * MvPolynomial.X i ^ 2
  refine ⟨u, ?_⟩
  have hv : MvPolynomial.map e (MvPolynomial.eval₂Hom MvPolynomial.C u f) = into q := by
    let square : L[X] →+* L[X] := eval₂RingHom C (X ^ 2)
    change _ = into (square (MvPolynomial.eval₂Hom (C.comp e) line f))
    simp only [MvPolynomial.map_eval₂Hom]
    have hc : (MvPolynomial.map e).comp MvPolynomial.C =
        into.comp (square.comp (C.comp e)) := by
      ext x
      simp [into, square]
    rw [hc]
    congr 2
    funext j
    simp [u, line, into, square]
  change _ ≠ 0 ∧ ¬ IsUnit (MvPolynomial.map e _) ∧ ¬ Irreducible (MvPolynomial.map e _)
  rw [hv]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hqn (by rw [← retract q, h, map_zero])
  · intro h
    exact hqu (retract q ▸ h.map out)
  · intro h
    obtain ⟨r, s, heq, hr, hs⟩ : ∃ r s, q = r * s ∧ ¬ IsUnit r ∧ ¬ IsUnit s := by
      simpa [irreducible_iff, hqu] using hqi
    rcases h.isUnit_or_isUnit (show into q = into r * into s by rw [← map_mul, ← heq]) with h' | h'
    · exact hr (retract r ▸ h'.map out)
    · exact hs (retract s ▸ h'.map out)
