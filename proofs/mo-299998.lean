import OMAStatements.S_mo_299998
import Mathlib

namespace Charts
variable {K : Type} [Field K] {n : ℕ}
private def vec (i : Fin n) (f : Fin i.val → K) (j : Fin n) : K :=
  if h : j.val < i.val then f ⟨j.val,h⟩ else if j = i then 1 else 0
private theorem nz (i : Fin n) (f : Fin i.val → K) : vec i f ≠ 0 := by
  intro h
  simpa [vec] using congrFun h i
private def point (s : Σ i : Fin n, Fin i.val → K) := Projectivization.mk K (vec s.1 s.2) (nz _ _)
private theorem inj : Function.Injective (@point K _ n) := by
  rintro ⟨i,f⟩ ⟨j,g⟩ h
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
  change a • vec j g = vec i f at ha
  have an : a ≠ 0 := by
    rintro rfl
    exact nz i f (by simpa using ha.symm)
  have ij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have e := congrFun ha j
      simp [vec, Pi.smul_apply, smul_eq_mul, not_lt.mpr h.le, ne_of_gt h] at e
      contradiction
    · exact h
    · have e := congrFun ha i
      simp [vec, Pi.smul_apply, smul_eq_mul, not_lt.mpr h.le, ne_of_gt h] at e
  subst j
  have one : a = 1 := by simpa [vec, Pi.smul_apply, smul_eq_mul] using congrFun ha i
  subst a
  suffices f = g by subst g; rfl
  funext k
  let t : Fin n := ⟨k.val, lt_trans k.isLt i.isLt⟩
  simpa [vec,t,k.isLt] using (congrFun ha t).symm
private theorem surj : Function.Surjective (@point K _ n) := by
  classical
  intro p
  let s := Finset.univ.filter (fun t => p.rep t ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply p.rep_nonzero
    ext j
    by_contra hj
    exact h ⟨j, by simpa [s] using hj⟩
  let i := s.max' hs
  have hi : p.rep i ≠ 0 := by simpa [s] using s.max'_mem hs
  let f : Fin i.val → K := fun k => p.rep ⟨k.val, lt_trans k.isLt i.isLt⟩ / p.rep i
  refine ⟨⟨i,f⟩, ?_⟩
  calc
    point ⟨i,f⟩ = Projectivization.mk K p.rep p.rep_nonzero := by
      change Projectivization.mk K (vec i f) (nz i f) = _
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
      refine ⟨(p.rep i)⁻¹, ?_⟩
      funext j
      change (p.rep i)⁻¹ * p.rep j = vec i f j
      rcases lt_trichotomy j i with h | h | h
      · simp [vec, show j.val < i.val from h, f, div_eq_mul_inv, mul_comm]
      · subst j
        simp [vec,hi]
      · have z : p.rep j = 0 := by
          by_contra hj
          exact (not_le.mpr h) (s.le_max' j (by simpa [s] using hj))
        simp [vec,not_lt.mpr h.le,ne_of_gt h,z]
    _ = p := p.mk_rep
private noncomputable def cells (K : Type) [Field K] (n : ℕ) :=
  Equiv.ofBijective (@point K _ n) ⟨inj,surj⟩
end Charts

theorem OMA.solution : type_of% @OMA.S_mo_299998.main := by
  refine ⟨fun K _ n => ⟨Charts.cells K n⟩, ?_, ?_⟩
  · intro K _ _ n
    classical
    rw [← Nat.card_congr (Charts.cells K n), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  · intro n
    simp [Finset.card_powersetCard]
