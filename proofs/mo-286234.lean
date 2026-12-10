import OMAStatements.S_mo_286234
import Mathlib

open Function in
theorem Yfib (f : ℕ+ → ℕ+) (n : ℕ) (hn : 0 < n) (o : OMA.S_mo_286234.InvariantOrbits f n) :
    Nonempty ({x : {x : ℕ+ // minimalPeriod f x = n} //
      (⟨periodicOrbit f x.val, x, rfl⟩ : OMA.S_mo_286234.InvariantOrbits f n) = o} ≃ Fin n) := by
  obtain ⟨⟨r, hrn⟩, hro⟩ := o.2
  have hr : r ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.1 (hrn ▸ hn)
  let φ : Fin n → {x : {x : ℕ+ // minimalPeriod f x = n} //
      (⟨periodicOrbit f x.val, x, rfl⟩ : OMA.S_mo_286234.InvariantOrbits f n) = o} :=
    fun k => ⟨⟨f^[k] r, by rw [minimalPeriod_apply_iterate hr]; exact hrn⟩,
      Subtype.ext (by
        show periodicOrbit f (f^[k] r) = o.val
        rw [periodicOrbit_apply_iterate_eq hr]; exact hro)⟩
  refine ⟨(Equiv.ofBijective φ ⟨?_, ?_⟩).symm⟩
  · intro k l hkl
    have h : f^[k.val] r = f^[l.val] r := congrArg (fun z => z.val.val) hkl
    have := iterate_injOn_Iio_minimalPeriod (f := f) (x := r)
      (by simp [hrn, k.2] : k.val ∈ Set.Iio (minimalPeriod f r))
      (by simp [hrn, l.2] : l.val ∈ Set.Iio (minimalPeriod f r)) h
    exact Fin.ext this
  · rintro ⟨⟨y, hyn⟩, hyo⟩
    have hy : y ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.1 (hyn ▸ hn)
    have h1 : periodicOrbit f y = periodicOrbit f r := by
      have := congrArg Subtype.val hyo
      simp only at this
      rw [this, ← hro]
    have h2 : y ∈ periodicOrbit f r := h1 ▸ self_mem_periodicOrbit hy
    obtain ⟨m, hm⟩ := (mem_periodicOrbit_iff hr).1 h2
    refine ⟨⟨m % n, Nat.mod_lt _ hn⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    show f^[m % n] r = y
    rw [← hrn, iterate_mod_minimalPeriod_eq, hm]

open Function in
theorem OMA.solution : type_of% @OMA.S_mo_286234.main := by
  intro f n hn
  let g : {x : ℕ+ // minimalPeriod f x = n} → OMA.S_mo_286234.InvariantOrbits f n :=
    fun x => ⟨periodicOrbit f x.val, x, rfl⟩
  have e := fun o => Classical.choice (Yfib f n hn o)
  exact ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ _))⟩
