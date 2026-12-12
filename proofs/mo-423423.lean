import OMAStatements.S_mo_423423
import Mathlib
open OMA.S_mo_423423

theorem OMA.S_mo_423423.rf_ext {ω η : RosenlichtForm} (h1 : ω.res1 = η.res1) (h2 : ω.reg1 = η.reg1)
    (h3 : ω.res2 = η.res2) (h4 : ω.reg2 = η.reg2) : ω = η := by
  cases ω; cases η
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem OMA.S_mo_423423.nr_ext {a b : NodalRing} (h1 : a.p = b.p) (h2 : a.q = b.q) : a = b := by
  cases a; cases b
  simp only at h1 h2
  subst h1 h2
  rfl

theorem OMA.S_mo_423423.sumFin_eq : ∀ (n : ℕ) (f : Fin n → ℤ), sumFin n f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by
    rw [sumFin, OMA.S_mo_423423.sumFin_eq n, Fin.sum_univ_succ]
    rfl

theorem OMA.S_mo_423423.mul_eq (f g : Series) (n : ℕ) :
    Series.mul f g n = ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
  rw [Series.mul, OMA.S_mo_423423.sumFin_eq, Fin.sum_univ_eq_sum_range (fun i => f i * g (n - i))]

theorem OMA.S_mo_423423.shift_mul (f g : Series) :
    Series.shift (Series.mul f g) =
      Series.add (Series.smul (g 0) (Series.shift f)) (Series.mul f (Series.shift g)) := by
  funext n
  simp only [Series.shift, Series.add, Series.smul, OMA.S_mo_423423.mul_eq]
  rw [Finset.sum_range_succ, Nat.sub_self, add_comm]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : n + 1 - i = n - i + 1 := by have := Finset.mem_range.mp hi; omega
    rw [this]

/-- Fiber-product power series computations: x·y = 0 since the branch components vanish; the
residue map is additive and A-linear because shift(P·Q) = Q(0)·shift(P) + P·shift(Q); cons/shift
give the explicit inverse, and the residue sequence statements follow from r₁ + r₂ = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_423423.main := by
  refine ⟨⟨fun n => ?_, fun n => ?_⟩, fun x y => ⟨by simp [wedge2], by simp [wedge2]⟩,
    fun a b => ⟨?_, ?_⟩, ⟨rfl, rfl, fun n => rfl, fun n => ?_⟩, ⟨fun a => ?_, fun ω => ?_⟩,
    ⟨fun α1 β1 α2 β2 h => ?_, fun ω => ?_, fun r => ⟨⟨r, fun _ => 0, -r, fun _ => 0, by omega⟩, rfl⟩,
      fun a => ?_⟩⟩
  · simp [NodalRing.mul, NodalRing.yGen, OMA.S_mo_423423.mul_eq]
  · simp [NodalRing.mul, NodalRing.xGen, OMA.S_mo_423423.mul_eq]
  · exact OMA.S_mo_423423.rf_ext (by simp [poincareRes, NodalRing.add, RosenlichtForm.add, Series.add])
      rfl (by simp [poincareRes, NodalRing.add, RosenlichtForm.add, Series.add]; ring)
      (by funext n; simp [poincareRes, NodalRing.add, RosenlichtForm.add, Series.add, Series.neg,
        Series.shift]; ring)
  · refine OMA.S_mo_423423.rf_ext ?_ ?_ ?_ ?_
    · simp [poincareRes, NodalRing.mul, RosenlichtForm.smul, OMA.S_mo_423423.mul_eq]
    · simp only [poincareRes, NodalRing.mul, RosenlichtForm.smul]
      exact OMA.S_mo_423423.shift_mul _ _
    · simp [poincareRes, NodalRing.mul, RosenlichtForm.smul, OMA.S_mo_423423.mul_eq]
    · simp only [poincareRes, NodalRing.mul, RosenlichtForm.smul]
      rw [OMA.S_mo_423423.shift_mul]
      funext n
      simp only [Series.neg, Series.add, Series.smul, Series.shift, OMA.S_mo_423423.mul_eq,
        Finset.sum_neg_distrib, mul_neg]
      ring
  · simp [poincareRes, NodalRing.one, Series.neg, Series.shift, Series.cons]
  · refine OMA.S_mo_423423.nr_ext ?_ ?_
    · funext n; cases n <;> rfl
    · funext n; cases n <;> simp [poincareResInv, poincareRes, Series.cons, Series.neg, Series.shift]
  · refine OMA.S_mo_423423.rf_ext rfl rfl ?_ ?_
    · simp [poincareResInv, poincareRes, Series.cons]
    · funext n; simp [poincareResInv, poincareRes, Series.cons, Series.neg, Series.shift]
  · simp only [regularForm, RosenlichtForm.mk.injEq, true_and] at h
    exact ⟨h.1, h.2⟩
  · constructor
    · intro h
      have h2 : ω.res2 = 0 := by have := ω.res_sum; omega
      exact ⟨ω.reg1, ω.reg2, OMA.S_mo_423423.rf_ext h rfl h2 rfl⟩
    · rintro ⟨α, β, rfl⟩; rfl
  · constructor
    · intro h
      refine ⟨Series.shift a.p, Series.neg (Series.shift a.q), OMA.S_mo_423423.rf_ext h rfl ?_ rfl⟩
      simp [poincareRes, regularForm, ← a.glue, h]
    · rintro ⟨α, β, h⟩
      have := congrArg RosenlichtForm.res1 h
      simpa [poincareRes, regularForm] using this
