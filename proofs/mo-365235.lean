import OMAStatements.S_mo_365235

namespace D8Coeff
open scoped Classical
variable {k ι : Type*} [Field k]
abbrev Exp (ι : Type*) := ι →₀ ℕ

def Invariant (c : Multiplicative (Exp ι) →* k) (E : Set (Exp ι ≃+ Exp ι))
    (f : Exp ι → k) : Prop := ∀ e ∈ E,∀ a,
      c (Multiplicative.ofAdd a)*f a=c (Multiplicative.ofAdd (e a))*f (e a)
lemma weight_add (c : Multiplicative (Exp ι) →* k) (a b : Exp ι) :
    c (Multiplicative.ofAdd (a+b))=c (Multiplicative.ofAdd a)*c (Multiplicative.ofAdd b) :=
  c.map_mul _ _
lemma const_inv (c : Multiplicative (Exp ι) →* k) (E : Set (Exp ι ≃+ Exp ι)) (r : k) :
    Invariant c E (fun a => if a=0 then r else 0) := by
  classical
  intro e he a
  by_cases ha : a=0
  · subst a;simp
  · have hea : e a ≠ 0 := by
      intro h
      apply ha
      apply e.injective
      simpa using h
    simp [ha,hea]
lemma add_inv {c : Multiplicative (Exp ι) →* k} {E : Set (Exp ι ≃+ Exp ι)}
    {f g : Exp ι → k} (hf : Invariant c E f) (hg : Invariant c E g) :
    Invariant c E (fun a => f a+g a) := by
  intro e he a
  rw [mul_add,mul_add,hf e he a,hg e he a]
lemma conv_inv {c : Multiplicative (Exp ι) →* k} {E : Set (Exp ι ≃+ Exp ι)}
    {f g : Exp ι → k} (hf : Invariant c E f) (hg : Invariant c E g) :
    Invariant c E (fun a => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a,f p.1*g p.2) := by
  classical
  intro e he a
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_bij (fun p _ => (e p.1,e p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    exact (e.map_add _ _).symm.trans (congrArg e hp)
  · intro p hp q hq hpq
    exact Prod.ext (e.injective (congrArg Prod.fst hpq))
      (e.injective (congrArg Prod.snd hpq))
  · intro q hq
    refine ⟨(e.symm q.1,e.symm q.2),?_,?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
      simpa only [map_add,e.symm_apply_apply] using congrArg e.symm hq
    · simp
  · intro p hp
    have hpa := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← hpa,e.map_add,weight_add,weight_add]
    calc
      (c (Multiplicative.ofAdd p.1)*c (Multiplicative.ofAdd p.2))*(f p.1*g p.2)=
        (c (Multiplicative.ofAdd p.1)*f p.1)*(c (Multiplicative.ofAdd p.2)*g p.2) := by ring
      _=(c (Multiplicative.ofAdd (e p.1))*f (e p.1))*
        (c (Multiplicative.ofAdd (e p.2))*g (e p.2)) := by rw [hf e he,hg e he]
      _=_ := by ring

lemma construct (A : Type*) [CommRing A] [Algebra k A]
    (c : Multiplicative (Exp ι) →* k) (E : Set (Exp ι ≃+ Exp ι))
    (coeff : A → Exp ι → k)
    (hc : ∀ r a,coeff (algebraMap k A r) a=if a=0 then r else 0)
    (ha : ∀ f g a,coeff (f+g) a=coeff f a+coeff g a)
    (hm : ∀ f g a,coeff (f*g) a=∑ p ∈ Finset.HasAntidiagonal.antidiagonal a,coeff f p.1*coeff g p.2) :
    ∃ S : Subalgebra k A,∀ f,f ∈ S ↔ Invariant c E (coeff f) := by
  classical
  have hconst (r : k) : Invariant c E (coeff (algebraMap k A r)) := by
    rw [show coeff (algebraMap k A r)=(fun a => if a=0 then r else 0) from funext (hc r)]
    exact const_inv c E r
  let S : Subalgebra k A :=
    { carrier := {f | Invariant c E (coeff f)}
      zero_mem' := by simpa using hconst 0
      one_mem' := by simpa using hconst 1
      algebraMap_mem' := hconst
      add_mem' := by
        intro f g hf hg
        change Invariant c E (coeff (f+g))
        rw [show coeff (f+g)=(fun a => coeff f a+coeff g a) from funext (ha f g)]
        exact add_inv hf hg
      mul_mem' := by
        intro f g hf hg
        change Invariant c E (coeff (f*g))
        rw [show coeff (f*g)=(fun a => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a,coeff f p.1*coeff g p.2)
          from funext (hm f g)]
        exact conv_inv hf hg }
  exact ⟨S,fun _ => Iff.rfl⟩
end D8Coeff

namespace D8Coeff
lemma whole : ∀ (k : Type*) [Field k] (ι : Type*)
    (c : Multiplicative (ι →₀ ℕ) →* k) (E : Set ((ι →₀ ℕ) ≃+ (ι →₀ ℕ))),
    (∃ A : Subalgebra k (MvPolynomial ι k),∀ f : MvPolynomial ι k,
      f ∈ A ↔ ∀ e ∈ E,∀ a : ι →₀ ℕ,c (Multiplicative.ofAdd a)*MvPolynomial.coeff a f=
        c (Multiplicative.ofAdd (e a))*MvPolynomial.coeff (e a) f) ∧
    (∃ A : Subalgebra k (MvPowerSeries ι k),∀ f : MvPowerSeries ι k,
      f ∈ A ↔ ∀ e ∈ E,∀ a : ι →₀ ℕ,c (Multiplicative.ofAdd a)*MvPowerSeries.coeff a f=
        c (Multiplicative.ofAdd (e a))*MvPowerSeries.coeff (e a) f) := by
  intro k _ ι c E
  classical
  constructor
  · exact construct (MvPolynomial ι k) c E (fun f a => MvPolynomial.coeff a f)
      (fun r a => by simp [MvPolynomial.algebraMap_eq,MvPolynomial.coeff_C,eq_comm])
      (fun f g a => MvPolynomial.coeff_add a f g)
      (fun f g a => MvPolynomial.coeff_mul f g a)
  · exact construct (MvPowerSeries ι k) c E (fun f a => MvPowerSeries.coeff a f)
      (fun r a => by simp [← MvPowerSeries.c_eq_algebraMap,MvPowerSeries.coeff_C])
      (fun f g a => (MvPowerSeries.coeff a).map_add f g)
      (fun f g a => MvPowerSeries.coeff_mul a f g)
end D8Coeff

theorem OMA.solution : type_of% @OMA.S_mo_365235.main := D8Coeff.whole
