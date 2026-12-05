import OMAStatements.S_mo_138371

open Finset

namespace OMA.S_mo_138371.Aux
open OMA.S_mo_138371
open scoped Classical

theorem moeb (n : ℕ) (a : Vertex n → Vertex n → ℝ) (P : Setoid (Vertex n)) :
    (∑ f : Vertex n → Vertex n, if component f = P then mass a f else 0) =
        ∑ Q ∈ Iic P, IncidenceAlgebra.mu ℝ Q P * internalMass a Q := by
  refine IncidenceAlgebra.moebius_inversion_bot
    (fun P => ∑ f : Vertex n → Vertex n, if component f = P then mass a f else 0)
    (fun Q => internalMass a Q) ?_ P
  intro Q
  simp only [internalMass]
  rw [Fintype.prod_sum]
  simp only [Fintype.prod_ite_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_Iic, mass]
  congr 1
  apply propext
  constructor
  · intro h
    exact Setoid.eqvGen_le (fun x y hxy => by subst hxy; exact h x)
  · intro h i
    exact h (Relation.EqvGen.rel _ _ rfl)

end OMA.S_mo_138371.Aux


namespace OMA.S_mo_138371.Aux
open OMA.S_mo_138371
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

theorem L1 (S : Finset V) (f : V → V) (h1 : ∀ i, i ∈ S → f i ∈ S) (h2 : ∀ i, i ∉ S → f i ∉ S)
    {x y : V} (h : subsetRel f x y) : (x ∈ S ↔ y ∈ S) := by
  induction h with
  | rel x y hxy =>
    subst hxy
    constructor
    · exact h1 x
    · intro hy; by_contra hx; exact h2 x hx hy
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem L2 (S : Finset V) (f : V → V) (g : S → S) (hg : ∀ x : S, f x = (g x : V))
    {x y : S} (h : subsetRel g x y) : subsetRel f x y := by
  induction h with
  | rel x y hxy =>
    subst hxy
    exact Relation.EqvGen.rel _ _ (hg x)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem L3 (S : Finset V) (f : V → V) (h1 : ∀ i, i ∈ S → f i ∈ S) (h2 : ∀ i, i ∉ S → f i ∉ S)
    (g : S → S) (hg : ∀ x : S, f x = (g x : V))
    {x y : V} (h : subsetRel f x y) : ∀ (hx : x ∈ S) (hy : y ∈ S), subsetRel g ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | rel x y hxy =>
    intro hx hy
    subst hxy
    refine Relation.EqvGen.rel _ _ ?_
    apply Subtype.ext
    exact (hg ⟨x, hx⟩).symm
  | refl x => intro hx hy; exact Relation.EqvGen.refl _
  | symm x y _ ih => intro hx hy; exact Relation.EqvGen.symm _ _ (ih hy hx)
  | trans x y z hxy _ ih1 ih2 =>
    intro hx hz
    have hy : y ∈ S := (L1 S f h1 h2 hxy).1 hx
    exact Relation.EqvGen.trans _ _ _ (ih1 hx hy) (ih2 hy hz)

def Pres (S : Finset V) (f : V → V) : Prop := (∀ i, i ∈ S → f i ∈ S) ∧ (∀ i, i ∉ S → f i ∉ S)

def E (S : Finset V) : {f : V → V // Pres S f} ≃ ((S → S) × (↥(Sᶜ) → ↥(Sᶜ))) where
  toFun f := (fun x => ⟨f.1 x, f.2.1 x x.2⟩,
    fun x => ⟨f.1 x, Finset.mem_compl.2 (f.2.2 x (Finset.mem_compl.1 x.2))⟩)
  invFun gh := ⟨fun x => if hx : x ∈ S then (gh.1 ⟨x, hx⟩ : V) else (gh.2 ⟨x, Finset.mem_compl.2 hx⟩ : V),
    by
      constructor
      · intro i hi; simp [hi]
      · intro i hi
        simp only [hi, dite_false]
        exact Finset.mem_compl.1 (gh.2 _).2⟩
  left_inv f := by
    apply Subtype.ext; funext x
    by_cases hx : x ∈ S <;> simp [hx]
  right_inv gh := by
    ext x
    · simp [x.2]
    · have : (x : V) ∉ S := Finset.mem_compl.1 x.2
      simp [this]

def Cond (S : Finset V) (u : V) (f : V → V) : Prop := ∀ x, x ∈ S ↔ subsetRel f u x

theorem cond_pres (S : Finset V) (u : V) (f : V → V) (h : Cond S u f) : Pres S f := by
  constructor
  · intro i hi
    exact (h _).2 (Relation.EqvGen.trans _ _ _ ((h i).1 hi) (Relation.EqvGen.rel _ _ rfl))
  · intro i hi hfi
    exact hi ((h _).2 (Relation.EqvGen.trans _ _ _ ((h _).1 hfi)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ rfl))))

theorem cond_iff (S : Finset V) (u : V) (hu : u ∈ S) (f : {f : V → V // Pres S f}) :
    Cond S u f.1 ↔ subsetConnected (E S f).1 := by
  have hg : ∀ x : S, f.1 x = (((E S f).1 x : S) : V) := fun x => rfl
  constructor
  · intro h x y
    have h' := L3 S f.1 f.2.1 f.2.2 _ hg
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ((h x).1 x.2)) ((h y).1 y.2)) x.2 y.2
    simpa using h'
  · intro h x
    constructor
    · intro hx
      have := L2 S f.1 _ hg (h ⟨u, hu⟩ ⟨x, hx⟩)
      simpa using this
    · intro hx
      exact (L1 S f.1 f.2.1 f.2.2 hx).1 hu

theorem key (a : V → V → ℝ) (S : Finset V) (u : V) (hu : u ∈ S) :
    (∑ f : V → V, if Cond S u f then mapWeight a f else 0) =
      connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) := by
  have step1 : (∑ f : V → V, if Cond S u f then mapWeight a f else 0) =
      ∑ f : {f : V → V // Pres S f}, if Cond S u f.1 then mapWeight a f.1 else 0 := by
    rw [(Finset.sum_subtype (univ.filter (Pres S)) (p := Pres S) (fun f => by simp)
      (fun f => if Cond S u f then mapWeight a f else 0)).symm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    by_cases h : Cond S u f
    · simp [h, cond_pres S u f h]
    · simp [h]
  rw [step1, ← (E S).symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (g : S → S) (h : ↥(Sᶜ) → ↥(Sᶜ)),
      (if Cond S u ((E S).symm (g, h)).1 then mapWeight a ((E S).symm (g, h)).1 else 0) =
        (if subsetConnected g then mapWeight (restrictMatrix a S) g else 0) *
          mapWeight (restrictMatrix a Sᶜ) h := by
    intro g h
    have hc : Cond S u ((E S).symm (g, h)).1 ↔ subsetConnected g := by
      rw [cond_iff S u hu, Equiv.apply_symm_apply]
    have hw : mapWeight a ((E S).symm (g, h)).1 =
        mapWeight (restrictMatrix a S) g * mapWeight (restrictMatrix a Sᶜ) h := by
      unfold mapWeight
      rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sᶜ]
      congr 1
      · refine Finset.prod_congr rfl (fun x _ => ?_)
        simp [E, restrictMatrix, x.2]
      · refine Finset.prod_congr rfl (fun x _ => ?_)
        have : (x : V) ∉ S := Finset.mem_compl.1 x.2
        simp [E, restrictMatrix, this]
    by_cases hg : subsetConnected g
    · rw [if_pos (hc.2 hg), if_pos hg, hw]
    · rw [if_neg (fun h' => hg (hc.1 h')), if_neg hg, zero_mul]
  simp only [hterm]
  rw [← Finset.sum_mul_sum]
  congr 1
  · unfold connectedTotal
    rw [(Finset.sum_subtype (univ.filter (fun g : S → S => subsetConnected g))
      (p := fun g : S → S => subsetConnected g) (fun f => by simp)
      (fun g => mapWeight (restrictMatrix a S) g)).symm]
    rw [Finset.sum_filter]
  · unfold allMass mapWeight
    rw [Fintype.prod_sum]

end OMA.S_mo_138371.Aux

namespace OMA.S_mo_138371.Aux
open OMA.S_mo_138371
open scoped Classical

theorem sum_cond {V : Type} [Fintype V] [DecidableEq V] (u : V) (f : V → V)
    (c : Finset V → ℝ) :
    (∑ S : Finset V, if Cond S u f then c S else 0) = c (univ.filter (fun x => subsetRel f u x)) := by
  have : ∀ S : Finset V, Cond S u f ↔ S = univ.filter (fun x => subsetRel f u x) := by
    intro S
    unfold Cond
    constructor
    · intro h; ext x; simp [h x]
    · intro h x; subst h; simp
  simp only [this]
  rw [Finset.sum_ite_eq']
  simp

theorem cond_mem {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (u : V) (f : V → V)
    (h : Cond S u f) : u ∈ S := (h u).2 (Relation.EqvGen.refl _)

theorem part1 (V : Type) [Fintype V] [DecidableEq V] (a : V → V → ℝ) (u : V) :
    allMass a = connectedTotal a + ∑ S : Finset V, if u ∈ S ∧ S ≠ univ then
        connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0 := by
  have h1 : allMass a = ∑ S : Finset V, ∑ f : V → V, if Cond S u f then mapWeight a f else 0 := by
    rw [Finset.sum_comm]
    unfold allMass
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [sum_cond u f (fun _ => mapWeight a f)]
    rfl
  rw [h1]
  have h2 : ∀ S : Finset V, (∑ f : V → V, if Cond S u f then mapWeight a f else 0) =
      (if S = univ then connectedTotal a else 0) + (if u ∈ S ∧ S ≠ univ then
        connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0) := by
    intro S
    by_cases hS : S = univ
    · subst hS
      rw [if_pos rfl, if_neg (fun h => h.2 rfl), add_zero]
      unfold connectedTotal
      rw [(Finset.sum_subtype (univ.filter (fun g : V → V => subsetConnected g))
        (p := fun g : V → V => subsetConnected g) (fun f => by simp)
        (fun g => mapWeight a g)).symm]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      have : Cond univ u f ↔ subsetConnected f := by
        constructor
        · intro h x y
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ((h x).1 (mem_univ _)))
            ((h y).1 (mem_univ _))
        · intro h x; simp [h u x]
      simp only [this]
    · rw [if_neg hS, zero_add]
      by_cases hu : u ∈ S
      · rw [if_pos ⟨hu, hS⟩, key a S u hu]
      · rw [if_neg (fun h => hu h.1)]
        refine Finset.sum_eq_zero (fun f _ => ?_)
        rw [if_neg (fun h => hu (cond_mem S u f h))]
  simp only [h2]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem part3 (n : ℕ) (a : Vertex n → Vertex n → ℝ) (u v : Vertex n) :
    pairProbability a u v = ∑ S : Finset (Vertex n),
        if v ∈ S ∧ u ∈ S then
          connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0 := by
  have h1 : pairProbability a u v = ∑ S : Finset (Vertex n), ∑ f : Vertex n → Vertex n,
      if Cond S u f then (if v ∈ S ∧ u ∈ S then mapWeight a f else 0) else 0 := by
    rw [Finset.sum_comm]
    unfold pairProbability
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [sum_cond u f (fun S => if v ∈ S ∧ u ∈ S then mapWeight a f else 0)]
    have : (v ∈ univ.filter (fun x => subsetRel f u x) ∧ u ∈ univ.filter (fun x => subsetRel f u x))
        ↔ (component f).r u v := by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, Relation.EqvGen.refl _⟩⟩
    simp only [this]
    rfl
  rw [h1]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases hS : v ∈ S ∧ u ∈ S
  · rw [if_pos hS, ← key a S u hS.2]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [if_pos hS]
  · rw [if_neg hS]
    refine Finset.sum_eq_zero (fun f _ => ?_)
    rw [if_neg hS]; simp

end OMA.S_mo_138371.Aux

theorem OMA.solution : type_of% @OMA.S_mo_138371.main := by
  refine ⟨fun V _ _ a u => OMA.S_mo_138371.Aux.part1 V a u, ?_⟩
  intro n a ha hrow
  refine ⟨⟨fun f => Finset.prod_nonneg (fun i _ => ha _ _), ?_⟩,
    fun P => OMA.S_mo_138371.Aux.moeb n a P, fun u v => OMA.S_mo_138371.Aux.part3 n a u v⟩
  unfold OMA.S_mo_138371.mass
  rw [← Fintype.prod_sum]
  simp [hrow]
