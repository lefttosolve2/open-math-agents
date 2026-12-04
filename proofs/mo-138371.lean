import OMAStatements.S_mo_138371
import Mathlib

namespace OMA.X_mo_138371
open OMA.S_mo_138371 Finset Relation

section General
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Rl {α : Type*} (f : α → α) : α → α → Prop := fun i j => f i = j

lemma eqv_restrict (f : V → V) (S : Finset V) (hS : ∀ v, (v ∈ S ↔ f v ∈ S)) (g : S → S)
    (hg : ∀ x : S, (g x : V) = f x) :
    ∀ a b, EqvGen (Rl f) a b → ((a ∈ S ↔ b ∈ S) ∧
      ∀ ha hb, EqvGen (Rl g) (⟨a, ha⟩ : S) ⟨b, hb⟩) := by
  intro a b h
  induction h with
  | rel x y hxy =>
    refine ⟨?_, fun ha hb => EqvGen.rel _ _ (Subtype.ext ?_)⟩
    · rw [← hxy]; exact hS x
    · rw [hg]; exact hxy
  | refl x => exact ⟨Iff.rfl, fun ha hb => EqvGen.refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun ha hb => EqvGen.symm _ _ (ih.2 hb ha)⟩
  | trans x y z _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, fun ha hc =>
      EqvGen.trans _ _ _ (ih1.2 ha (ih1.1.mp ha)) (ih2.2 (ih1.1.mp ha) hc)⟩

lemma eqv_lift (S : Finset V) (f : V → V) (g : S → S) (hg : ∀ x : S, (g x : V) = f x) :
    ∀ x y : S, EqvGen (Rl g) x y → EqvGen (Rl f) x.val y.val := by
  intro x y h
  induction h with
  | rel x y hxy => exact EqvGen.rel _ _ (by show f x.val = y.val; rw [← hg, hxy])
  | refl x => exact EqvGen.refl _
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

noncomputable def comp (f : V → V) (u : V) : Finset V := by
  classical exact univ.filter (fun v => EqvGen (Rl f) u v)

lemma mem_comp {f : V → V} {u v : V} : v ∈ comp f u ↔ EqvGen (Rl f) u v := by
  unfold comp; simp

lemma comp_closed (f : V → V) (u v : V) : v ∈ comp f u ↔ f v ∈ comp f u := by
  rw [mem_comp, mem_comp]
  constructor
  · intro h; exact EqvGen.trans _ _ _ h (EqvGen.rel _ _ rfl)
  · intro h; exact EqvGen.trans _ _ _ h (EqvGen.symm _ _ (EqvGen.rel _ _ rfl))

lemma self_mem_comp (f : V → V) (u : V) : u ∈ comp f u := mem_comp.mpr (EqvGen.refl _)

def ofPair (S : Finset V) (g : S → S) (h : (Sᶜ : Finset V) → (Sᶜ : Finset V)) : V → V :=
  fun v => if hv : v ∈ S then (g ⟨v, hv⟩ : V) else (h ⟨v, Finset.mem_compl.mpr hv⟩ : V)

lemma ofPair_closed (S : Finset V) (g : S → S) (h : (Sᶜ : Finset V) → (Sᶜ : Finset V)) :
    ∀ v, v ∈ S ↔ ofPair S g h v ∈ S := by
  intro v
  by_cases hv : v ∈ S
  · simp only [ofPair, hv, dif_pos, true_iff]
    exact (g ⟨v, hv⟩).2
  · simp only [ofPair, hv, dif_neg, not_false_eq_true, false_iff]
    exact Finset.mem_compl.mp (h ⟨v, Finset.mem_compl.mpr hv⟩).2

lemma ofPair_g (S : Finset V) (g : S → S) (h : (Sᶜ : Finset V) → (Sᶜ : Finset V)) (x : S) :
    (g x : V) = ofPair S g h x := by
  simp [ofPair, x.2]

lemma comp_ofPair (S : Finset V) (u : V) (hu : u ∈ S) (g : S → S) (hg : subsetConnected g)
    (h : (Sᶜ : Finset V) → (Sᶜ : Finset V)) : comp (ofPair S g h) u = S := by
  ext v
  rw [mem_comp]
  constructor
  · intro hv
    exact (eqv_restrict _ S (ofPair_closed S g h) g (ofPair_g S g h) u v hv).1.mp hu
  · intro hv
    exact eqv_lift S _ g (ofPair_g S g h) ⟨u, hu⟩ ⟨v, hv⟩ (hg _ _)

lemma closed_of (f : V → V) (u : V) (S : Finset V) (hf : comp f u = S) :
    ∀ v, v ∈ S ↔ f v ∈ S := by
  rw [← hf]; exact comp_closed f u

def toG (f : V → V) (S : Finset V) (hS : ∀ v, v ∈ S ↔ f v ∈ S) : S → S :=
  fun x => ⟨f x, (hS x).mp x.2⟩

def toH (f : V → V) (S : Finset V) (hS : ∀ v, v ∈ S ↔ f v ∈ S) :
    (Sᶜ : Finset V) → (Sᶜ : Finset V) :=
  fun x => ⟨f x, Finset.mem_compl.mpr (fun hfx => (Finset.mem_compl.mp x.2) ((hS x).mpr hfx))⟩

lemma toG_conn (f : V → V) (u : V) (S : Finset V) (hf : comp f u = S) (hu : u ∈ S) :
    subsetConnected (toG f S (closed_of f u S hf)) := by
  intro x y
  have hx : EqvGen (Rl f) u x := by rw [← mem_comp, hf]; exact x.2
  have hy : EqvGen (Rl f) u y := by rw [← mem_comp, hf]; exact y.2
  have hxy : EqvGen (Rl f) x y := EqvGen.trans _ _ _ (EqvGen.symm _ _ hx) hy
  exact (eqv_restrict f S (closed_of f u S hf) _ (fun _ => rfl) x y hxy).2 x.2 y.2

noncomputable def pairEquiv (u : V) (S : Finset V) (hu : u ∈ S) :
    {f : V → V // comp f u = S} ≃
      {g : S → S // subsetConnected g} × ((Sᶜ : Finset V) → (Sᶜ : Finset V)) where
  toFun f := (⟨toG f.1 S (closed_of f.1 u S f.2), toG_conn f.1 u S f.2 hu⟩,
    toH f.1 S (closed_of f.1 u S f.2))
  invFun p := ⟨ofPair S p.1.1 p.2, comp_ofPair S u hu p.1.1 p.1.2 p.2⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ S
    · simp [ofPair, hv, toG]
    · simp [ofPair, hv, toH]
  right_inv p := by
    refine Prod.ext (Subtype.ext (funext fun x => Subtype.ext ?_)) (funext fun x => Subtype.ext ?_)
    · simp [ofPair, x.2, toG]
    · have : (x : V) ∉ S := Finset.mem_compl.mp x.2
      simp [ofPair, this, toH]

lemma weight_split (a : V → V → ℝ) (S : Finset V) (f : V → V) (hS : ∀ v, v ∈ S ↔ f v ∈ S) :
    mapWeight a f = mapWeight (restrictMatrix a S) (toG f S hS) *
      mapWeight (restrictMatrix a Sᶜ) (toH f S hS) := by
  unfold mapWeight restrictMatrix
  rw [← Finset.prod_mul_prod_compl S (fun i => a i (f i)),
    ← Finset.prod_coe_sort S (fun i => a i (f i)),
    ← Finset.prod_coe_sort Sᶜ (fun i => a i (f i))]
  rfl

lemma allMass_eq (a : V → V → ℝ) : allMass a = ∑ f : V → V, mapWeight a f := by
  unfold allMass mapWeight
  exact Fintype.prod_sum (fun i j => a i j)

lemma decomp (a : V → V → ℝ) (u : V) (S : Finset V) (hu : u ∈ S) :
    (∑ f : V → V, if comp f u = S then mapWeight a f else 0) =
      connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) := by
  classical
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (univ.filter fun f : V → V => comp f u = S) (p := fun f => comp f u = S)
    (by simp)]
  rw [Fintype.sum_equiv (pairEquiv u S hu) _
    (fun p => mapWeight (restrictMatrix a S) p.1.1 * mapWeight (restrictMatrix a Sᶜ) p.2)
    (fun f => weight_split a S f.1 (closed_of f.1 u S f.2))]
  rw [Fintype.sum_prod_type, allMass_eq]
  unfold connectedTotal
  rw [Finset.sum_mul_sum]

lemma conn_iff (f : V → V) (u : V) : comp f u = univ ↔ subsetConnected f := by
  constructor
  · intro h x y
    have hx : EqvGen (Rl f) u x := mem_comp.mp (h ▸ Finset.mem_univ x)
    have hy : EqvGen (Rl f) u y := mem_comp.mp (h ▸ Finset.mem_univ y)
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ hx) hy
  · intro h
    ext v
    simp only [Finset.mem_univ, iff_true]
    exact mem_comp.mpr (h u v)

lemma sum_split (a : V → V → ℝ) (u : V) (P : Finset V → Prop) [DecidablePred P] :
    (∑ f : V → V, if P (comp f u) then mapWeight a f else 0) =
      ∑ S : Finset V, if P S then
        (∑ f : V → V, if comp f u = S then mapWeight a f else 0) else 0 := by
  classical
  have : ∀ f : V → V, (if P (comp f u) then mapWeight a f else 0) =
      ∑ S : Finset V, if P S then (if comp f u = S then mapWeight a f else 0) else 0 := by
    intro f
    rw [Finset.sum_eq_single (comp f u)]
    · simp
    · intro S _ hS
      split_ifs with h1 h2
      · exact absurd h2.symm hS
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  split_ifs <;> simp

lemma G_eq (a : V → V → ℝ) (u : V) (S : Finset V) :
    (∑ f : V → V, if comp f u = S then mapWeight a f else 0) =
      if u ∈ S then connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0 := by
  split_ifs with hu
  · exact decomp a u S hu
  · apply Finset.sum_eq_zero
    intro f _
    rw [if_neg]
    intro h
    exact hu (h ▸ self_mem_comp f u)

lemma connTotal_eq (a : V → V → ℝ) (u : V) :
    (∑ f : V → V, if comp f u = univ then mapWeight a f else 0) = connectedTotal a := by
  classical
  unfold connectedTotal
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (univ.filter fun f : V → V => comp f u = univ)
    (p := fun f => subsetConnected f) (by simp [conn_iff])]

lemma part1 (a : V → V → ℝ) (u : V) :
    allMass a = connectedTotal a + ∑ S : Finset V, if u ∈ S ∧ S ≠ univ then
        connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0 := by
  classical
  have h0 := sum_split a u (fun _ => True)
  simp only [if_true] at h0
  rw [allMass_eq, h0]
  have hpt : ∀ S : Finset V,
      (∑ f : V → V, if comp f u = S then mapWeight a f else 0) =
        (if S = univ then (∑ f : V → V, if comp f u = univ then mapWeight a f else 0) else 0) +
        (if u ∈ S ∧ S ≠ univ then
          connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0) := by
    intro S
    by_cases hS : S = univ
    · subst hS
      simp
    · rw [if_neg hS, zero_add, G_eq]
      by_cases hu : u ∈ S
      · rw [if_pos hu, if_pos ⟨hu, hS⟩]
      · rw [if_neg hu, if_neg (fun h => hu h.1)]
  rw [Finset.sum_congr rfl (fun S _ => hpt S), Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), connTotal_eq]

end General

end OMA.X_mo_138371

open OMA.S_mo_138371 OMA.X_mo_138371 Finset Relation in
theorem OMA.solution : type_of% @OMA.S_mo_138371.main := by
  classical
  refine ⟨fun V _ _ a u => part1 a u, ?_⟩
  intro n a ha hrow
  have hmass : ∀ f, mass a f = mapWeight a f := fun f => rfl
  refine ⟨⟨fun f => Finset.prod_nonneg (fun i _ => ha _ _), ?_⟩, ?_, ?_⟩
  · simp_rw [hmass]
    rw [← allMass_eq]
    unfold allMass
    simp [hrow]
  · intro P
    let g : Setoid (Vertex n) → ℝ := fun Q =>
      ∑ f : Vertex n → Vertex n, if component f = Q then mass a f else 0
    have hle : ∀ (f : Vertex n → Vertex n) (Q : Setoid (Vertex n)),
        component f ≤ Q ↔ ∀ i, Q.r i (f i) := by
      intro f Q
      constructor
      · intro h i
        exact h (EqvGen.rel _ _ rfl)
      · intro h x y hxy
        induction hxy with
        | rel x y hxy => rw [← hxy]; exact h x
        | refl x => exact Q.refl' x
        | symm x y _ ih => exact Q.symm' ih
        | trans x y z _ _ ih1 ih2 => exact Q.trans' ih1 ih2
    have hint : ∀ Q, internalMass a Q = ∑ R ∈ Iic Q, g R := by
      intro Q
      unfold internalMass
      rw [Fintype.prod_sum]
      have e1 : ∀ f : Vertex n → Vertex n,
          (∏ i, if Q.r i (f i) then a i (f i) else 0) =
            ∑ R ∈ Iic Q, if component f = R then mass a f else 0 := by
        intro f
        rw [Finset.prod_ite_zero, Finset.sum_ite_eq]
        by_cases h : component f ≤ Q
        · rw [if_pos (Finset.mem_Iic.mpr h), if_pos]
          · rfl
          · intro i _; exact (hle f Q).mp h i
        · rw [if_neg (fun h' => h (Finset.mem_Iic.mp h')), if_neg]
          intro h'
          exact h ((hle f Q).mpr (fun i => h' i (Finset.mem_univ i)))
      simp_rw [e1]
      rw [Finset.sum_comm]
    have := IncidenceAlgebra.moebius_inversion_bot (𝕜 := ℝ) g (fun Q => internalMass a Q) hint P
    convert this using 1
  · intro u v
    unfold pairProbability
    have e : ∀ f : Vertex n → Vertex n,
        (if (component f).r u v then mass a f else 0) =
          if v ∈ comp f u then mapWeight a f else 0 := by
      intro f
      have : (component f).r u v ↔ v ∈ comp f u := by
        rw [mem_comp]; exact Iff.rfl
      by_cases h : v ∈ comp f u
      · rw [if_pos (this.mpr h), if_pos h]; rfl
      · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
    rw [Finset.sum_congr rfl (fun f _ => e f), sum_split a u (fun S => v ∈ S)]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [G_eq]
    by_cases hv : v ∈ S <;> by_cases hu : u ∈ S <;> simp [hv, hu]
