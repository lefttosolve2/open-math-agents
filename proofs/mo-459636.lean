import OMAStatements.S_mo_459636

namespace OMA.S_mo_459636

open Set Filter

private abbrev Edge := ℕ × ℕ

private def reach (A : AlgebraOn ℕ) (a b : ℕ) (p : Edge) : Prop :=
  ∃ t, Context A t ∧ t a = p.1 ∧ t b = p.2

private def edge (A : AlgebraOn ℕ) (r : Code ℕ) (a b : ℕ) (p : Edge) : Prop :=
  r p.1 p.2 = false ∧ ∃ q : Edge, reach A a b q ∧
    r p.1 q.1 = true ∧ r p.2 q.2 = true

/-- A finite list of representatives for the unequal context images in the quotient. -/
private def covers (A : AlgebraOn ℕ) (r : Code ℕ) (a b : ℕ)
    (P : Finset Edge) : Prop :=
  (∀ p ∈ P, edge A r a b p) ∧
    ∀ q : Edge, reach A a b q → r q.1 q.2 = false →
      ∃ p ∈ P, r p.1 q.1 = true ∧ r p.2 q.2 = true

private abbrev Clause := Edge ⊕ (ℕ × ℕ × Finset Edge)

private def active (A : AlgebraOn ℕ) (r : Code ℕ) : Clause → Prop
  | .inl p => r p.1 p.2 = true
  | .inr (a, b, P) => r a b = false ∧ covers A r a b P

private def holds {C : Type} (c : ℕ → C) : Clause → Prop
  | .inl p => c p.1 = c p.2
  | .inr (_, _, P) => ∃ p ∈ P, c p.1 ≠ c p.2

private def feasible (A : AlgebraOn ℕ) (r : Code ℕ) : Prop :=
  ∃ m : ℕ, ∀ D : Finset Clause, (∀ d ∈ D, active A r d) →
    ∃ c : ℕ → Fin m, ∀ d ∈ D, holds c d

private theorem context_respects {α : Type} {A : AlgebraOn α} {r : Code α} (h : IsCong A r)
    {t : α → α} (ht : Context A t) {a b : α} (hab : r a b = true) :
    r (t a) (t b) = true := by
  induction ht with
  | id => exact hab
  | step j x i ht ih =>
    apply h.2
    intro k
    by_cases hk : k = i
    · subst k
      simpa using ih
    · simpa [Function.update_of_ne hk] using h.1.refl (x k)

private theorem closed_coord {C : Type} [TopologicalSpace C] [DiscreteTopology C]
    (u v : ℕ) : IsClopen {c : ℕ → C | c u = c v} := by
  have hf : Continuous (fun c : ℕ → C => (c u, c v)) :=
    (continuous_apply u).prodMk (continuous_apply v)
  have H : {c : ℕ → C | c u = c v} = (fun c => (c u, c v)) ⁻¹' {p : C × C | p.1 = p.2} := rfl
  rw [H]
  exact ⟨(isClosed_discrete _).preimage hf, (isOpen_discrete _).preimage hf⟩

private theorem clopen_holds (m : ℕ) (d : Clause) :
    IsClopen {c : ℕ → Fin m | holds c d} := by
  cases d with
  | inl p => exact closed_coord _ _
  | inr d =>
    rcases d with ⟨a, b, P⟩
    change IsClopen {c : ℕ → Fin m | ∃ p ∈ P, c p.1 ≠ c p.2}
    rw [show {c : ℕ → Fin m | ∃ p ∈ P, c p.1 ≠ c p.2} =
      ⋃ p ∈ P, {c : ℕ → Fin m | c p.1 ≠ c p.2} by ext c; simp]
    exact ⟨P.finite_toSet.isClosed_biUnion (fun p _ => (closed_coord p.1 p.2).compl.1),
      isOpen_biUnion (fun p _ => (closed_coord p.1 p.2).compl.2)⟩

/-- Compactness gives a single finite coloring for all the finite clauses. -/
private theorem finite_coloring (A : AlgebraOn ℕ) (r : Code ℕ) (h : feasible A r) :
    ∃ (m : ℕ) (c : ℕ → Fin m), ∀ d, active A r d → holds c d := by
  classical
  obtain ⟨m, hm⟩ := h
  let F : {d : Clause // active A r d} → Set (ℕ → Fin m) := fun d => {c | holds c d.val}
  have hF : ∀ d, IsClosed (F d) := fun d => (clopen_holds m d.val).1
  have hfinite : ∀ D : Finset {d : Clause // active A r d}, (⋂ d ∈ D, F d).Nonempty := by
    intro D
    have hD : ∀ d ∈ D.image Subtype.val, active A r d := by
      intro d hd
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
      exact x.property
    obtain ⟨c, hc⟩ := hm (D.image Subtype.val) hD
    refine ⟨c, ?_⟩
    simp only [mem_iInter]
    exact fun d hd => hc d.val (Finset.mem_image_of_mem _ hd)
  obtain ⟨c, hc⟩ := isCompact_univ.inter_iInter_nonempty F hF (by simpa only [univ_inter] using hfinite)
  simp only [univ_inter, mem_iInter] at hc
  exact ⟨m, c, fun d hd => hc ⟨d, hd⟩⟩

private theorem feasible_of_para (A : AlgebraOn ℕ) (r : Code ℕ) (h : Para A r) :
    feasible A r := by
  obtain ⟨m, c, hc⟩ := h
  refine ⟨m, fun D hD => ⟨c, ?_⟩⟩
  intro d hd
  have ha := hD d hd
  cases d with
  | inl p => exact (hc p.1 p.2).mp ha id (Context.id)
  | inr d =>
    rcases d with ⟨a, b, P⟩
    obtain ⟨hab, hP⟩ := ha
    have hsep : ¬ (∀ t, Context A t → c (t a) = c (t b)) := by
      intro ht
      simp [(hc a b).mpr ht] at hab
    push Not at hsep
    obtain ⟨t, ht, hct⟩ := hsep
    have hnt : r (t a) (t b) = false := by
      cases hq : r (t a) (t b)
      · rfl
      · exact False.elim (hct ((hc _ _).mp hq id Context.id))
    obtain ⟨p, hp, hpa, hpb⟩ := hP.2 (t a, t b) ⟨t, ht, rfl, rfl⟩ hnt
    refine ⟨p, hp, ?_⟩
    have hca := (hc _ _).mp hpa id Context.id
    have hcb := (hc _ _).mp hpb id Context.id
    exact fun heq => hct (hca.symm.trans (heq.trans hcb))

private def asSetoid (r : Code ℕ) (h : Equivalence (fun a b => r a b = true)) :
    Setoid ℕ := ⟨_, h⟩

private theorem finite_coordinates {I : Type} {U : Set (I → Bool)}
    (hU : IsOpen U) {f : I → Bool} (hf : f ∈ U) :
    ∃ D : Finset I, ∀ g : I → Bool, (∀ i ∈ D, g i = f i) → g ∈ U := by
  obtain ⟨D, B, hB, hBU⟩ := isOpen_pi_iff.mp hU f hf
  refine ⟨D, fun g hg => hBU ?_⟩
  intro i hi
  rw [hg i hi]
  exact (hB i hi).2

/-- On the quotient, each remaining separation requirement defines a dense open set. -/
private theorem infinite_support_coloring (A : AlgebraOn ℕ) (r : Code ℕ)
    (hr : Equivalence (fun a b => r a b = true)) :
    ∃ c : ℕ → Bool, (∀ a b, r a b = true → c a = c b) ∧
      ∀ a b, (¬ ∃ P, covers A r a b P) →
        ∃ q, reach A a b q ∧ c q.1 ≠ c q.2 := by
  classical
  let S := asSetoid r hr
  let Q := Quotient S
  let proj : ℕ → Q := Quotient.mk S
  have eq_proj (a b : ℕ) : proj a = proj b ↔ r a b = true := Quotient.eq
  let I := {p : Edge // ¬ ∃ P, covers A r p.1 p.2 P}
  let U (p : I) : Set (Q → Bool) :=
    {f | ∃ q, reach A p.val.1 p.val.2 q ∧ f (proj q.1) ≠ f (proj q.2)}
  have hU (p : I) : IsOpen (U p) := by
    change IsOpen {f : Q → Bool | ∃ q, reach A p.val.1 p.val.2 q ∧
      f (proj q.1) ≠ f (proj q.2)}
    rw [show {f : Q → Bool | ∃ q, reach A p.val.1 p.val.2 q ∧
        f (proj q.1) ≠ f (proj q.2)} =
        ⋃ q : {q // reach A p.val.1 p.val.2 q},
          {f : Q → Bool | f (proj q.val.1) ≠ f (proj q.val.2)} by ext f; simp]
    apply isOpen_iUnion
    intro q
    exact isOpen_ne_fun (continuous_apply _) (continuous_apply _)
  have hUd (p : I) : Dense (U p) := by
    rw [dense_iff_inter_open]
    intro V hV hVn
    obtain ⟨f, hf⟩ := hVn
    obtain ⟨D, hD⟩ := finite_coordinates hV hf
    have hpair : ∃ q : Edge, reach A p.val.1 p.val.2 q ∧ r q.1 q.2 = false ∧
        (proj q.1 ∉ D ∨ proj q.2 ∉ D) := by
      by_contra! hn
      let P := ((D.product D).image fun xy => (xy.1.out, xy.2.out)).filter
        (edge A r p.val.1 p.val.2)
      apply p.property
      refine ⟨P, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
      intro q hq hne
      obtain ⟨h₁, h₂⟩ := hn q hq hne
      let x : Edge := ((proj q.1).out, (proj q.2).out)
      have he₁ : r x.1 q.1 = true := (eq_proj _ _).mp (Quotient.out_eq _)
      have he₂ : r x.2 q.2 = true := (eq_proj _ _).mp (Quotient.out_eq _)
      refine ⟨x, Finset.mem_filter.mpr ⟨?_, ?_⟩, he₁, he₂⟩
      · exact Finset.mem_image.mpr ⟨(proj q.1, proj q.2), Finset.mem_product.mpr ⟨h₁, h₂⟩, rfl⟩
      · refine ⟨?_, q, hq, he₁, he₂⟩
        cases hx : r x.1 x.2
        · rfl
        · have := hr.trans (hr.symm he₁) (hr.trans hx he₂)
          simp [hne] at this
    obtain ⟨q, hq, hne, hd⟩ := hpair
    have hneq : proj q.1 ≠ proj q.2 := by simp [eq_proj, hne]
    rcases hd with h₁ | h₂
    · let g := Function.update f (proj q.1) (! f (proj q.2))
      have hg : g ∈ V := hD g fun i hi => by
        have hn : i ≠ proj q.1 := fun e => h₁ (e ▸ hi)
        simp [g, Function.update_of_ne hn]
      have hg' : g ∈ U p := ⟨q, hq, by simp [g, Function.update_of_ne hneq.symm]⟩
      exact ⟨g, hg, hg'⟩
    · let g := Function.update f (proj q.2) (! f (proj q.1))
      have hg : g ∈ V := hD g fun i hi => by
        have hn : i ≠ proj q.2 := fun e => h₂ (e ▸ hi)
        simp [g, Function.update_of_ne hn]
      have hg' : g ∈ U p := ⟨q, hq, by simp [g, Function.update_of_ne hneq]⟩
      exact ⟨g, hg, hg'⟩
  let _ : Countable Q := inferInstanceAs (Countable (Quotient S))
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen hU hUd).nonempty
  refine ⟨f ∘ proj, fun a b hab => congrArg f ((eq_proj a b).mpr hab), ?_⟩
  intro a b hab
  exact (mem_iInter.mp hf) ⟨(a, b), hab⟩

private theorem para_of_feasible (A : AlgebraOn ℕ) (r : Code ℕ)
    (hr : IsCong A r) (h : feasible A r) : Para A r := by
  obtain ⟨m, c, hc⟩ := finite_coloring A r h
  obtain ⟨d, hd, hsep⟩ := infinite_support_coloring A r hr.1
  let enc : Fin m × Bool ↪ Fin (Fintype.card (Fin m × Bool)) :=
    (Fintype.equivFin (Fin m × Bool)).toEmbedding
  refine ⟨_, fun a => enc (c a, d a), ?_⟩
  intro a b
  constructor
  · intro hab t ht
    have h' := context_respects hr ht hab
    exact congrArg enc (Prod.ext (hc (.inl (t a, t b)) h') (hd _ _ h'))
  · intro heq
    by_contra hfalse
    have hab : r a b = false := Bool.eq_false_iff.mpr hfalse
    by_cases hP : ∃ P, covers A r a b P
    · obtain ⟨P, hP⟩ := hP
      obtain ⟨p, hp, hpsep⟩ := hc (.inr (a, b, P)) ⟨hab, hP⟩
      obtain ⟨_, q, ⟨t, ht, ha, hb⟩, hqa, hqb⟩ := hP.1 p hp
      have he : c (t a) = c (t b) := congrArg Prod.fst (enc.injective (heq t ht))
      have h₁ := hc (.inl (p.1, q.1)) hqa
      have h₂ := hc (.inl (p.2, q.2)) hqb
      change c p.1 = c q.1 at h₁
      change c p.2 = c q.2 at h₂
      rw [ha, hb] at he
      exact hpsep (h₁.trans (he.trans h₂.symm))
    · obtain ⟨q, ⟨t, ht, ha, hb⟩, hq⟩ := hsep a b hP
      have he : d (t a) = d (t b) := congrArg Prod.snd (enc.injective (heq t ht))
      rw [ha, hb] at he
      exact hq he

local instance : MeasurableSpace (Code ℕ) := borel (Code ℕ)
local instance : BorelSpace (Code ℕ) := ⟨rfl⟩

private theorem m_coord (a b : ℕ) (x : Bool) : MeasurableSet {r : Code ℕ | r a b = x} :=
  (isClosed_eq ((continuous_apply b).comp (continuous_apply a)) continuous_const).measurableSet

private theorem m_forall {I : Type} [Countable I] {p : I → Code ℕ → Prop}
    (h : ∀ i, MeasurableSet {r | p i r}) : MeasurableSet {r | ∀ i, p i r} := by
  rw [show {r | ∀ i, p i r} = ⋂ i, {r | p i r} by ext r; simp]
  exact MeasurableSet.iInter h

private theorem m_exists {I : Type} [Countable I] {p : I → Code ℕ → Prop}
    (h : ∀ i, MeasurableSet {r | p i r}) : MeasurableSet {r | ∃ i, p i r} := by
  rw [show {r | ∃ i, p i r} = ⋃ i, {r | p i r} by ext r; simp]
  exact MeasurableSet.iUnion h

private theorem m_and {p q : Code ℕ → Prop}
    (hp : MeasurableSet {r | p r}) (hq : MeasurableSet {r | q r}) :
    MeasurableSet {r | p r ∧ q r} := hp.inter hq

private theorem m_imp {p q : Code ℕ → Prop}
    (hp : MeasurableSet {r | p r}) (hq : MeasurableSet {r | q r}) :
    MeasurableSet {r | p r → q r} := by
  classical
  rw [show {r | p r → q r} = {r | p r}ᶜ ∪ {r | q r} by ext r; exact imp_iff_not_or]
  exact hp.compl.union hq

private theorem m_const (p : Prop) : MeasurableSet {_r : Code ℕ | p} := by
  by_cases h : p <;> simp [h]

private theorem m_edge (A : AlgebraOn ℕ) (a b : ℕ) (p : Edge) :
    MeasurableSet {r | edge A r a b p} := by
  apply m_and (m_coord _ _ _)
  apply m_exists
  intro q
  exact m_and (m_const _) (m_and (m_coord _ _ _) (m_coord _ _ _))

private theorem m_covers (A : AlgebraOn ℕ) (a b : ℕ) (P : Finset Edge) :
    MeasurableSet {r | covers A r a b P} := by
  apply m_and
  · exact m_forall fun p => m_imp (m_const _) (m_edge A a b p)
  · apply m_forall
    intro q
    refine m_imp (m_const _) (m_imp (m_coord _ _ _) ?_)
    exact m_exists fun p => m_and (m_const _) (m_and (m_coord _ _ _) (m_coord _ _ _))

private theorem m_active (A : AlgebraOn ℕ) (d : Clause) :
    MeasurableSet {r | active A r d} := by
  cases d with
  | inl p => exact m_coord _ _ _
  | inr p => exact m_and (m_coord _ _ _) (m_covers A _ _ _)

private theorem m_feasible (A : AlgebraOn ℕ) : MeasurableSet {r | feasible A r} := by
  apply m_exists
  intro m
  apply m_forall
  intro D
  exact m_imp (m_forall fun d => m_imp (m_const _) (m_active A d)) (m_const _)

private theorem closed_forall {I : Type} {p : I → Code ℕ → Prop}
    (h : ∀ i, IsClosed {r | p i r}) : IsClosed {r | ∀ i, p i r} := by
  rw [show {r | ∀ i, p i r} = ⋂ i, {r | p i r} by ext r; simp]
  exact isClosed_iInter h

private theorem closed_imp {p q : Code ℕ → Prop}
    (hp : IsOpen {r | p r}) (hq : IsClosed {r | q r}) :
    IsClosed {r | p r → q r} := by
  classical
  rw [show {r | p r → q r} = {r | p r}ᶜ ∪ {r | q r} by ext r; exact imp_iff_not_or]
  exact hp.isClosed_compl.union hq

private theorem closed_cong (A : AlgebraOn ℕ) : IsClosed {r | IsCong A r} := by
  have hCoord (a b : ℕ) : Continuous (fun r : Code ℕ => r a b) :=
    (continuous_apply b).comp (continuous_apply a)
  have hClosed (a b : ℕ) : IsClosed {r : Code ℕ | r a b = true} :=
    isClosed_eq (hCoord a b) continuous_const
  have hOpen (a b : ℕ) : IsOpen {r : Code ℕ | r a b = true} := by
    change IsOpen ((fun r : Code ℕ => r a b) ⁻¹' ({true} : Set Bool))
    exact (isOpen_discrete _).preimage (hCoord a b)
  have hEquiv : {r : Code ℕ | Equivalence (fun a b => r a b = true)} =
      {r | (∀ a, r a a = true) ∧ (∀ a b, r a b = true → r b a = true) ∧
        ∀ a b c, r a b = true → r b c = true → r a c = true} := by
    ext r
    exact ⟨fun h => ⟨h.refl, fun _ _ => h.symm, fun _ _ _ => h.trans⟩,
      fun h => ⟨h.1, h.2.1 _ _, h.2.2 _ _ _⟩⟩
  have hE : IsClosed {r : Code ℕ | Equivalence (fun a b => r a b = true)} := by
    rw [hEquiv]
    exact (closed_forall fun a => hClosed a a).inter
      ((closed_forall fun a => closed_forall fun b => closed_imp (hOpen a b) (hClosed b a)).inter
      (closed_forall fun a => closed_forall fun b => closed_forall fun c =>
        closed_imp (hOpen a b) (closed_imp (hOpen b c) (hClosed a c))))
  change IsClosed ({r : Code ℕ | Equivalence (fun a b => r a b = true)} ∩
    {r : Code ℕ | ∀ j x y, (∀ i, r (x i) (y i) = true) → r (A.op j x) (A.op j y) = true})
  apply hE.inter
  apply closed_forall
  intro j
  apply closed_forall
  intro x
  apply closed_forall
  intro y
  apply closed_imp _ (hClosed _ _)
  change IsOpen ((fun r : Code ℕ => fun i => r (x i) (y i)) ⁻¹'
    {f : Fin (A.arity j) → Bool | ∀ i, f i = true})
  exact (isOpen_discrete _).preimage (continuous_pi fun i => hCoord (x i) (y i))

private theorem upper (A : AlgebraOn ℕ) : MeasurableSet (ParaSet A) := by
  have h : ParaSet A = {r | IsCong A r ∧ feasible A r} := by
    ext r
    exact ⟨fun hr => ⟨hr.1, feasible_of_para A r hr.2⟩,
      fun hr => ⟨hr.1, para_of_feasible A r hr.1 hr.2⟩⟩
  rw [h]
  exact m_and (closed_cong A).measurableSet (m_feasible A)

/-- Two elements agree in all unary contexts after applying the coloring. -/
private def ColorContextRel {α β : Type} (A : AlgebraOn α) (c : α → β) (a b : α) : Prop :=
  ∀ t, Context A t → c (t a) = c (t b)

private theorem color_context_comp {α : Type} {A : AlgebraOn α} {t u : α → α}
    (ht : Context A t) (hu : Context A u) : Context A (t ∘ u) := by
  induction ht with
  | id => simpa only [Function.id_comp] using hu
  | step j x i ht ih =>
      simpa only [Function.comp_assoc] using (Context.step j x i ih)

private theorem color_context_update {α β : Type} {A : AlgebraOn α} {c : α → β}
    (j : Fin A.size) (x : Fin (A.arity j) → α) (i : Fin (A.arity j)) {a b : α}
    (hab : ColorContextRel A c a b) :
    ColorContextRel A c (A.op j (Function.update x i a)) (A.op j (Function.update x i b)) := by
  intro t ht
  let u : α → α := fun a => A.op j (Function.update x i a)
  have huId : Context A (u ∘ id) := Context.step j x i Context.id
  have hu : Context A u := by simpa only [Function.comp_id] using huId
  exact hab (t ∘ u) (color_context_comp ht hu)

private theorem color_context_op {α β : Type} {A : AlgebraOn α} {c : α → β}
    (j : Fin A.size) (x y : Fin (A.arity j) → α)
    (hxy : ∀ i, ColorContextRel A c (x i) (y i)) :
    ColorContextRel A c (A.op j x) (A.op j y) := by
  classical
  have replace (D : Finset (Fin (A.arity j))) (u : Fin (A.arity j) → α)
      (hu : ∀ i ∈ D, ColorContextRel A c (u i) (y i))
      (he : ∀ i ∉ D, u i = y i) : ColorContextRel A c (A.op j u) (A.op j y) := by
    induction D using Finset.induction_on generalizing u with
    | empty =>
        have huy : u = y := funext fun i => he i (by simp)
        subst u
        intro t ht
        rfl
    | @insert i D hi ih =>
        let v := Function.update u i (y i)
        have hv : ∀ k ∈ D, ColorContextRel A c (v k) (y k) := by
          intro k hk
          have hki : k ≠ i := by
            intro h
            exact hi (h ▸ hk)
          simpa only [v, Function.update_of_ne hki] using hu k (Finset.mem_insert.mpr (Or.inr hk))
        have hve : ∀ k ∉ D, v k = y k := by
          intro k hk
          by_cases hki : k = i
          · subst k
            simp [v]
          · simpa only [v, Function.update_of_ne hki] using
              he k (fun h => (Finset.mem_insert.mp h).elim hki hk)
        have huu : Function.update u i (u i) = u := by
          funext k
          by_cases hki : k = i
          · subst k
            simp
          · simp [Function.update_of_ne hki]
        have huv : ColorContextRel A c (A.op j u) (A.op j v) := by
          simpa only [huu, v] using color_context_update j u i (hu i (Finset.mem_insert.mpr (Or.inl rfl)))
        have hvy := ih v hv hve
        intro t ht
        exact (huv t ht).trans (hvy t ht)
  exact replace Finset.univ x (fun i _ => hxy i) (fun i hi => (hi (Finset.mem_univ i)).elim)

private noncomputable def colorContextCode {α β : Type} (A : AlgebraOn α) (c : α → β) : Code α := by
  classical
  exact fun a b => if ColorContextRel A c a b then true else false

private theorem colorContextCode_iff {α β : Type} (A : AlgebraOn α) (c : α → β) (a b : α) :
    colorContextCode A c a b = true ↔ ColorContextRel A c a b := by
  classical
  simp [colorContextCode]

private theorem colorContextCode_isCong {α β : Type} (A : AlgebraOn α) (c : α → β) :
    IsCong A (colorContextCode A c) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a
    exact (colorContextCode_iff A c a a).2 (fun _ _ => rfl)
  · intro a b hab
    exact (colorContextCode_iff A c b a).2 (fun t ht =>
      ((colorContextCode_iff A c a b).1 hab t ht).symm)
  · intro a b d hab hbd
    exact (colorContextCode_iff A c a d).2 (fun t ht =>
      ((colorContextCode_iff A c a b).1 hab t ht).trans
        ((colorContextCode_iff A c b d).1 hbd t ht))
  · intro j x y hxy
    exact (colorContextCode_iff A c _ _).2
      (color_context_op j x y fun i => (colorContextCode_iff A c _ _).1 (hxy i))

private theorem colorContextCode_le_eq {α β : Type} (A : AlgebraOn α) (c : α → β)
    {a b : α} (hab : colorContextCode A c a b = true) : c a = c b :=
  (colorContextCode_iff A c a b).1 hab id Context.id

private theorem colorContextCode_greatest {α β : Type} {A : AlgebraOn α} {c : α → β}
    {r : Code α} (hr : IsCong A r) (hc : ∀ a b, r a b = true → c a = c b) :
    ∀ a b, r a b = true → colorContextCode A c a b = true := by
  intro a b hab
  exact (colorContextCode_iff A c a b).2 (fun t ht => hc _ _ (context_respects hr ht hab))

/-- The coloring definition is equivalent to being the largest congruence
contained in a finite-index equivalence relation. -/
private theorem para_iff_finite_index {α : Type} (A : AlgebraOn α) (r : Code α) :
    Para A r ↔ ∃ e : Setoid α, Finite (Quotient e) ∧ IsCong A r ∧
      (∀ a b, r a b = true → e.r a b) ∧
      (∀ s : Code α, IsCong A s → (∀ a b, s a b = true → e.r a b) →
        ∀ a b, s a b = true → r a b = true) := by
  classical
  constructor
  · rintro ⟨m, c, hc⟩
    let e : Setoid α := ⟨fun a b => c a = c b, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
    let f : Quotient e → Fin m := Quotient.lift c (fun _ _ h => h)
    have hfin : Finite (Quotient e) := Finite.of_injective f (by
      intro q₁ q₂
      refine Quotient.inductionOn₂ q₁ q₂ ?_
      intro a b h
      exact Quotient.sound (show e.r a b from h))
    have hcode : r = colorContextCode A c := by
      funext a b
      have hh := (hc a b).trans (colorContextCode_iff A c a b).symm
      cases ha : r a b <;> cases hb : colorContextCode A c a b <;> simp_all
    rw [hcode]
    exact ⟨e, hfin, colorContextCode_isCong A c, fun _ _ => colorContextCode_le_eq A c,
      fun _ hs hse => colorContextCode_greatest hs hse⟩
  · rintro ⟨e, hfin, hr, hre, hmax⟩
    let _ : Finite (Quotient e) := hfin
    let _ : Fintype (Quotient e) := Fintype.ofFinite (Quotient e)
    let f := Fintype.equivFin (Quotient e)
    let c : α → Fin (Fintype.card (Quotient e)) := fun a => f (Quotient.mk e a)
    have hc (a b : α) : c a = c b ↔ e.r a b :=
      ⟨fun h => Quotient.exact (f.injective h), fun h => congrArg f (Quotient.sound h)⟩
    have hle := colorContextCode_greatest (c := c) hr
      (fun a b h => (hc a b).2 (hre a b h))
    have hge := hmax _ (colorContextCode_isCong A c)
      (fun a b h => (hc a b).1 (colorContextCode_le_eq A c h))
    exact ⟨_, c, fun a b => (show r a b = true ↔ colorContextCode A c a b = true from
      ⟨hle a b, hge a b⟩).trans (colorContextCode_iff A c a b)⟩

/- The fixed algebra witnessing the lower bound. -/
private inductive LowerPoint where
  | sink
  | tag (n : ℕ)
  | root (n i : ℕ)
  | control (n k i : ℕ)
  | probe (k : ℕ) (b : Bool)
  deriving DecidableEq

private def lowerUnary : LowerPoint → LowerPoint
  | .sink => .sink
  | .tag 0 => .sink
  | .tag (n + 1) => .tag n
  | .root n _ => .tag n
  | .control n k i => .tag (Nat.pair n (Nat.pair k i))
  | .probe k _ => .tag k

private def lowerBinary : LowerPoint → LowerPoint → LowerPoint
  | .root n i, .control m k j =>
    if m = n ∧ n ≤ k then .probe k (decide (i = j)) else .sink
  | _, _ => .sink

/-- The first operation ignores its second argument. -/
private def lowerAlgebra : AlgebraOn LowerPoint where
  size := 2
  arity := fun _ => 2
  op j x := if j = 0 then lowerUnary (x 0) else lowerBinary (x 0) (x 1)

private def lowerRel (s : ℕ → Bool) (a b : LowerPoint) : Prop :=
  a = b ∨ ∃ k u v, a = .probe k u ∧ b = .probe k v ∧ s k = false

private theorem lowerRel_refl (s : ℕ → Bool) (a : LowerPoint) : lowerRel s a a :=
  Or.inl rfl

private theorem lowerRel_symm {s : ℕ → Bool} {a b : LowerPoint}
    (h : lowerRel s a b) : lowerRel s b a := by
  rcases h with h | ⟨k, u, v, ha, hb, hk⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨k, v, u, hb, ha, hk⟩

private theorem lowerRel_trans {s : ℕ → Bool} {a b c : LowerPoint}
    (h : lowerRel s a b) (h' : lowerRel s b c) : lowerRel s a c := by
  rcases h with rfl | ⟨k, u, v, rfl, rfl, hk⟩
  · exact h'
  rcases h' with rfl | ⟨l, w, z, he, rfl, hl⟩
  · exact Or.inr ⟨k, u, v, rfl, rfl, hk⟩
  cases he
  exact Or.inr ⟨k, u, z, rfl, rfl, hk⟩

private theorem lowerRel_unary {s : ℕ → Bool} {a b : LowerPoint}
    (h : lowerRel s a b) : lowerRel s (lowerUnary a) (lowerUnary b) := by
  rcases h with rfl | ⟨k, u, v, rfl, rfl, hk⟩ <;> exact Or.inl rfl

private theorem lowerRel_left {s : ℕ → Bool} {a b : LowerPoint}
    (h : lowerRel s a b) (d : LowerPoint) :
    lowerRel s (lowerBinary a d) (lowerBinary b d) := by
  rcases h with rfl | ⟨k, u, v, rfl, rfl, hk⟩
  · exact Or.inl rfl
  · cases d <;> exact Or.inl rfl

private theorem lowerRel_right {s : ℕ → Bool} {a b : LowerPoint}
    (d : LowerPoint) (h : lowerRel s a b) :
    lowerRel s (lowerBinary d a) (lowerBinary d b) := by
  rcases h with rfl | ⟨k, u, v, rfl, rfl, hk⟩
  · exact Or.inl rfl
  · cases d <;> exact Or.inl rfl

private theorem lower_op_rel {R : LowerPoint → LowerPoint → Prop}
    (hu : ∀ {a b}, R a b → R (lowerUnary a) (lowerUnary b))
    (hg : ∀ {a b c d}, R a b → R c d → R (lowerBinary a c) (lowerBinary b d))
    (j : Fin lowerAlgebra.size) (x y : Fin (lowerAlgebra.arity j) → LowerPoint)
    (h : ∀ i, R (x i) (y i)) : R (lowerAlgebra.op j x) (lowerAlgebra.op j y) := by
  change Fin 2 at j
  change Fin 2 → LowerPoint at x y
  change ∀ i : Fin 2, R (x i) (y i) at h
  change R (if j = 0 then lowerUnary (x 0) else lowerBinary (x 0) (x 1))
    (if j = 0 then lowerUnary (y 0) else lowerBinary (y 0) (y 1))
  by_cases hj : j = 0
  · simpa only [if_pos hj] using hu (h 0)
  · simpa only [if_neg hj] using hg (h 0) (h 1)

private def lowerCode (s : ℕ → Bool) : Code LowerPoint
  | .probe k u, .probe l v => decide (k = l) && (decide (u = v) || !s k)
  | a, b => decide (a = b)

private theorem lowerCode_true (s : ℕ → Bool) (a b : LowerPoint) :
    lowerCode s a b = true ↔ lowerRel s a b := by
  cases a <;> cases b <;> simp [lowerCode, lowerRel]
  tauto

private theorem lowerCong (s : ℕ → Bool) : IsCong lowerAlgebra (lowerCode s) := by
  simp only [IsCong, lowerCode_true]
  refine ⟨⟨lowerRel_refl s, lowerRel_symm, lowerRel_trans⟩, ?_⟩
  exact lower_op_rel lowerRel_unary
    (fun hab hcd => lowerRel_trans (lowerRel_left hab _) (lowerRel_right _ hcd))

private theorem lower_context_rel {R : LowerPoint → LowerPoint → Prop}
    (hr : ∀ a, R a a)
    (ho : ∀ j x y, (∀ i, R (x i) (y i)) → R (lowerAlgebra.op j x) (lowerAlgebra.op j y))
    {t : LowerPoint → LowerPoint} (ht : Context lowerAlgebra t)
    {a b : LowerPoint} (hab : R a b) : R (t a) (t b) := by
  induction ht with
  | id => exact hab
  | step j x i ht ih =>
    apply ho
    intro p
    by_cases hp : p = i
    · subst p
      simpa using ih
    · simpa [Function.update_of_ne hp] using hr (x p)

private abbrev LowerObs {β : Type} (c : LowerPoint → β) (a b : LowerPoint) : Prop :=
  ∀ t, Context lowerAlgebra t → c (t a) = c (t b)

private theorem lower_obs_unary {β : Type} {c : LowerPoint → β} {a b : LowerPoint}
    (h : LowerObs c a b) : LowerObs c (lowerUnary a) (lowerUnary b) := by
  have hu : Context lowerAlgebra lowerUnary := by
    convert Context.step (A := lowerAlgebra) (⟨0, by decide⟩ : Fin lowerAlgebra.size)
      (fun _ => LowerPoint.sink) ⟨0, by decide⟩ Context.id using 1
    funext z
    change lowerUnary z = lowerUnary (Function.update (fun _ : Fin 2 => LowerPoint.sink) 0 z 0)
    rw [Function.update_self]
  intro t ht
  have hc : Context lowerAlgebra (t ∘ lowerUnary) := by
    induction ht with
    | id => exact hu
    | step j x i ht ih => exact Context.step j x i ih
  exact h _ hc

private theorem lower_obs_binary {β : Type} {c : LowerPoint → β} {a b : LowerPoint}
    (h : LowerObs c a b) (d : LowerPoint) : c (lowerBinary a d) = c (lowerBinary b d) := by
  have hg : Context lowerAlgebra (fun z => lowerBinary z d) := by
    convert Context.step (A := lowerAlgebra) (⟨1, by decide⟩ : Fin lowerAlgebra.size)
      (fun _ => d) ⟨0, by decide⟩ Context.id using 1
    funext z
    change lowerBinary z d = lowerBinary (Function.update (fun _ : Fin 2 => d) 0 z 0)
      (Function.update (fun _ : Fin 2 => d) 0 z 1)
    rw [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  exact h _ hg

private def lowerMark (s : ℕ → Bool) : LowerPoint → Fin 5 × Bool
  | .sink => (0, false)
  | .tag _ => (1, false)
  | .root _ _ => (2, false)
  | .control _ _ _ => (3, false)
  | .probe k b => (4, s k && b)

private theorem lowerObs_tag {s : ℕ → Bool} {n m : ℕ}
    (h : LowerObs (lowerMark s) (.tag n) (.tag m)) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      have hn := lower_obs_unary h id Context.id
      simp [lowerUnary, lowerMark] at hn
  | succ n ih =>
    cases m with
    | zero =>
      have hn := lower_obs_unary h id Context.id
      simp [lowerUnary, lowerMark] at hn
    | succ m => exact congrArg Nat.succ (ih (lower_obs_unary h))

private def LowerInf : Set (ℕ → Bool) := {s | ∀ n, ∃ k, n ≤ k ∧ s k = true}

private theorem lower_sep {s : ℕ → Bool} (hs : s ∈ LowerInf)
    {a b : LowerPoint} (h : LowerObs (lowerMark s) a b) : lowerRel s a b := by
  have hm := congrArg Prod.fst (h id Context.id)
  cases a <;> cases b <;> simp [lowerMark] at hm
  · exact Or.inl rfl
  · exact Or.inl (congrArg LowerPoint.tag (lowerObs_tag h))
  · rename_i n i m j
    have he : n = m := lowerObs_tag (lower_obs_unary h)
    subst m
    by_cases hij : i = j
    · subst j
      exact Or.inl rfl
    obtain ⟨k, hn, hk⟩ := hs n
    have hb := lower_obs_binary h (.control n k i)
    simp [lowerBinary, lowerMark, hn, hk, Ne.symm hij] at hb
  · rename_i n k i m l j
    have he : Nat.pair n (Nat.pair k i) = Nat.pair m (Nat.pair l j) :=
      lowerObs_tag (lower_obs_unary h)
    have hp := congrArg Nat.unpair he
    simp at hp
    rcases hp with ⟨rfl, rfl, rfl⟩
    exact Or.inl rfl
  · rename_i k u l v
    have he : k = l := lowerObs_tag (lower_obs_unary h)
    subst l
    cases hk : s k with
    | false => exact Or.inr ⟨k, u, v, rfl, rfl, hk⟩
    | true =>
      have hb := congrArg Prod.snd (h id Context.id)
      simp [lowerMark, hk] at hb
      subst v
      exact Or.inl rfl

private theorem lower_para_pos {s : ℕ → Bool} (hs : s ∈ LowerInf) :
    Para lowerAlgebra (lowerCode s) := by
  let e := Fintype.equivFin (Fin 5 × Bool)
  refine ⟨_, e ∘ lowerMark s, fun a b => ?_⟩
  rw [lowerCode_true]
  constructor
  · intro hab t ht
    have hr := lower_context_rel (lowerRel_refl s)
      (lower_op_rel lowerRel_unary
        (fun h₁ h₂ => lowerRel_trans (lowerRel_left h₁ _) (lowerRel_right _ h₂))) ht hab
    rcases hr with he | ⟨k, u, v, he₁, he₂, hk⟩
    · rw [he]
    · simp [he₁, he₂, lowerMark, hk]
  · intro hh
    exact lower_sep hs (fun t ht => e.injective (hh t ht))

private def LowerMerged (s : ℕ → Bool) (n i j : ℕ) (a b : LowerPoint) : Prop :=
  lowerRel s a b ∨ (a = .root n i ∧ b = .root n j) ∨
    (a = .root n j ∧ b = .root n i)

private theorem lower_merged_left_cases {s : ℕ → Bool} {n i j : ℕ}
    (hz : ∀ k, n ≤ k → s k = false) (d : LowerPoint) :
    lowerRel s (lowerBinary (.root n i) d) (lowerBinary (.root n j) d) := by
  cases d <;> try exact Or.inl rfl
  rename_i m k z
  by_cases h : m = n ∧ n ≤ k
  · simp only [lowerBinary, if_pos h]
    exact Or.inr ⟨k, _, _, rfl, rfl, hz k h.2⟩
  · simp [lowerBinary, h, lowerRel]

private theorem lower_merged_closed {s : ℕ → Bool} {n i j : ℕ}
    (hz : ∀ k, n ≤ k → s k = false) :
    ∀ l x y, (∀ p, LowerMerged s n i j (x p) (y p)) →
      LowerMerged s n i j (lowerAlgebra.op l x) (lowerAlgebra.op l y) := by
  apply lower_op_rel
  · intro a b hab
    apply Or.inl
    rcases hab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lowerRel_unary hab
    · exact Or.inl rfl
    · exact Or.inl rfl
  · intro a b c d hab hcd
    apply Or.inl
    apply lowerRel_trans (b := lowerBinary b c)
    · rcases hab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact lowerRel_left hab c
      · exact lower_merged_left_cases hz c
      · exact lower_merged_left_cases hz c
    · rcases hcd with hcd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact lowerRel_right b hcd
      · cases b <;> exact Or.inl rfl
      · cases b <;> exact Or.inl rfl

private theorem lower_para_neg {s : ℕ → Bool} (hpara : Para lowerAlgebra (lowerCode s)) :
    s ∈ LowerInf := by
  classical
  by_contra h
  change ¬ (∀ n, ∃ k, n ≤ k ∧ s k = true) at h
  push Not at h
  obtain ⟨n, hn⟩ := h
  have hz : ∀ k, n ≤ k → s k = false := by
    intro k hk
    specialize hn k hk
    cases hs : s k <;> simp_all
  obtain ⟨m, c, hc⟩ := hpara
  let f : Fin (m + 1) → Fin m := fun i => c (.root n i.val)
  have hni : ¬ Function.Injective f := by
    intro hf
    have hn := Fintype.card_le_of_injective f hf
    simp at hn
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨i, j, hij, hne⟩ := hni
  change c (.root n i.val) = c (.root n j.val) at hij
  have hobs : LowerObs c (.root n i.val) (.root n j.val) := by
    intro t ht
    have hr : LowerMerged s n i.val j.val (t (.root n i.val)) (t (.root n j.val)) :=
      lower_context_rel (fun a => Or.inl (lowerRel_refl s a))
        (lower_merged_closed hz) ht (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rcases hr with hr | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact (hc _ _).mp ((lowerCode_true _ _ _).mpr hr) id Context.id
    · simpa [ha, hb] using hij
    · simpa [ha, hb] using hij.symm
  have hr := (lowerCode_true _ _ _).mp ((hc _ _).mpr hobs)
  rcases hr with he | ⟨k, u, v, he, _⟩
  · exact hne (Fin.ext (LowerPoint.root.inj he).2)
  · cases he

private theorem lower_code_continuous : Continuous lowerCode := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  cases a <;> cases b <;> simp only [lowerCode] <;> try exact continuous_const
  rename_i k u l v
  exact (continuous_of_discreteTopology :
    Continuous (fun x : Bool => decide (k = l) && (decide (u = v) || !x))).comp
      (continuous_apply k)

private def lowerEncode : LowerPoint → ℕ
  | .sink => Nat.pair 0 0
  | .tag n => Nat.pair 1 n
  | .root n i => Nat.pair 2 (Nat.pair n i)
  | .control n k i => Nat.pair 3 (Nat.pair n (Nat.pair k i))
  | .probe k b => Nat.pair 4 (Nat.pair k b.toNat)

private theorem lowerEncode_injective : Function.Injective lowerEncode := by
  intro a b h
  cases a <;> cases b <;> simp_all [lowerEncode, Nat.pair_eq_pair]
  all_goals
    rename_i k u l v
    cases u <;> cases v <;> simp_all

private instance : Countable LowerPoint := ⟨⟨lowerEncode, lowerEncode_injective⟩⟩

private instance : Infinite LowerPoint :=
  Infinite.of_injective LowerPoint.tag (by intro x y h; simpa using h)

private noncomputable def lowerEquiv : LowerPoint ≃ ℕ :=
  Classical.choice (inferInstance : Nonempty (LowerPoint ≃ ℕ))

private def lowerTransport {α β : Type} (e : α ≃ β) (A : AlgebraOn α) : AlgebraOn β where
  size := A.size
  arity := A.arity
  op j x := e (A.op j (e.symm ∘ x))

private theorem lower_context_to {α β : Type} (e : α ≃ β) (A : AlgebraOn α)
    {t : α → α} (ht : Context A t) :
    Context (lowerTransport e A) (e ∘ t ∘ e.symm) := by
  induction ht with
  | id =>
    convert Context.id (A := lowerTransport e A) using 1
    funext z
    simp
  | step j x i ht ih =>
    convert Context.step (A := lowerTransport e A) j (e ∘ x) i ih using 1
    funext z
    change e (A.op j (Function.update x i _)) =
      e (A.op j (e.symm ∘ Function.update (e ∘ x) i _))
    apply congrArg (fun w => e (A.op j w))
    funext v
    by_cases hv : v = i
    · subst v
      simp
    · simp [Function.update_of_ne hv]

private theorem lower_context_from {α β : Type} (e : α ≃ β) (A : AlgebraOn α)
    {t : β → β} (ht : Context (lowerTransport e A) t) :
    Context A (e.symm ∘ t ∘ e) := by
  induction ht with
  | id =>
    convert Context.id (A := A) using 1
    funext z
    simp
  | step j x i ht ih =>
    change Fin A.size at j
    change (Fin (A.arity j) → β) at x
    change Fin (A.arity j) at i
    convert Context.step (A := A) j (e.symm ∘ x) i ih using 1
    funext z
    simp only [Function.comp_apply, lowerTransport, Equiv.symm_apply_apply]
    apply congrArg (A.op j)
    exact Function.comp_update e.symm x i _

private theorem lower_transport_para {α β : Type} (e : α ≃ β) (A : AlgebraOn α)
    (r : Code α) : Para (lowerTransport e A) (fun a b => r (e.symm a) (e.symm b)) ↔
      Para A r := by
  constructor
  · rintro ⟨m, c, hc⟩
    refine ⟨m, c ∘ e, fun a b => ?_⟩
    have h := hc (e a) (e b)
    simp only [Equiv.symm_apply_apply] at h
    rw [h]
    constructor
    · intro hu t ht
      simpa using hu _ (lower_context_to e A ht)
    · intro hu t ht
      simpa using hu _ (lower_context_from e A ht)
  · rintro ⟨m, c, hc⟩
    refine ⟨m, c ∘ e.symm, fun a b => ?_⟩
    rw [hc (e.symm a) (e.symm b)]
    constructor
    · intro hu t ht
      simpa using hu _ (lower_context_from e A ht)
    · intro hu t ht
      simpa using hu _ (lower_context_to e A ht)

private noncomputable def lowerNatAlgebra : AlgebraOn ℕ := lowerTransport lowerEquiv lowerAlgebra

private noncomputable def lowerNatCode (s : ℕ → Bool) : Code ℕ :=
  fun a b => lowerCode s (lowerEquiv.symm a) (lowerEquiv.symm b)

private theorem lower_nat_cong (s : ℕ → Bool) : IsCong lowerNatAlgebra (lowerNatCode s) := by
  have h := lowerCong s
  refine ⟨⟨fun a => h.1.1 _, fun hab => h.1.2 hab, fun hab hbc => h.1.3 hab hbc⟩, ?_⟩
  intro j x y hxy
  simpa [lowerNatAlgebra, lowerTransport, lowerNatCode] using
    h.2 j (lowerEquiv.symm ∘ x) (lowerEquiv.symm ∘ y) hxy

private theorem lower_nat_continuous : Continuous lowerNatCode := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  exact (continuous_apply _).comp ((continuous_apply _).comp lower_code_continuous)

private theorem lower_nat_preimage :
    lowerNatCode ⁻¹' ParaSet lowerNatAlgebra = LowerInf := by
  have hp := lower_transport_para lowerEquiv lowerAlgebra
  ext s
  change (IsCong lowerNatAlgebra (lowerNatCode s) ∧ Para lowerNatAlgebra (lowerNatCode s)) ↔
    s ∈ LowerInf
  exact ⟨fun h => lower_para_neg ((hp _).mp h.2),
    fun h => ⟨lower_nat_cong s, (hp _).mpr (lower_para_pos h)⟩⟩

private theorem lower (hinf : ¬ IsFσ LowerInf) : ∃ A : AlgebraOn ℕ, ¬ IsFσ (ParaSet A) := by
  refine ⟨lowerNatAlgebra, ?_⟩
  rintro ⟨F, hF, hU⟩
  apply hinf
  refine ⟨fun n => lowerNatCode ⁻¹' F n, fun n => (hF n).preimage lower_nat_continuous, ?_⟩
  rw [← lower_nat_preimage, hU, Set.preimage_iUnion]

private theorem lower_inf_not_fsigma : ¬ IsFσ (LowerInf : Set (ℕ → Bool)) := by
  rintro ⟨F, hF, hEq⟩
  have hsubset (n : ℕ) : F n ⊆ LowerInf := by
    rw [hEq]
    exact Set.subset_iUnion F n
  have hdF (n : ℕ) : Dense (F n)ᶜ := by
    refine dense_iff_inter_open.mpr ?_
    rintro U hU ⟨x, hx⟩
    obtain ⟨D, hD⟩ := finite_coordinates hU hx
    let y : ℕ → Bool := fun k => if k ∈ D then x k else false
    refine ⟨y, hD y (fun k hk => by simp [y, hk]), ?_⟩
    change y ∉ F n
    intro hy
    have hyInf := hsubset n hy
    change ∀ m, ∃ k, m ≤ k ∧ y k = true at hyInf
    obtain ⟨k, hk, hky⟩ := hyInf (D.sup id + 1)
    have hkD : k ∉ D := by
      intro h
      have hkSup : k ≤ D.sup id := Finset.le_sup (f := id) h
      omega
    simp [y, hkD] at hky
  let G (n : ℕ) : Set (ℕ → Bool) := {x | ∃ k, n ≤ k ∧ x k = true}
  have hoG (n : ℕ) : IsOpen (G n) := by
    have heq : G n = ⋃ k : ℕ, ⋃ _ : n ≤ k, {x : ℕ → Bool | x k = true} := by
      ext x
      simp [G]
    rw [heq]
    refine isOpen_iUnion fun k => isOpen_iUnion fun _ => ?_
    change IsOpen ((fun x : ℕ → Bool => x k) ⁻¹' ({true} : Set Bool))
    exact (isOpen_discrete _).preimage (continuous_apply k)
  have hdG (n : ℕ) : Dense (G n) := by
    refine dense_iff_inter_open.mpr ?_
    rintro U hU ⟨x, hx⟩
    obtain ⟨D, hD⟩ := finite_coordinates hU hx
    let k := max n (D.sup id + 1)
    let y := Function.update x k true
    refine ⟨y, hD y ?_, ⟨k, le_max_left _ _, by simp [y]⟩⟩
    intro i hi
    have hiSup : i ≤ D.sup id := Finset.le_sup (f := id) hi
    have hkSup : D.sup id + 1 ≤ k := le_max_right _ _
    have hik : i ≠ k := by omega
    exact Function.update_of_ne hik _ _
  have hd : Dense (⋂ n : ℕ, (F n)ᶜ ∩ G n) :=
    dense_iInter_of_isOpen_nat
      (fun n => (hF n).isOpen_compl.inter (hoG n))
      (fun n => (hdF n).inter_of_isOpen_right (hdG n) (hoG n))
  obtain ⟨x, hx⟩ := hd.nonempty
  have hparts (n : ℕ) : x ∈ (F n)ᶜ ∩ G n := Set.mem_iInter.mp hx n
  have hxInf : x ∈ LowerInf := fun n => (hparts n).2
  rw [hEq] at hxInf
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxInf
  exact (hparts n).1 hxn

end OMA.S_mo_459636

theorem OMA.solution : type_of% @OMA.S_mo_459636.main :=
  ⟨OMA.S_mo_459636.upper, OMA.S_mo_459636.lower OMA.S_mo_459636.lower_inf_not_fsigma⟩
