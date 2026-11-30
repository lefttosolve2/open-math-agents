import OMAStatements.S_arxiv_2309_04310

open OMA.S_arxiv_2309_04310

private theorem generated_subst {A X Y : Type} {ops : Operations A}
    {sx : Set (X → A)} {sy : Set (Y → A)} {p : X → A} (hp : Generated ops sx p)
    (g : Y → X) (hg : ∀ f ∈ sx, Generated ops sy (f ∘ g)) :
    Generated ops sy (p ∘ g) := by
  induction hp with
  | seed h => exact hg _ h
  | constant a => exact .constant a
  | apply ho f _ ih => exact .apply ho (fun i => f i ∘ g) ih

private theorem generated_trace {A : Type} {ops : Operations A} {D : Set A} {f : D → A} :
    Generated ops ({Subtype.val} : Set (D → A)) f ↔
      ∃ p : A → A, UnaryPolynomial ops p ∧ p ∘ Subtype.val = f := by
  constructor
  · intro hf
    induction hf with
    | seed hf =>
      have he := Set.mem_singleton_iff.mp hf
      exact ⟨id, .seed (Set.mem_singleton _), he.symm⟩
    | constant a => exact ⟨fun _ => a, .constant a, rfl⟩
    | @apply _ o ho fs _ ih =>
      choose ps hpoly heq using ih
      refine ⟨fun x => _ , .apply ho ps hpoly, ?_⟩
      funext x
      exact congrArg o (funext fun i => congrFun (heq i) x)
  · rintro ⟨p, hp, rfl⟩
    exact generated_subst hp Subtype.val (by
      intro f hf
      have he := Set.mem_singleton_iff.mp hf
      subst f
      exact .seed (Set.mem_singleton _))

private theorem polynomial_preserves {A : Type} {ops : Operations A} {p : A → A}
    (hp : UnaryPolynomial ops p) (c : Congruence ops) {x y : A} (hxy : c.eqv.r x y) :
    c.eqv.r (p x) (p y) := by
  induction hp with
  | seed h =>
    rename_i p
    have he := Set.mem_singleton_iff.mp h
    subst p
    exact hxy
  | constant a => exact c.eqv.refl a
  | apply ho f _ ih => exact c.compatible ho _ _ ih

private theorem interpolate_spike {A : Type} [Fintype A] {ops : Operations A}
    (h : StrictUnary ops) (x u v : A) : TripleTest ops x u v := by
  classical
  let D := Finset.univ.filter fun a => a ∈ TripleDomain ops x u v
  have hcp : ∀ a ∈ D, ∀ b ∈ D, Principal ops a b (spike x u v a) (spike x u v b) := by
    intro a ha b hb c hab
    have ha' : a = x ∨ Principal ops x a u v := (Finset.mem_filter.mp ha).2
    have hb' : b = x ∨ Principal ops x b u v := (Finset.mem_filter.mp hb).2
    by_cases hax : a = x
    · subst a
      rcases hb' with (rfl | hb')
      · exact c.eqv.refl _
      · by_cases hbx : b = x
        · subst b
          exact c.eqv.refl _
        · simpa [spike, hbx] using c.eqv.symm (hb' c hab)
    · by_cases hbx : b = x
      · subst b
        simpa [spike, hax] using (ha'.resolve_left hax) c (c.eqv.symm hab)
      · simpa [spike, hax, hbx] using c.eqv.refl u
  obtain ⟨p, hp, hval⟩ := h D (spike x u v) hcp
  apply generated_trace.mpr
  refine ⟨p, hp, ?_⟩
  funext a
  exact hval a.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)

private theorem interpolate {A : Type} {ops : Operations A} (hm : HasMalcevPolynomial ops)
    (ht : ∀ x u v, TripleTest ops x u v) : StrictUnary ops := by
  classical
  obtain ⟨m, hmp, hm1, hm2⟩ := hm
  intro D f
  induction D using Finset.induction_on with
  | empty => exact fun _ => ⟨id, .seed (Set.mem_singleton _), by simp⟩
  | insert x D hx ih =>
    intro hcp
    obtain ⟨p, hp, hpf⟩ := ih fun a ha b hb =>
      hcp a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    let u := p x
    let v := f x
    obtain ⟨q, hq, hqf⟩ := generated_trace.mp (ht x u v)
    have hxdom : x ∈ TripleDomain ops x u v := Or.inl rfl
    have hqx : q x = v := by
      simpa [spike] using congrFun hqf ⟨x, hxdom⟩
    have hqD : ∀ a ∈ D, q a = u := by
      intro a ha
      have hax : a ≠ x := fun e => hx (e ▸ ha)
      have haDom : a ∈ TripleDomain ops x u v := by
        right
        intro c hc
        have h₁ := polynomial_preserves hp c hc
        have h₂ := hcp x (Finset.mem_insert_self _ _) a (Finset.mem_insert_of_mem ha) c hc
        rw [hpf a ha] at h₁
        exact c.eqv.trans h₁ (c.eqv.symm h₂)
      simpa [spike, hax] using congrFun hqf ⟨a, haDom⟩
    let s : A → Fin 3 → A := fun a => ![p a, u, q a]
    refine ⟨m ∘ s, generated_subst hmp s ?_, ?_⟩
    · rintro g ⟨i, rfl⟩
      fin_cases i
      · exact hp
      · exact .constant u
      · exact hq
    · intro a ha
      rcases Finset.mem_insert.mp ha with (rfl | ha)
      · simpa [s, u, v, hqx] using hm2 v u
      · simpa [s, hqD a ha, hpf a ha] using hm1 (f a) u

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_04310.main := by
  intro A _ ops hm
  exact ⟨interpolate_spike, interpolate hm⟩
