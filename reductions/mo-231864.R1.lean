import OMAStatements.S_mo_231864

-- Reduction mo-231864.R1 of Deciding isomorphism between graphs which interpret in the pure set
-- Credit: @para1lel
-- Source: https://mathoverflow.net/questions/231864 (the nonisomorphism search)

namespace OMA.R_mo_231864_R1

open FirstOrder OMA.S_mo_231864

private theorem renaming_realizes {d : ℕ} (φ : Language.empty.Formula (Fin d))
    (π : Equiv.Perm ℕ) (v : Fin d → ℕ) : realizes φ (π ∘ v) ↔ realizes φ v := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let e : Language.empty.Equiv ℕ ℕ :=
    { toEquiv := π, map_fun' := fun f => isEmptyElim f, map_rel' := fun r => isEmptyElim r }
  exact Language.StrongHomClass.realize_formula e φ

private theorem bounded_renaming (s : Finset ℕ) (d : ℕ) (v : Fin d → ℕ) :
    ∃ π : Equiv.Perm ℕ, (∀ a ∈ s, π a = a) ∧
      ∀ i, π (v i) < s.sup id + d + 1 := by
  classical
  let im := Finset.univ.image v
  let fresh := im \ s
  let src := s ∪ im
  let g (x : src) : ℕ :=
    if h : x.val ∈ s then x.val
    else s.sup id + 1 + (fresh.equivFin ⟨x.val, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_union.mp x.2).resolve_left h, h⟩⟩).val
  have hi : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    by_cases hx : x.val ∈ s <;> by_cases hy : y.val ∈ s
    · simpa [g, hx, hy] using hxy
    · have hle : x.val ≤ s.sup id := Finset.le_sup (f := id) hx
      simp only [g, hx, dif_pos, dif_neg hy] at hxy
      omega
    · have hle : y.val ≤ s.sup id := Finset.le_sup (f := id) hy
      simp only [g, hy, dif_pos, dif_neg hx] at hxy
      omega
    · simp only [g, dif_neg hx, dif_neg hy, Nat.add_left_cancel_iff] at hxy
      exact congrArg (fun z : fresh => z.val) (fresh.equivFin.injective (Fin.ext hxy))
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (fun x : src => x.val) g
    Subtype.val_injective hi
  refine ⟨π, fun a ha => ?_, fun i => ?_⟩
  · exact (hπ ⟨a, Finset.mem_union_left _ ha⟩).trans (by simp [g, ha])
  · have him : v i ∈ im := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hπ ⟨v i, Finset.mem_union_right _ him⟩]
    by_cases hs : v i ∈ s
    · have hle : v i ≤ s.sup id := Finset.le_sup (f := id) hs
      simp [g, hs]
      omega
    · have hc : fresh.card ≤ d :=
        (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_image_le.trans (by simp))
      simp only [g, dif_neg hs]
      have hl := (fresh.equivFin ⟨v i, Finset.mem_sdiff.mpr ⟨him, hs⟩⟩).isLt
      omega

private theorem quotient_renaming (D : Description) (hD : D.Valid) (π : Equiv.Perm ℕ) :
    ∃ e : RelIso (D.quotientAdj hD) (D.quotientAdj hD), ∀ v : D.Vertex,
      e (Quotient.mk (D.vertexSetoid hD) v) = Quotient.mk (D.vertexSetoid hD)
        ⟨π ∘ v.val, (renaming_realizes D.domain π v.val).mpr v.2⟩ := by
  let ren (p : Equiv.Perm ℕ) (v : D.Vertex) : D.Vertex :=
    ⟨p ∘ v.val, (renaming_realizes D.domain p v.val).mpr v.2⟩
  have rel (p : Equiv.Perm ℕ) (φ : Language.empty.Formula (Fin (D.arity + D.arity)))
      (v w : D.Vertex) : D.realizesPair φ (ren p v).val (ren p w).val ↔
      D.realizesPair φ v.val w.val := by
    unfold Description.realizesPair
    convert renaming_realizes φ p (Fin.addCases (motive := fun _ => ℕ) v.val w.val) using 2
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [ren, Function.comp_def]
    · intro j
      simp only [Fin.addCases_right, ren, Function.comp_apply]
  let qren (p : Equiv.Perm ℕ) := @Quotient.map _ _ (D.vertexSetoid hD) (D.vertexSetoid hD)
    (ren p) (fun v w h => (rel p D.identification v w).mpr h)
  have inv (p : Equiv.Perm ℕ) (x : Quotient (D.vertexSetoid hD)) : qren p.symm (qren p x) = x := by
    induction x using Quotient.inductionOn with
    | _ v =>
      apply congrArg (Quotient.mk (D.vertexSetoid hD))
      apply Subtype.ext
      funext i
      exact p.symm_apply_apply (v.val i)
  let eqv : Quotient (D.vertexSetoid hD) ≃ Quotient (D.vertexSetoid hD) :=
    ⟨qren π, qren π.symm, inv π, inv π.symm⟩
  refine ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }, fun v => rfl⟩
  intro x y
  induction x using Quotient.inductionOn with
  | _ v =>
    induction y using Quotient.inductionOn with
    | _ w =>
      have adj (a b : D.Vertex) :
          D.quotientAdj hD (Quotient.mk (D.vertexSetoid hD) a)
              (Quotient.mk (D.vertexSetoid hD) b) ↔ D.adjacent a b := by
        refine ⟨?_, fun h => ⟨a, b, rfl, rfl, h⟩⟩
        rintro ⟨a', b', ha, hb, h⟩
        exact (hD.2.2.2 a' a b' b (Quotient.exact ha) (Quotient.exact hb)).mp h
      change D.quotientAdj hD (Quotient.mk _ (ren π v)) (Quotient.mk _ (ren π w)) ↔
        D.quotientAdj hD (Quotient.mk _ v) (Quotient.mk _ w)
      exact (adj _ _).trans ((rel π D.edge v w).trans (adj _ _).symm)

/-- Each finite set of quotient vertices has only finitely many orbits of possible
extensions under automorphisms fixing that set pointwise. -/
theorem finite_extension_orbits (D : Description) (hD : D.Valid)
    (s : Finset (Quotient (D.vertexSetoid hD))) :
    ∃ t : Finset (Quotient (D.vertexSetoid hD)),
      ∀ x, ∃ y ∈ t, ∃ e : RelIso (D.quotientAdj hD) (D.quotientAdj hD),
        (∀ z ∈ s, e z = z) ∧ e x = y := by
  classical
  choose repr hrepr using fun z : Quotient (D.vertexSetoid hD) => Quotient.exists_rep z
  let support := s.biUnion (fun z => Finset.univ.image (repr z).val)
  let b := support.sup id + D.arity + 1
  let names := (Finset.univ : Finset (Fin D.arity → Fin b))
  let valid := names.filter (fun f => realizes D.domain (fun i => (f i).val))
  let t := valid.attach.image (fun (f : valid) => Quotient.mk (D.vertexSetoid hD)
    ⟨fun i => (f.val i).val, (Finset.mem_filter.mp (show f.val ∈ names.filter
      (fun f => realizes D.domain (fun i => (f i).val)) from f.2)).2⟩)
  refine ⟨t, fun x => ?_⟩
  obtain ⟨π, hπ, hv⟩ := bounded_renaming support D.arity (repr x).val
  obtain ⟨e, he⟩ := quotient_renaming D hD π
  have hx : e x = Quotient.mk (D.vertexSetoid hD)
      ⟨π ∘ (repr x).val, (renaming_realizes D.domain π _).mpr (repr x).2⟩ := by
    exact (congrArg e (hrepr x).symm).trans (he (repr x))
  refine ⟨e x, ?_, e, ?_, rfl⟩
  · rw [hx]
    apply Finset.mem_image.mpr
    let f : Fin D.arity → Fin b := fun i => ⟨π ((repr x).val i), hv i⟩
    have hf : f ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (renaming_realizes D.domain π _).mpr (repr x).2⟩
    exact ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩
  · intro z hz
    have hval : π ∘ (repr z).val = (repr z).val := by
      funext i
      exact hπ _ (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [← hrepr z, he]
    exact congrArg (Quotient.mk (D.vertexSetoid hD)) (Subtype.ext hval)

open Order

/-- A countable back-and-forth system of finite partial isomorphisms yields an isomorphism. -/
theorem isomorphism_of_extensions {A B : Type} [Countable A] [Countable B]
    (r : A → A → Prop) (s : B → B → Prop) [DecidableEq (A × B)]
    (good : Finset (A × B) → Prop) (init : good ∅)
    (atomic : ∀ t, good t → ∀ p ∈ t, ∀ q ∈ t,
      (p.1 = q.1 ↔ p.2 = q.2) ∧ (r p.1 q.1 ↔ s p.2 q.2))
    (left : ∀ t, good t → ∀ a, ∃ b, good (insert (a, b) t))
    (right : ∀ t, good t → ∀ b, ∃ a, good (insert (a, b) t)) :
    Nonempty (RelIso r s) := by
  classical
  let P := {t : Finset (A × B) // good t}
  let _ := (nonempty_encodable (A ⊕ B)).some
  let D (i : A ⊕ B) : Cofinal P := match i with
    | .inl a =>
      ⟨{t | ∃ b, (a, b) ∈ t.val}, fun t => by
        obtain ⟨b, hb⟩ := left t.val t.2 a
        exact ⟨⟨insert (a, b) t.val, hb⟩, ⟨b, Finset.mem_insert_self _ _⟩,
          Finset.subset_insert _ _⟩⟩
    | .inr b =>
      ⟨{t | ∃ a, (a, b) ∈ t.val}, fun t => by
        obtain ⟨a, ha⟩ := right t.val t.2 b
        exact ⟨⟨insert (a, b) t.val, ha⟩, ⟨a, Finset.mem_insert_self _ _⟩,
          Finset.subset_insert _ _⟩⟩
  let I := idealOfCofinals (⟨∅, init⟩ : P) D
  have fwd (a : A) : ∃ b, ∃ t ∈ I, (a, b) ∈ t.val := by
    obtain ⟨t, ht, hI⟩ := cofinal_meets_idealOfCofinals _ D (.inl a)
    obtain ⟨b, hb⟩ := ht
    exact ⟨b, t, hI, hb⟩
  have rev (b : B) : ∃ a, ∃ t ∈ I, (a, b) ∈ t.val := by
    obtain ⟨t, ht, hI⟩ := cofinal_meets_idealOfCofinals _ D (.inr b)
    obtain ⟨a, ha⟩ := ht
    exact ⟨a, t, hI, ha⟩
  choose f hf using fwd
  choose g hg using rev
  have common {p q : A × B} (hp : ∃ t ∈ I, p ∈ t.val) (hq : ∃ t ∈ I, q ∈ t.val) :
      (p.1 = q.1 ↔ p.2 = q.2) ∧ (r p.1 q.1 ↔ s p.2 q.2) := by
    obtain ⟨tp, hpI, hpt⟩ := hp
    obtain ⟨tq, hqI, hqt⟩ := hq
    obtain ⟨u, _, hpu, hqu⟩ := I.directed _ hpI _ hqI
    exact atomic u.val u.2 _ (hpu hpt) _ (hqu hqt)
  let eqv : A ≃ B := ⟨f, g, fun a => (common (hg (f a)) (hf a)).1.mpr rfl,
    fun b => (common (hf (g b)) (hg b)).1.mp rfl⟩
  exact ⟨{ toEquiv := eqv, map_rel_iff' := fun {a a'} => (common (hf a) (hf a')).2.symm }⟩

private theorem persistent_choice {A : Type} (t : Finset A) (P : ℕ → A → Prop)
    (decrease : ∀ {m n : ℕ} {a : A}, m ≤ n → P n a → P m a)
    (all : ∀ n, ∃ a ∈ t, P n a) : ∃ a ∈ t, ∀ n, P n a := by
  classical
  by_contra h
  push Not at h
  let bad (a : t) := (h a.val a.2).choose
  obtain ⟨a, ha, hp⟩ := all (t.attach.sup bad)
  have hle : bad ⟨a, ha⟩ ≤ t.attach.sup bad := Finset.le_sup (Finset.mem_attach _ _)
  exact (h a ha).choose_spec (decrease hle hp)

/-- If the two relations have finitely many extension orbits over each finite set,
winning every finite back-and-forth game certifies actual isomorphism. -/
theorem finite_games_characterize_isomorphism {A B : Type} [Countable A] [Countable B]
    [DecidableEq (A × B)] (r : A → A → Prop) (s : B → B → Prop)
    (leftOrbits : ∀ u : Finset A, ∃ v : Finset A, ∀ x, ∃ y ∈ v,
      ∃ e : RelIso r r, (∀ z ∈ u, e z = z) ∧ e x = y)
    (rightOrbits : ∀ u : Finset B, ∃ v : Finset B, ∀ x, ∃ y ∈ v,
      ∃ e : RelIso s s, (∀ z ∈ u, e z = z) ∧ e x = y)
    (W : ℕ → Finset (A × B) → Prop)
    (zero : ∀ t, W 0 t ↔ ∀ p ∈ t, ∀ q ∈ t,
      (p.1 = q.1 ↔ p.2 = q.2) ∧ (r p.1 q.1 ↔ s p.2 q.2))
    (succ : ∀ n t, W (n + 1) t ↔ W n t ∧
      (∀ a, ∃ b, W n (insert (a, b) t)) ∧ (∀ b, ∃ a, W n (insert (a, b) t))) :
    (∀ n, W n ∅) ↔ Nonempty (RelIso r s) := by
  classical
  have decrease {t : Finset (A × B)} {m n : ℕ} (hmn : m ≤ n) : W n t → W m t := by
    induction hmn with
    | refl => exact id
    | step _ ih => exact fun h => ih ((succ _ _).mp h).1
  have rename (e : RelIso r r) (f : RelIso s s) (n : ℕ) (t : Finset (A × B)) :
      W n t → W n (t.image (fun p => (e p.1, f p.2))) := by
    induction n generalizing t with
    | zero =>
      intro h
      apply (zero _).mpr
      intro _ hp _ hq
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q, hq', rfl⟩ := Finset.mem_image.mp hq
      exact ⟨e.injective.eq_iff.trans (((zero t).mp h p hp' q hq').1.trans f.injective.eq_iff.symm),
        e.map_rel_iff.trans (((zero t).mp h p hp' q hq').2.trans f.map_rel_iff.symm)⟩
    | succ n ih =>
      intro h
      obtain ⟨ht, hleft, hright⟩ := (succ n t).mp h
      refine (succ _ _).mpr ⟨ih t ht, ?_, ?_⟩
      · intro a
        obtain ⟨x, rfl⟩ := e.surjective a
        obtain ⟨y, hy⟩ := hleft x
        exact ⟨f y, by simpa only [Finset.image_insert] using ih _ hy⟩
      · intro b
        obtain ⟨y, rfl⟩ := f.surjective b
        obtain ⟨x, hx⟩ := hright y
        exact ⟨e x, by simpa only [Finset.image_insert] using ih _ hx⟩
  have fixed (e : RelIso r r) (f : RelIso s s) (t : Finset (A × B))
      (h : ∀ p ∈ t, (e p.1, f p.2) = p) : t.image (fun p => (e p.1, f p.2)) = t := by
    ext p
    simp only [Finset.mem_image]
    exact ⟨fun ⟨q, hq, hqp⟩ => (hqp.symm.trans (h q hq)) ▸ hq,
      fun hp => ⟨p, hp, h p hp⟩⟩
  constructor
  · intro h
    refine isomorphism_of_extensions r s (fun t => ∀ n, W n t) h
      (fun t ht => (zero t).mp (ht 0)) ?_ ?_
    · intro t ht a
      obtain ⟨v, hv⟩ := rightOrbits (t.image Prod.snd)
      refine persistent_choice v (fun n b => W n (insert (a, b) t)) decrease ?_
        |>.imp (fun _ hb => hb.2)
      intro n
      obtain ⟨x, hx⟩ := ((succ n t).mp (ht (n + 1))).2.1 a
      obtain ⟨y, hy, e, he, hxy⟩ := hv x
      refine ⟨y, hy, ?_⟩
      have hfix := fixed (RelIso.refl r) e t (fun p hp =>
        Prod.ext rfl (he _ (Finset.mem_image_of_mem _ hp)))
      have hm := rename (RelIso.refl r) e n (insert (a, x) t) hx
      rw [Finset.image_insert, hfix] at hm
      simpa only [RelIso.refl_apply, hxy] using hm
    · intro t ht b
      obtain ⟨v, hv⟩ := leftOrbits (t.image Prod.fst)
      refine persistent_choice v (fun n a => W n (insert (a, b) t)) decrease ?_
        |>.imp (fun _ ha => ha.2)
      intro n
      obtain ⟨x, hx⟩ := ((succ n t).mp (ht (n + 1))).2.2 b
      obtain ⟨y, hy, e, he, hxy⟩ := hv x
      refine ⟨y, hy, ?_⟩
      have hfix := fixed e (RelIso.refl s) t (fun p hp =>
        Prod.ext (he _ (Finset.mem_image_of_mem _ hp)) rfl)
      have hm := rename e (RelIso.refl s) n (insert (x, b) t) hx
      rw [Finset.image_insert, hfix] at hm
      simpa only [RelIso.refl_apply, hxy] using hm
  · rintro ⟨e⟩
    have follows (n : ℕ) (t : Finset (A × B)) (ht : ∀ p ∈ t, e p.1 = p.2) : W n t := by
      induction n generalizing t with
      | zero =>
        apply (zero t).mpr
        intro p hp q hq
        rw [← ht p hp, ← ht q hq]
        exact ⟨e.injective.eq_iff.symm, e.map_rel_iff.symm⟩
      | succ n ih =>
        refine (succ n t).mpr ⟨ih t ht, ?_, ?_⟩
        · intro a
          refine ⟨e a, ih _ (fun p hp => ?_)⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · rfl
          · exact ht p hp
        · intro b
          obtain ⟨a, rfl⟩ := e.surjective b
          refine ⟨a, ih _ (fun p hp => ?_)⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · rfl
          · exact ht p hp
    intro n
    exact follows n ∅ (by simp)

/-- Compute the existence of a winning response at a prescribed finite depth. -/
def H1 : Prop := by
  classical
  exact ∃ wins : (Description.Code × Description.Code) → ℕ → Bool,
    Computable₂ wins ∧ ∀ (G H : Description) (hG : G.Valid) (hH : H.Valid),
      let A := Quotient (G.vertexSetoid hG)
      let B := Quotient (H.vertexSetoid hH)
      let W : ℕ → Finset (A × B) → Prop := Nat.rec
        (fun t => ∀ p ∈ t, ∀ q ∈ t,
          (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.quotientAdj hG p.1 q.1 ↔ H.quotientAdj hH p.2 q.2))
        (fun _ prev t => prev t ∧ (∀ a, ∃ b, prev (insert (a, b) t)) ∧
          (∀ b, ∃ a, prev (insert (a, b) t)))
      ∀ n, wins (G.code, H.code) n = true ↔ W n ∅

/-- Recognize positive isomorphism certificates. No stopping condition is required
when the graphs are nonisomorphic. -/
def H2 : Prop :=
  ∃ yes : (Description.Code × Description.Code) → ℕ → Bool,
    Computable₂ yes ∧ ∀ (G H : Description) (hG : G.Valid) (hH : H.Valid),
      (∃ n, yes (G.code, H.code) n = true) ↔
        Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH))

theorem main : H1 → H2 → type_of% @OMA.S_mo_231864.main := by
  classical
  intro h1 h2
  obtain ⟨wins, hwins, wins_spec⟩ := h1
  obtain ⟨yes, hyes, yes_spec⟩ := h2
  let step (p : Description.Code × Description.Code) (n : ℕ) : Option Bool :=
    bif yes p n then some true else bif wins p n then none else some false
  have hstep : Computable₂ step := Computable.cond hyes (Computable.const _) <|
    Computable.cond hwins (Computable.const _) (Computable.const _)
  refine ⟨fun p => Nat.rfindOpt (step p), Partrec.rfindOpt hstep, ?_⟩
  intro G H hG hH
  let A := Quotient (G.vertexSetoid hG)
  let B := Quotient (H.vertexSetoid hH)
  let r := G.quotientAdj hG
  let s := H.quotientAdj hH
  let W : ℕ → Finset (A × B) → Prop := Nat.rec
    (fun t => ∀ p ∈ t, ∀ q ∈ t, (p.1 = q.1 ↔ p.2 = q.2) ∧ (r p.1 q.1 ↔ s p.2 q.2))
    (fun _ prev t => prev t ∧ (∀ a, ∃ b, prev (insert (a, b) t)) ∧
      (∀ b, ∃ a, prev (insert (a, b) t)))
  have quotient_countable (D : Description) (hD : D.Valid) : Countable (Quotient (D.vertexSetoid hD)) := by
    let _ : Countable D.Vertex :=
      (show Function.Injective (fun v : D.Vertex => (v.val : Fin D.arity → ℕ)) from
        Subtype.val_injective).countable
    infer_instance
  let _ : Countable A := quotient_countable G hG
  let _ : Countable B := quotient_countable H hH
  have hgame : (∀ n, W n ∅) ↔ Nonempty (RelIso r s) :=
    finite_games_characterize_isomorphism r s (finite_extension_orbits G hG)
      (finite_extension_orbits H hH) W (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let p := (G.code, H.code)
  have hwin (n : ℕ) : wins p n = true ↔ W n ∅ := wins_spec G H hG hH n
  have hdom : (Nat.rfindOpt (step p)).Dom := by
    apply Nat.rfindOpt_dom.mpr
    by_cases hi : Nonempty (RelIso r s)
    · obtain ⟨n, hn⟩ := (yes_spec G H hG hH).mpr hi
      exact ⟨n, true, by simp [step, show yes p n = true from hn]⟩
    · obtain ⟨n, hn⟩ := not_forall.mp (fun h => hi (hgame.mp h))
      have hw : wins p n = false := Bool.eq_false_iff.mpr (fun h => hn ((hwin n).mp h))
      have hy : yes p n = false := by
        rw [Bool.eq_false_iff]
        exact fun h => hi ((yes_spec G H hG hH).mp ⟨n, h⟩)
      exact ⟨n, false, by simp [step, hw, hy]⟩
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hdom
  refine ⟨b, hb, ?_⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hb
  cases hy : yes p n
  · cases hw : wins p n
    · have hf : b = false := by simpa [step, hy, hw] using hn
      rw [hf]
      exact ⟨fun h => Bool.noConfusion h, fun h => by
        have ht := (hwin n).mpr (hgame.mpr h n)
        exact Bool.noConfusion (hw.symm.trans ht)⟩
    · simp [step, hy, hw] at hn
  · have ht : b = true := by simpa [step, hy] using hn
    rw [ht]
    exact ⟨fun _ => (yes_spec G H hG hH).mp ⟨n, hy⟩, fun _ => rfl⟩

end OMA.R_mo_231864_R1
