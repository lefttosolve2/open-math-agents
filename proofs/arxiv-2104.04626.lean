import OMAStatements.S_arxiv_2104_04626

open OMA.S_arxiv_2104_04626

private inductive Walk {V : Type*} (E : V → V → Prop) : ℕ → V → V → Prop
  | nil (v : V) : Walk E 0 v v
  | cons {n : ℕ} {v w z : V} : E v w → Walk E n w z → Walk E (n + 1) v z

private theorem appendEdge {V : Type*} {E : V → V → Prop} {n : ℕ} {v w z : V}
    (h : Walk E n v w) (he : E w z) : Walk E (n + 1) v z := by
  induction h with
  | nil => exact .cons he (.nil z)
  | cons e _ ih => exact .cons e (ih he)

private theorem closedWalk {V : Type*} {E : V → V → Prop} {v w : V}
    (h : Relation.TransGen E v w) : ∃ d : ℕ, Walk E (d + 1) v w := by
  induction h with
  | single he => exact ⟨0, .cons he (.nil _)⟩
  | tail _ he ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, appendEdge hd he⟩

private theorem nextEdge {V : Type*} {E : V → V → Prop} {d : ℕ} {v z : V}
    (h : Walk E (d + 1) v z) : ∃ w, E v w ∧ Walk E d w z := by
  cases h with
  | cons he hp => exact ⟨_, he, hp⟩

private theorem finiteFixed {V : Type*} {E : V → V → Prop}
    (hacyclic : ∀ v, ¬ Relation.TransGen E v v)
    (F : (V → Bool) → V → Bool) (hF : Respects E F) (S : Finset V) :
    ∃ bits : V → Bool, ∀ v ∈ S, F bits v = bits v := by
  classical
  let U := {v // v ∈ S}
  let r (a b : U) := Relation.TransGen E b.val a.val
  let : IsTrans U r := ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
  let : Std.Irrefl r := ⟨fun v => hacyclic v.val⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  let partialBits (v : U) (prev : ∀ w, r w v → Bool) (w : V) : Bool :=
    if hw : w ∈ S then if he : r ⟨w, hw⟩ v then prev ⟨w, hw⟩ he else false else false
  let compute (v : U) (prev : ∀ w, r w v → Bool) : Bool := F (partialBits v prev) v.val
  let val := wf.fix compute
  let bits (v : V) : Bool := if hv : v ∈ S then val ⟨v, hv⟩ else false
  refine ⟨bits, fun v hv => ?_⟩
  have heq := wf.fix_eq compute ⟨v, hv⟩
  change val ⟨v, hv⟩ = F (partialBits ⟨v, hv⟩ (fun w _ => val w)) v at heq
  simp only [bits, dif_pos hv]
  rw [heq]
  apply hF v
  intro w he
  by_cases hw : w ∈ S
  · have h : r ⟨w, hw⟩ ⟨v, hv⟩ := Relation.TransGen.single he
    simp [partialBits, hw, h]
  · simp [partialBits, hw]

private theorem fixedOfAcyclic {V : Type*} {E : V → V → Prop}
    (hlocal : ∀ v, {w | E v w}.Finite) (hacyclic : ∀ v, ¬ Relation.TransGen E v v)
    (F : (V → Bool) → V → Bool) (hF : Respects E F) : ∃ x, F x = x := by
  classical
  let fixedAt (v : V) := {x : V → Bool | F x v = x v}
  have hclosed (v : V) : IsClosed (fixedAt v) := by
    let N := {w : V // E v w}
    let : Finite N := hlocal v
    let project (x : V → Bool) (w : N) := x w.val
    let extend (x : N → Bool) (w : V) := if hw : E v w then x ⟨w, hw⟩ else false
    have hp : Continuous project := continuous_pi fun w => continuous_apply w.val
    have hg : Continuous (fun x : N → Bool => F (extend x) v) := continuous_of_discreteTopology
    have heq : (fun x : V → Bool => F x v) = (fun y => F (extend y) v) ∘ project := by
      funext x
      exact hF v x (extend (project x)) (fun w hw => by simp [extend, project, hw])
    apply isClosed_eq _ (continuous_apply v)
    rw [heq]
    exact hg.comp hp
  have hfinite (S : Finset V) : (⋂ v ∈ S, fixedAt v).Nonempty := by
    obtain ⟨x, hx⟩ := finiteFixed hacyclic F hF S
    exact ⟨x, by simpa [fixedAt] using hx⟩
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨x, funext (by simpa [fixedAt] using hx)⟩

private theorem noFixedOfCycle {V : Type*} {E : V → V → Prop} {root : V}
    (hcyc : Relation.TransGen E root root) :
    ∃ F : (V → Bool) → V → Bool, Respects E F ∧ ∀ x, F x ≠ x := by
  classical
  obtain ⟨d, hd⟩ := closedWalk hcyc
  obtain ⟨w, he, hw⟩ := nextEdge hd
  let reaches (v : V) := ∃ k, Walk E k v root
  have advance {v : V} (hv : v ≠ root) (h : reaches v) :
      ∃ u, E v u ∧ ∃ k < Nat.find h, Walk E k u root := by
    have hpath := Nat.find_spec h
    cases hk : Nat.find h with
    | zero =>
      rw [hk] at hpath
      cases hpath
      exact (hv rfl).elim
    | succ k =>
      rw [hk] at hpath
      obtain ⟨u, hu, hwalk⟩ := nextEdge hpath
      exact ⟨u, hu, k, Nat.lt_succ_self k, hwalk⟩
  let next (v : V) (hv : v ≠ root) (h : reaches v) := Classical.choose (advance hv h)
  let F (x : V → Bool) (v : V) : Bool :=
    if hv : v = root then !(x w)
    else if h : reaches v then x (next v hv h) else false
  refine ⟨F, ?_, ?_⟩
  · intro v x y h
    by_cases hv : v = root
    · subst v
      simp [F, h w he]
    · by_cases hr : reaches v
      · have he' : E v (next v hv hr) := (Classical.choose_spec (advance hv hr)).1
        simp [F, hv, hr, h _ he']
      · simp [F, hv, hr]
  intro x hfix
  have agree (k : ℕ) (v : V) (h : reaches v) (hle : Nat.find h ≤ k) : x v = x root := by
    induction k using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases hv : v = root
      · simp [hv]
      · obtain ⟨j, hj, hp⟩ := (Classical.choose_spec (advance hv h)).2
        let u := next v hv h
        have hu : reaches u := ⟨j, hp⟩
        have hmin : Nat.find hu ≤ j := Nat.find_min' hu hp
        have heq := congrFun hfix v
        simp only [F, dif_neg hv, dif_pos h] at heq
        exact heq.symm.trans (ih j (hj.trans_le hle) u hu hmin)
  have hrw : reaches w := ⟨d, hw⟩
  have heq := congrFun hfix root
  simp only [F, dif_pos rfl, ← agree d w hrw (Nat.find_min' hrw hw)] at heq
  cases hx : x w <;> simp [hx] at heq

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_04626.main := by
  classical
  intro V E hlocal
  constructor
  · rintro ⟨F, hF, hnone⟩
    by_contra! hacyclic
    obtain ⟨x, hx⟩ := fixedOfAcyclic hlocal hacyclic F hF
    exact hnone x hx
  · rintro ⟨v, hv⟩
    exact noFixedOfCycle hv
