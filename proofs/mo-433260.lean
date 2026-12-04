import OMAStatements.S_mo_433260

namespace OMA.Mo433260

open OMA.S_mo_433260

section Completion

variable {V C D : Type*} [AddGroup V] [AddGroup C]

-- Affine lines are fibers of the projections. The extra point for each
-- direction lies on the line at infinity and on all lines of that direction.
def onLine (projection : D → V →+ C) : Option (D × C) → Sum V D → Prop
  | none, .inl _ => False
  | none, .inr _ => True
  | some (d, c), .inl x => projection d x = c
  | some (d, _), .inr e => e = d

instance [DecidableEq C] [DecidableEq D] (projection : D → V →+ C)
    (l : Option (D × C)) (p : Sum V D) : Decidable (onLine projection l p) := by
  cases l with
  | none => cases p <;> unfold onLine <;> infer_instance
  | some l => rcases l with ⟨d, c⟩; cases p <;> unfold onLine <;> infer_instance

def labeledInc [DecidableEq C] [DecidableEq D] {n : ℕ} (projection : D → V →+ C)
    (pointIndex : Sum V D ≃ Fin n) (lineIndex : Option (D × C) ≃ Fin n) : Inc n :=
  fun l p => decide (onLine projection (lineIndex.symm l) (pointIndex.symm p))

lemma labeledInc_true [DecidableEq C] [DecidableEq D] {n : ℕ} (projection : D → V →+ C)
    (pointIndex : Sum V D ≃ Fin n) (lineIndex : Option (D × C) ≃ Fin n) (l p : Fin n) :
    labeledInc projection pointIndex lineIndex l p = true ↔
      onLine projection (lineIndex.symm l) (pointIndex.symm p) :=
  Iff.of_eq decide_eq_true_eq

lemma commonLine (projection : D → V →+ C)
    (cover : ∀ x : V, x ≠ 0 → ∃ d, projection d x = 0) :
    ∀ p q : Sum V D, p ≠ q → ∃ l, onLine projection l p ∧ onLine projection l q
  | .inl x, .inl y, h => by
    obtain ⟨d, hd⟩ := cover (x - y) (by
      intro hxy
      exact h (congrArg Sum.inl (sub_eq_zero.mp hxy)))
    exact ⟨some (d, projection d y), sub_eq_zero.mp ((map_sub _ _ _).symm.trans hd), rfl⟩
  | .inl x, .inr d, _ => ⟨some (d, projection d x), rfl, rfl⟩
  | .inr d, .inl x, _ => ⟨some (d, projection d x), rfl, rfl⟩
  | .inr _, .inr _, _ => ⟨none, trivial, trivial⟩

lemma commonLine_unique (projection : D → V →+ C)
    (unique : ∀ (x : V), x ≠ 0 → ∀ d e, projection d x = 0 → projection e x = 0 → d = e)
    (p q : Sum V D) (l m : Option (D × C)) :
    onLine projection l p → onLine projection l q →
    onLine projection m p → onLine projection m q → p = q ∨ l = m := by
  intro hp hq hp' hq'
  by_cases hpq : p = q
  · exact Or.inl hpq
  apply Or.inr
  cases l with
  | none =>
    cases m with
    | none => rfl
    | some dc => rcases dc with ⟨d, c⟩; cases p <;> cases q <;> simp_all [onLine]
  | some dc =>
    rcases dc with ⟨d, c⟩
    cases m with
    | none => cases p <;> cases q <;> simp_all [onLine]
    | some ef =>
      rcases ef with ⟨e, f⟩
      cases p with
      | inr a => cases q <;> simp_all [onLine]
      | inl x =>
        cases q with
        | inr a => simp_all [onLine]
        | inl y =>
          simp only [onLine] at hp hq hp' hq'
          have hde := unique (x - y)
            (fun h => hpq (congrArg Sum.inl (sub_eq_zero.mp h))) d e
            (by rw [map_sub, hp, hq, sub_self])
            (by rw [map_sub, hp', hq', sub_self])
          subst e
          rw [← hp, ← hp']

lemma labeledPlane [DecidableEq C] [DecidableEq D] {n : ℕ}
    (projection : D → V →+ C)
    (pointIndex : Sum V D ≃ Fin n) (lineIndex : Option (D × C) ≃ Fin n)
    (spread : ∀ x : V, x ≠ 0 →
      ∃ d, projection d x = 0 ∧ ∀ e, projection e x = 0 → e = d)
    (d₀ d₁ d₂ : D) (h₀₁ : d₀ ≠ d₁) (h₂₀ : d₂ ≠ d₀) (h₂₁ : d₂ ≠ d₁)
    (c : C) (hc : c ≠ 0) : isPlane (labeledInc projection pointIndex lineIndex) := by
  classical
  let : Membership (Fin n) (Fin n) :=
    ⟨fun l p => labeledInc projection pointIndex lineIndex l p = true⟩
  change Nonempty (Configuration.ProjectivePlane (Fin n) (Fin n))
  have mem (p : Sum V D) (l : Option (D × C)) :
      pointIndex p ∈ lineIndex l ↔ onLine projection l p := by
    change labeledInc projection pointIndex lineIndex (lineIndex l) (pointIndex p) = true ↔ _
    rw [labeledInc_true, lineIndex.symm_apply_apply, pointIndex.symm_apply_apply]
  have cover (x : V) (hx : x ≠ 0) : ∃ d, projection d x = 0 := by
    obtain ⟨d, hd, _⟩ := spread x hx
    exact ⟨d, hd⟩
  have unique (x : V) (hx : x ≠ 0) (d e : D)
      (hd : projection d x = 0) (he : projection e x = 0) : d = e := by
    obtain ⟨a, _, ha⟩ := spread x hx
    exact (ha d hd).trans (ha e he).symm
  have join (p q : Fin n) (h : p ≠ q) : ∃ l : Fin n, p ∈ l ∧ q ∈ l := by
    obtain ⟨x, rfl⟩ := pointIndex.surjective p
    obtain ⟨y, rfl⟩ := pointIndex.surjective q
    obtain ⟨l, hx, hy⟩ := commonLine projection cover x y (fun e => h (congrArg pointIndex e))
    exact ⟨lineIndex l, (mem x l).mpr hx, (mem y l).mpr hy⟩
  let : Configuration.HasLines (Fin n) (Fin n) :=
    { exists_point := by
        intro l
        obtain ⟨l, rfl⟩ := lineIndex.surjective l
        cases l with
        | none => exact ⟨pointIndex (.inl 0), fun h => (mem _ _).mp h⟩
        | some dc =>
          rcases dc with ⟨d, a⟩
          by_cases h : d₀ = d
          · exact ⟨pointIndex (.inr d₁), fun hp => h₀₁ (h.trans ((mem _ _).mp hp).symm)⟩
          · exact ⟨pointIndex (.inr d₀), fun hp => h ((mem _ _).mp hp)⟩
      exists_line := by
        intro p
        obtain ⟨p, rfl⟩ := pointIndex.surjective p
        cases p with
        | inl x => exact ⟨lineIndex none, fun h => (mem _ _).mp h⟩
        | inr d =>
          by_cases h : d = d₀
          · exact ⟨lineIndex (some (d₁, 0)), fun hp => h₀₁ (h.symm.trans ((mem _ _).mp hp))⟩
          · exact ⟨lineIndex (some (d₀, 0)), fun hp => h ((mem _ _).mp hp)⟩
      eq_or_eq := by
        intro p q l m
        obtain ⟨p, rfl⟩ := pointIndex.surjective p
        obtain ⟨q, rfl⟩ := pointIndex.surjective q
        obtain ⟨l, rfl⟩ := lineIndex.surjective l
        obtain ⟨m, rfl⟩ := lineIndex.surjective m
        intro hp hq hp' hq'
        exact (commonLine_unique projection unique p q l m
          ((mem _ _).mp hp) ((mem _ _).mp hq) ((mem _ _).mp hp') ((mem _ _).mp hq')).imp
          (congrArg pointIndex) (congrArg lineIndex)
      mkLine := fun {p q} h => Classical.choose (join p q h)
      mkLine_ax := fun {p q} h => Classical.choose_spec (join p q h) }
  let hasPoints : Configuration.HasPoints (Fin n) (Fin n) :=
    Configuration.HasLines.hasPoints rfl
  exact ⟨{ hasPoints, ‹Configuration.HasLines (Fin n) (Fin n)› with
    exists_config := by
      refine ⟨pointIndex (.inr d₂), pointIndex (.inl 0), pointIndex (.inr d₀),
        lineIndex (some (d₁, c)), lineIndex (some (d₀, 0)), lineIndex (some (d₁, 0)), ?_⟩
      simp only [mem, onLine, map_zero]
      exact ⟨h₂₀, h₂₁, hc.symm, trivial, trivial, h₀₁, trivial, h₀₁⟩ }⟩

end Completion

abbrev K := ZMod 3
abbrev Pair := K × K
abbrev Vector := Pair × Pair

-- Coordinates on F₃[i], with i² = -1. The first six kernels are graphs
-- of multiplication by e + f i with f ≠ 0. The other four are tF₃².
def bigValue (d : Fin 10) (v : Vector) : Pair :=
  let ((a, b), (c, h)) := v
  if d.val < 6 then
    let e : K := (d.val % 3 : ℕ)
    let f : K := (d.val / 3 + 1 : ℕ)
    (c - e * a + f * b, h - f * a - e * b)
  else if d.val < 9 then
    let m : K := (d.val - 6 : ℕ)
    (b - m * a, h - m * c)
  else (a, c)

def bigProjection (d : Fin 10) : Vector →+ Pair where
  toFun := bigValue d
  map_zero' := by
    unfold bigValue
    split_ifs <;> simp
  map_add' := by
    rintro ⟨⟨a, b⟩, ⟨c, h⟩⟩ ⟨⟨a', b'⟩, ⟨c', h'⟩⟩
    unfold bigValue
    split_ifs <;> apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

def smallValue (d : Fin 4) (x : Pair) : K :=
  if d.val < 3 then x.2 - (d.val : K) * x.1 else x.1

def smallProjection (d : Fin 4) : Pair →+ K where
  toFun := smallValue d
  map_zero' := by
    simp [smallValue]
  map_add' := by
    intro x y
    unfold smallValue
    split_ifs
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
    · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma bigSpread : ∀ x : Vector, x ≠ 0 →
    ∃ d : Fin 10, bigProjection d x = 0 ∧ ∀ e : Fin 10, bigProjection e x = 0 → e = d := by
  decide +kernel

lemma smallSpread : ∀ x : Pair, x ≠ 0 →
    ∃ d : Fin 4, smallProjection d x = 0 ∧ ∀ e : Fin 4, smallProjection e x = 0 → e = d := by
  decide +kernel

def liftDirection (d : Fin 4) : Fin 10 :=
  ⟨6 + d.val, by omega⟩

lemma liftDirection_injective : Function.Injective liftDirection := by
  intro d e h
  apply Fin.ext
  simpa [liftDirection] using congrArg Fin.val h

def liftPoint : Sum Pair (Fin 4) → Sum Vector (Fin 10)
  | .inl x => .inl (x, 0)
  | .inr d => .inr (liftDirection d)

def liftLine : Option (Fin 4 × K) → Option (Fin 10 × Pair)
  | none => none
  | some (d, c) => some (liftDirection d, (c, 0))

lemma liftPoint_injective : Function.Injective liftPoint := by
  intro x y h
  cases x <;> cases y <;> simp_all [liftPoint, liftDirection_injective.eq_iff]

lemma liftLine_injective : Function.Injective liftLine := by
  intro l m h
  cases l with
  | none => cases m <;> simp_all [liftLine]
  | some l =>
    rcases l with ⟨d, c⟩
    cases m with
    | none => simp [liftLine] at h
    | some m =>
      rcases m with ⟨e, b⟩
      simp_all [liftLine, liftDirection_injective.eq_iff]

lemma liftProjection : ∀ (d : Fin 4) (x : Pair),
    bigProjection (liftDirection d) (x, 0) = (smallProjection d x, 0) := by
  decide +kernel

lemma lift_preserves : ∀ l p, onLine bigProjection (liftLine l) (liftPoint p) ↔
    onLine smallProjection l p
  | none, .inl _ => Iff.rfl
  | none, .inr _ => Iff.rfl
  | some (d, c), .inl x => by
    simp [liftLine, liftPoint, onLine, liftProjection]
  | some (d, _), .inr e => liftDirection_injective.eq_iff

-- The two involutions have affine formulas (x, y) ↦ (x + u y, -y).
def pointAction (u : Bool) : Vector →+ Vector where
  toFun := fun ((a, b), (c, d)) =>
    let k : K := if u then 1 else 0
    ((a + k * c, b + k * d), (-c, -d))
  map_zero' := by simp
  map_add' := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

def directionAction (u : Bool) (d : Fin 10) : Fin 10 :=
  (if u then [1, 0, 5, 4, 3, 2] else [3, 5, 4, 0, 2, 1]).getD d.val d

def representative (d : Fin 10) (c : Pair) : Vector :=
  if d.val < 6 then (0, c)
  else if d.val < 9 then ((0, c.1), (0, c.2))
  else ((c.1, 0), (c.2, 0))

lemma representative_spec : ∀ (d : Fin 10) (c : Pair),
    bigProjection d (representative d c) = c := by
  decide +kernel

lemma pointAction_involutive : ∀ u : Bool, Function.Involutive (pointAction u) := by
  change ∀ (u : Bool) (x : Vector), pointAction u (pointAction u x) = x
  decide +kernel

lemma directionAction_involutive : ∀ u : Bool, Function.Involutive (directionAction u) := by
  change ∀ (u : Bool) (d : Fin 10), directionAction u (directionAction u d) = d
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma action_preserves_kernel : ∀ (u : Bool) (d : Fin 10) (x : Vector),
    bigProjection (directionAction u d) (pointAction u x) = 0 ↔ bigProjection d x = 0 := by
  decide +kernel

lemma pointAction_fixed : ∀ (u : Bool) (x : Vector), pointAction u x = x ↔ x.2 = 0 := by
  decide +kernel

lemma directionAction_fixed : ∀ (u : Bool) (d : Fin 10), directionAction u d = d ↔
    ∃ e : Fin 4, liftDirection e = d := by
  decide +kernel


def movePoint (u : Bool) : Sum Vector (Fin 10) → Sum Vector (Fin 10)
  | .inl x => .inl (pointAction u x)
  | .inr d => .inr (directionAction u d)

def moveLine (u : Bool) : Option (Fin 10 × Pair) → Option (Fin 10 × Pair)
  | none => none
  | some (d, c) =>
    some (directionAction u d, bigProjection (directionAction u d)
      (pointAction u (representative d c)))

lemma movePoint_involutive (u : Bool) : Function.Involutive (movePoint u)
  | .inl x => congrArg Sum.inl (pointAction_involutive u x)
  | .inr d => congrArg Sum.inr (directionAction_involutive u d)

-- The difference between an affine point and a representative of the
-- line lies in its direction exactly when the point lies on the line.
lemma transportFiber (u : Bool) (d : Fin 10) (c : Pair) (x : Vector) :
    bigProjection (directionAction u d) (pointAction u x) =
      bigProjection (directionAction u d) (pointAction u (representative d c)) ↔
    bigProjection d x = c := by
  calc
    _ ↔ bigProjection (directionAction u d) (pointAction u (x - representative d c)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
    _ ↔ bigProjection d (x - representative d c) = 0 := action_preserves_kernel u d _
    _ ↔ _ := by rw [map_sub, representative_spec, sub_eq_zero]

lemma moveLine_involutive (u : Bool) : Function.Involutive (moveLine u) := by
  rintro (_ | ⟨d, c⟩)
  · rfl
  · let c' := bigProjection (directionAction u d) (pointAction u (representative d c))
    have h := (transportFiber u (directionAction u d) c' (pointAction u (representative d c))).mpr rfl
    rw [directionAction_involutive u d, pointAction_involutive u (representative d c),
      representative_spec] at h
    change some (directionAction u (directionAction u d),
      bigProjection (directionAction u (directionAction u d))
        (pointAction u (representative (directionAction u d) c'))) = some (d, c)
    rw [directionAction_involutive u d, ← h]

lemma move_preserves (u : Bool) : ∀ l p,
    onLine bigProjection (moveLine u l) (movePoint u p) ↔ onLine bigProjection l p
  | none, .inl _ => Iff.rfl
  | none, .inr _ => Iff.rfl
  | some (d, c), .inl x => transportFiber u d c x
  | some (_, _), .inr _ => (directionAction_involutive u).injective.eq_iff

lemma movePoint_fixed (u : Bool) (p : Sum Vector (Fin 10)) :
    movePoint u p = p ↔ p ∈ Set.range liftPoint := by
  constructor
  · intro h
    cases p with
    | inl v =>
      have hv := (pointAction_fixed u v).mp (Sum.inl.inj h)
      exact ⟨.inl v.1, congrArg Sum.inl (Prod.ext rfl hv.symm)⟩
    | inr d =>
      obtain ⟨e, he⟩ := (directionAction_fixed u d).mp (Sum.inr.inj h)
      exact ⟨.inr e, congrArg Sum.inr he⟩
  · rintro ⟨p, rfl⟩
    cases p with
    | inl x => exact congrArg Sum.inl ((pointAction_fixed u (x, 0)).mpr rfl)
    | inr d => exact congrArg Sum.inr ((directionAction_fixed u (liftDirection d)).mpr ⟨d, rfl⟩)

noncomputable def bigPointIndex : Sum Vector (Fin 10) ≃ Fin (size (3^2)) :=
  Fintype.equivFinOfCardEq (by norm_num [Fintype.card_sum, Fintype.card_prod, ZMod.card, size])

noncomputable def bigLineIndex : Option (Fin 10 × Pair) ≃ Fin (size (3^2)) :=
  Fintype.equivFinOfCardEq (by norm_num [Fintype.card_option, Fintype.card_prod, ZMod.card, size])

noncomputable def smallPointIndex : Sum Pair (Fin 4) ≃ Fin (size 3) :=
  Fintype.equivFinOfCardEq (by norm_num [Fintype.card_sum, Fintype.card_prod, ZMod.card, size])

noncomputable def smallLineIndex : Option (Fin 4 × K) ≃ Fin (size 3) :=
  Fintype.equivFinOfCardEq (by norm_num [Fintype.card_option, Fintype.card_prod, ZMod.card, size])

noncomputable def bigInc : Inc (size (3^2)) :=
  labeledInc bigProjection bigPointIndex bigLineIndex

noncomputable def smallInc : Inc (size 3) :=
  labeledInc smallProjection smallPointIndex smallLineIndex

noncomputable def embedPoints : Fin (size 3) → Fin (size (3^2)) :=
  bigPointIndex ∘ liftPoint ∘ smallPointIndex.symm

noncomputable def embedLines : Fin (size 3) → Fin (size (3^2)) :=
  bigLineIndex ∘ liftLine ∘ smallLineIndex.symm

lemma embed_preserves (l p : Fin (size 3)) : smallInc l p = bigInc (embedLines l) (embedPoints p) := by
  apply Bool.eq_iff_iff.mpr
  change (labeledInc smallProjection smallPointIndex smallLineIndex l p = true) ↔
    (labeledInc bigProjection bigPointIndex bigLineIndex (embedLines l) (embedPoints p) = true)
  rw [labeledInc_true, labeledInc_true]
  simpa [embedPoints, embedLines] using
    (lift_preserves (smallLineIndex.symm l) (smallPointIndex.symm p)).symm

noncomputable def permutePoints (u : Bool) : Equiv.Perm (Fin (size (3^2))) :=
  bigPointIndex.symm.trans (((movePoint_involutive u).toPerm (movePoint u)).trans bigPointIndex)

noncomputable def permuteLines (u : Bool) : Equiv.Perm (Fin (size (3^2))) :=
  bigLineIndex.symm.trans (((moveLine_involutive u).toPerm (moveLine u)).trans bigLineIndex)

lemma same_fixed_plane (u : Bool) : fixes bigInc embedPoints (permutePoints u) := by
  refine ⟨?_, ⟨permuteLines u, ?_⟩, ?_⟩
  · intro p
    change bigPointIndex (movePoint u (bigPointIndex.symm
      (bigPointIndex (movePoint u (bigPointIndex.symm p))))) = p
    rw [Equiv.symm_apply_apply, movePoint_involutive, Equiv.apply_symm_apply]
  · intro l p
    apply Bool.eq_iff_iff.mpr
    change (labeledInc bigProjection bigPointIndex bigLineIndex
      (permuteLines u l) (permutePoints u p) = true) ↔
        (labeledInc bigProjection bigPointIndex bigLineIndex l p = true)
    rw [labeledInc_true, labeledInc_true]
    change onLine bigProjection
      (bigLineIndex.symm (bigLineIndex (moveLine u (bigLineIndex.symm l))))
      (bigPointIndex.symm (bigPointIndex (movePoint u (bigPointIndex.symm p)))) ↔ _
    simpa only [Equiv.symm_apply_apply] using
      move_preserves u (bigLineIndex.symm l) (bigPointIndex.symm p)
  · intro p
    obtain ⟨x, rfl⟩ := bigPointIndex.surjective p
    change bigPointIndex (movePoint u (bigPointIndex.symm (bigPointIndex x))) = bigPointIndex x ↔ _
    rw [Equiv.symm_apply_apply, bigPointIndex.injective.eq_iff, movePoint_fixed]
    change (∃ y, liftPoint y = x) ↔ (∃ i, bigPointIndex (liftPoint (smallPointIndex.symm i)) =
      bigPointIndex x)
    simp only [bigPointIndex.injective.eq_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨smallPointIndex y, by simpa using hy⟩
    · rintro ⟨i, hi⟩
      exact ⟨smallPointIndex.symm i, hi⟩

lemma permutePoints_distinct : permutePoints false ≠ permutePoints true := by
  intro h
  have he := congrArg (fun f : Equiv.Perm (Fin (size (3^2))) => f (bigPointIndex (.inr 0))) h
  change bigPointIndex (movePoint false (bigPointIndex.symm (bigPointIndex (.inr 0)))) =
    bigPointIndex (movePoint true (bigPointIndex.symm (bigPointIndex (.inr 0)))) at he
  rw [Equiv.symm_apply_apply, bigPointIndex.injective.eq_iff] at he
  have hd : directionAction false 0 ≠ directionAction true 0 := by decide +kernel
  exact hd (Sum.inr.inj he)

end OMA.Mo433260

open OMA.Mo433260

theorem OMA.solution : type_of% @OMA.S_mo_433260.main := by
  refine ⟨3, by decide, bigInc, smallInc, embedPoints, embedLines, permutePoints false,
    permutePoints true, ?_, ?_, ?_, ?_, embed_preserves, permutePoints_distinct,
    same_fixed_plane false, same_fixed_plane true⟩
  · exact labeledPlane bigProjection bigPointIndex bigLineIndex bigSpread 0 1 2
      (by decide) (by decide) (by decide) (1, 0) (by decide)
  · exact labeledPlane smallProjection smallPointIndex smallLineIndex smallSpread 0 1 2
      (by decide) (by decide) (by decide) 1 (by decide)
  · exact bigPointIndex.injective.comp (liftPoint_injective.comp smallPointIndex.symm.injective)
  · exact bigLineIndex.injective.comp (liftLine_injective.comp smallLineIndex.symm.injective)
