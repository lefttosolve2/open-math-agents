import OMAReductions.R_opg_decomposing_an_even_tournament_in_directed_paths_R3
import Mathlib

/-!
Delete the source. A residual vertex with outdegree `d⁺` and indegree `d⁻` has
one path available for the source arc, together with `d⁺ - (d⁻ + 1)` other
paths. The first path may start as a singleton. All other paths must already
have an arc. Prepending the source then gives exactly the total excess.
-/

namespace OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R3_H2_R1

open OMA.S_opg_decomposing_an_even_tournament_in_directed_paths Finset

private def outDegree {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (univ.filter (D.Adj v)).card

private def inDegree {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (univ.filter (fun w => D.Adj w v)).card

private def regular {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Prop :=
  ∀ v, outDegree D v = inDegree D v

private abbrev Extra {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :=
  Σ v : V, Fin (outDegree D v - (inDegree D v + 1))

private abbrev Slots {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] := V ⊕ Extra D

/-- The left slot at each vertex is used to extend a path by a source arc. -/
private def ResidualPaths {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Prop :=
  ∃ (len : Slots D → ℕ) (p : ∀ j, Fin (len j + 1) → V),
    (∀ j, Function.Injective (p j) ∧ ∀ i : Fin (len j), D.Adj (p j i.castSucc) (p j i.succ)) ∧
    (∀ v, p (.inl v) 0 = v) ∧
    (∀ j : Extra D, 1 ≤ len (.inr j) ∧ p (.inr j) 0 = j.1) ∧
    ∀ u v, D.Adj u v → ∃! j, OnPath (p j) u v

private def addSource {V : Type} (D : Digraph V) : Digraph (Option V) where
  Adj
    | none, some _ => True
    | some u, some v => D.Adj u v
    | _, none => False

private instance addSourceDecidable {V : Type} (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel (addSource D).Adj := by
  rintro (_ | u) (_ | v)
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable True)
  · exact inferInstanceAs (Decidable False)
  · exact ‹DecidableRel D.Adj› u v

private lemma countOption {V : Type} [Fintype V] (p : Option V → Prop) [DecidablePred p] :
    (univ.filter p).card = (if p none then 1 else 0) + (univ.filter (p ∘ some)).card := by
  let t := (univ : Finset V).filter (p ∘ some)
  by_cases h : p none
  · have ht : univ.filter p = t.insertNone := by
      ext x
      cases x <;> simp [t, h]
    rw [ht, card_insertNone, if_pos h, Nat.add_comm]
  · have ht : univ.filter p = t.map Function.Embedding.some := by
      ext x
      cases x <;> simp [t, h]
    rw [ht, card_map, if_neg h, Nat.zero_add]

private lemma cardSlots {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype.card (Slots D) = ∑ v : Option V, (outDegree (addSource D) v - inDegree (addSource D) v) := by
  have hout (v : V) : outDegree (addSource D) (some v) = outDegree D v := by
    unfold outDegree
    rw [countOption]
    simp [Function.comp_def, addSource]
  have hin (v : V) : inDegree (addSource D) (some v) = inDegree D v + 1 := by
    unfold inDegree
    rw [countOption]
    simp [Function.comp_def, addSource, Nat.add_comm]
  have hs : outDegree (addSource D) none = Fintype.card V := by
    unfold outDegree
    rw [countOption]
    rw [if_neg (show ¬ (addSource D).Adj none none from id), Nat.zero_add, ← card_univ]
    congr 1
    ext v
    simp [Function.comp_def, addSource]
    exact mem_filter.mpr ⟨mem_univ _, trivial⟩
  have ht : inDegree (addSource D) none = 0 := by
    unfold inDegree
    rw [countOption]
    simp [addSource]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_option,
    hs, ht, Nat.sub_zero, hout, hin]

private def sourcePath {V : Type} {l : ℕ} (p : Fin (l + 1) → V) : Fin (l + 1 + 1) → Option V :=
  Fin.cases none (some ∘ p)

private lemma onPrefix {V : Type} {l : ℕ} (p : Fin (l + 1) → V) (a b : Option V) :
    OnPath (sourcePath p) a b ↔ (a = none ∧ b = some (p 0)) ∨
      ∃ u v, a = some u ∧ b = some v ∧ OnPath p u v := by
  constructor
  · rintro ⟨i,hi,hj⟩
    refine Fin.cases ?_ (fun k => ?_) i hi hj
    · intro hi hj
      exact Or.inl ⟨hi.symm, hj.symm⟩
    · intro hi hj
      exact Or.inr ⟨p k.castSucc,p k.succ,hi.symm,hj.symm,k,rfl,rfl⟩
  · rintro (⟨rfl,rfl⟩ | ⟨u,v,rfl,rfl,i,hi,hj⟩)
    · exact ⟨0,rfl,rfl⟩
    · exact ⟨i.succ,congrArg some hi,congrArg some hj⟩

private lemma prefixValid {V : Type} (D : Digraph V) {l : ℕ} {p : Fin (l + 1) → V}
    (hp : Function.Injective p) (ha : ∀ i : Fin l, D.Adj (p i.castSucc) (p i.succ)) :
    IsDirectedPath (addSource D) (sourcePath p) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro x y h
    revert h
    refine Fin.cases ?_ (fun a => ?_) x
    · refine Fin.cases (fun _ => rfl) (fun b h => ?_) y
      simp [sourcePath] at h
    · refine Fin.cases (fun h => ?_) (fun b h => ?_) y
      · simp [sourcePath] at h
      · exact congrArg Fin.succ (hp (Option.some.inj h))
  · intro i
    refine Fin.cases trivial (fun k => ha k) i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b899472800c23227f368776b79b52f542f11efea/reductions/opg-decomposing-an-even-tournament-in-directed-paths.R3.lean#L213-L255 (via LTS Wiki)
private lemma residualLift {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (h : ResidualPaths D)
    {W : Type} [Fintype W] (G : Digraph W) [DecidableRel G.Adj]
    (e : Option V ≃ W) (he : ∀ u v, (addSource D).Adj u v ↔ G.Adj (e u) (e v)) :
    ∃ (len : Fin (∑ v, (outDegree G v - inDegree G v)) → ℕ)
      (p : ∀ j, Fin (len j + 1) → W),
      (∀ j, IsDirectedPath G (p j)) ∧ ∀ u v, G.Adj u v → ∃! j, OnPath (p j) u v := by
  obtain ⟨l,p,hp,hstart,hextra,hcover⟩ := h
  let len : Slots D → ℕ := fun j => match j with
    | .inl v => l (.inl v) + 1
    | .inr w => l (.inr w)
  let q : ∀ j : Slots D, Fin (len j + 1) → Option V
    | .inl v => sourcePath (p (.inl v))
    | .inr w => some ∘ p (.inr w)
  have hq : ∀ j, IsDirectedPath (addSource D) (q j) := by
    rintro (v | j)
    · exact prefixValid D (hp (.inl v)).1 (hp (.inl v)).2
    · exact ⟨(hextra j).1, Option.some_injective _ |>.comp (hp (.inr j)).1, (hp (.inr j)).2⟩
  have hold (j : Slots D) (u v : V) : OnPath (q j) (some u) (some v) ↔ OnPath (p j) u v := by
    cases j with
    | inl w => simp [q, onPrefix]
    | inr w => simp [q, len, OnPath]
  have hnew (j : Slots D) (v : V) : OnPath (q j) none (some v) ↔ j = .inl v := by
    cases j with
    | inl w => simp [q, onPrefix, hstart, eq_comm]
    | inr w => simp [q, OnPath]
  have hcov : ∀ u v, (addSource D).Adj u v → ∃! j, OnPath (q j) u v := by
    rintro (_ | u) (_ | v) huv
    · exact False.elim huv
    · exact ⟨.inl v, (hnew _ v).mpr rfl, fun j hj => (hnew j v).mp hj⟩
    · exact False.elim huv
    · obtain ⟨j,hj,hu⟩ := hcover u v huv
      exact ⟨j,(hold j u v).mpr hj,fun k hk => hu k ((hold k u v).mp hk)⟩
  have hc : Fintype.card (Slots D) = ∑ v, (outDegree G v - inDegree G v) := by
    rw [cardSlots]
    refine Fintype.sum_equiv e _ _ (fun v => ?_)
    congr 1
    · unfold outDegree
      exact card_bij' (fun w _ => e w) (fun w _ => e.symm w)
        (fun w hw => mem_filter.mpr ⟨mem_univ _, (he _ _).mp (mem_filter.mp hw).2⟩)
        (fun w hw => mem_filter.mpr ⟨mem_univ _, (he _ _).mpr (by simpa using (mem_filter.mp hw).2)⟩)
        (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.apply_symm_apply _)
    · unfold inDegree
      exact card_bij' (fun w _ => e w) (fun w _ => e.symm w)
        (fun w hw => mem_filter.mpr ⟨mem_univ _, (he _ _).mp (mem_filter.mp hw).2⟩)
        (fun w hw => mem_filter.mpr ⟨mem_univ _, (he _ _).mpr (by simpa using (mem_filter.mp hw).2)⟩)
        (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.apply_symm_apply _)
  let f := Fintype.equivFinOfCardEq hc
  refine ⟨len ∘ f.symm, fun j => e ∘ q (f.symm j), ?_, ?_⟩
  · intro j
    exact ⟨(hq _).1, e.injective.comp (hq _).2.1, fun i => (he _ _).mp ((hq _).2.2 i)⟩
  · intro u v huv
    have hmem (j : Slots D) : OnPath (e ∘ q j) u v ↔ OnPath (q j) (e.symm u) (e.symm v) := by
      simp only [OnPath, Function.comp_apply, Equiv.eq_symm_apply]
    obtain ⟨j,hj,hu⟩ := hcov (e.symm u) (e.symm v) ((he _ _).mpr (by simpa using huv))
    refine ⟨f j, ?_, ?_⟩
    · change OnPath (e ∘ q (f.symm (f j))) u v
      rw [f.symm_apply_apply]
      exact (hmem j).mpr hj
    · intro k hk
      exact f.symm.injective ((hu _ ((hmem _).mp hk)).trans (f.symm_apply_apply j).symm)

private def cutLeft {V : Type} {a b : ℕ} (c : Fin (a + b + 1) → V) (i : Fin (a + 1)) : V :=
  c ⟨i.val, by have := i.isLt; omega⟩

private def cutRight {V : Type} {a b : ℕ} (c : Fin (a + b + 1) → V) (i : Fin (b + 1)) : V :=
  c ⟨a + i.val, by have := i.isLt; omega⟩

private lemma cutCover {V : Type} {a b : ℕ} (c : Fin (a + b + 1) → V) (u v : V) :
    OnPath c u v ↔ OnPath (cutLeft (a := a) (b := b) c) u v ∨
      OnPath (cutRight (a := a) (b := b) c) u v := by
  constructor
  · rintro ⟨i,hu,hv⟩
    by_cases hi : i.val < a
    · exact Or.inl ⟨⟨i.val,hi⟩,hu,hv⟩
    · have hib := i.isLt
      let j : Fin b := ⟨i.val - a, by omega⟩
      have hj : a + j.val = i.val := by dsimp [j]; omega
      refine Or.inr ⟨j, ?_, ?_⟩
      · exact (congrArg c (Fin.ext hj)).trans hu
      · exact (congrArg c (Fin.ext (congrArg (· + 1) hj))).trans hv
  · rintro (⟨i,hu,hv⟩ | ⟨i,hu,hv⟩)
    · exact ⟨⟨i.val, by have := i.isLt; omega⟩,hu,hv⟩
    · exact ⟨⟨a + i.val, by have := i.isLt; omega⟩,hu,hv⟩

private lemma cutDisjoint {V : Type} {a b : ℕ} (hb : 0 < b) (c : Fin (a + b + 1) → V)
    (hinj : Function.Injective (fun i : Fin (a + b) => c i.castSucc)) {u v : V}
    (hl : OnPath (cutLeft (a := a) (b := b) c) u v)
    (hr : OnPath (cutRight (a := a) (b := b) c) u v) : False := by
  obtain ⟨i,hi,_⟩ := hl
  obtain ⟨j,hj,_⟩ := hr
  have hai := i.isLt
  have hbj := j.isLt
  have he := @hinj ⟨i.val, by omega⟩ ⟨a + j.val, by omega⟩ (hi.trans hj.symm)
  have he' := congrArg Fin.val he
  change i.val = a + j.val at he'
  omega

private lemma cutLeftInjective {V : Type} {a b : ℕ} (hb : 0 < b)
    (c : Fin (a + b + 1) → V) (hinj : Function.Injective (fun i : Fin (a + b) => c i.castSucc)) :
    Function.Injective (cutLeft (a := a) (b := b) c) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  exact Fin.ext (congrArg (fun t : Fin (a + b) => t.val) (@hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ h))

private lemma cutRightInjective {V : Type} {a b : ℕ} (ha : 0 < a)
    (c : Fin (a + b + 1) → V) (hinj : Function.Injective (fun i : Fin (a + b) => c i.castSucc))
    (hclose : c (Fin.last (a + b)) = c 0) :
    Function.Injective (cutRight (a := a) (b := b) c) := by
  let wrap (i : Fin (b + 1)) : Fin (a + b) :=
    if h : i.val < b then ⟨a + i.val, by omega⟩ else ⟨0, by omega⟩
  have hw (i : Fin (b + 1)) : cutRight (a := a) (b := b) c i = c (wrap i).castSucc := by
    by_cases hi : i.val < b
    · simp only [wrap, dif_pos hi, cutRight]; rfl
    · have hib := i.isLt
      have he : (⟨a + i.val, by omega⟩ : Fin (a + b + 1)) = Fin.last (a + b) :=
        Fin.ext (by change a + i.val = a + b; omega)
      simp only [cutRight, he, wrap, dif_neg hi, hclose]
      exact congrArg c (Fin.ext rfl)
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have he := congrArg Fin.val (hinj ((hw i).symm.trans (hij.trans (hw j))))
  by_cases hi' : i.val < b <;> by_cases hj' : j.val < b
  · simp only [wrap, dif_pos hi', dif_pos hj'] at he
    exact Fin.ext (by omega)
  · simp only [wrap, dif_pos hi', dif_neg hj'] at he
    omega
  · simp only [wrap, dif_neg hi', dif_pos hj'] at he
    omega
  · exact Fin.ext (by omega)

/-- Choose two different cut vertices on each directed cycle, without reusing a vertex. -/
private def MarkedCycleCover {V : Type} (D : Digraph V) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → ℕ) (c : ∀ j, Fin (a j + b j + 1) → V),
    (∀ j, 0 < a j ∧ 0 < b j ∧ Function.Injective (fun i : Fin (a j + b j) => c j i.castSucc) ∧
      c j (Fin.last (a j + b j)) = c j 0 ∧
      ∀ i : Fin (a j + b j), D.Adj (c j i.castSucc) (c j i.succ)) ∧
    Function.Injective (Sum.elim (fun j => c j 0) (fun j => cutRight (a := a j) (b := b j) (c j) 0)) ∧
    ∀ u v, D.Adj u v → ∃! j, OnPath (c j) u v

private lemma regularFromCycles {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (hr : regular D) (hc : MarkedCycleCover D) : ResidualPaths D := by
  classical
  obtain ⟨k,a,b,c,hc,hs,hcov⟩ := hc
  let L : Fin k ⊕ Fin k → ℕ := Sum.elim a b
  let path : ∀ j : Fin k ⊕ Fin k, Fin (L j + 1) → V
    | .inl j => cutLeft (a := a j) (b := b j) (c j)
    | .inr j => cutRight (a := a j) (b := b j) (c j)
  have hv (j : Fin k ⊕ Fin k) : Function.Injective (path j) ∧
      ∀ i : Fin (L j), D.Adj (path j i.castSucc) (path j i.succ) := by
    rcases j with j | j
    · refine ⟨cutLeftInjective (hc j).2.1 _ (hc j).2.2.1, fun i => ?_⟩
      exact (hc j).2.2.2.2 ⟨i.val, by have := i.isLt; change i.val < a j at this; omega⟩
    · refine ⟨cutRightInjective (hc j).1 _ (hc j).2.2.1 (hc j).2.2.2.1, fun i => ?_⟩
      exact (hc j).2.2.2.2 ⟨a j + i.val, by have := i.isLt; change i.val < b j at this; omega⟩
  have hstart : Function.Injective (fun j => path j 0) := by
    have hfun : (fun j => path j 0) =
        Sum.elim (fun j => c j 0) (fun j => cutRight (a := a j) (b := b j) (c j) 0) := by
      funext j
      rcases j with j | j
      · exact congrArg (c j) (Fin.ext rfl)
      · rfl
    rw [hfun]
    exact hs
  have hpart (u v : V) (huv : D.Adj u v) : ∃! j, OnPath (path j) u v := by
    obtain ⟨j,hj,hu⟩ := hcov u v huv
    rcases (cutCover (a := a j) (b := b j) (c j) u v).mp hj with hl | hright
    · refine ⟨.inl j, hl, ?_⟩
      rintro (i | i) hi
      · exact congrArg Sum.inl (hu i ((cutCover (a := a i) (b := b i) (c i) u v).mpr (Or.inl hi)))
      · have hij := hu i ((cutCover (a := a i) (b := b i) (c i) u v).mpr (Or.inr hi))
        subst i
        exact (cutDisjoint (hc j).2.1 _ (hc j).2.2.1 hl hi).elim
    · refine ⟨.inr j, hright, ?_⟩
      rintro (i | i) hi
      · have hij := hu i ((cutCover (a := a i) (b := b i) (c i) u v).mpr (Or.inl hi))
        subst i
        exact (cutDisjoint (hc j).2.1 _ (hc j).2.2.1 hi hright).elim
      · exact congrArg Sum.inr (hu i ((cutCover (a := a i) (b := b i) (c i) u v).mpr (Or.inr hi)))
  have hE (j : Extra D) : False := by
    have h := j.2.isLt
    have he := hr j.1
    omega
  let f := Equiv.ofInjective (fun j => path j 0) hstart
  let len : Slots D → ℕ
    | .inl v => if h : v ∈ Set.range (fun j => path j 0) then L (f.symm ⟨v,h⟩) else 0
    | .inr j => (hE j).elim
  let p : ∀ j : Slots D, Fin (len j + 1) → V
    | .inl v => fun i => if h : v ∈ Set.range (fun j => path j 0) then
        path (f.symm ⟨v,h⟩) (Fin.cast (by simp only [len, dif_pos h]) i) else v
    | .inr j => (hE j).elim
  have hmatch {v : V} (h : v ∈ Set.range (fun j => path j 0)) :
      ∀ i, p (.inl v) i = path (f.symm ⟨v,h⟩) (Fin.cast (by simp only [len, dif_pos h]) i) := by
    intro i
    simp only [p, dif_pos h]
  have hlen {v : V} (h : v ∉ Set.range (fun j => path j 0)) : len (.inl v) = 0 := by
    simp only [len, dif_neg h]
  have hpath (v : V) (h : v ∈ Set.range (fun j => path j 0)) (u w : V) :
      OnPath (p (.inl v)) u w ↔ OnPath (path (f.symm ⟨v,h⟩)) u w := by
    have hl : len (.inl v) = L (f.symm ⟨v,h⟩) := by simp only [len, dif_pos h]
    constructor
    · rintro ⟨i,hi,hj⟩
      rw [hmatch h] at hi hj
      exact ⟨Fin.cast hl i,
        (congrArg (path (f.symm ⟨v,h⟩)) (Fin.ext rfl)).trans hi,
        (congrArg (path (f.symm ⟨v,h⟩)) (Fin.ext rfl)).trans hj⟩
    · rintro ⟨i,hi,hj⟩
      refine ⟨Fin.cast hl.symm i, ?_, ?_⟩ <;> rw [hmatch h]
      · exact hi
      · exact hj
  refine ⟨len,p,?_,?_,fun j => (hE j).elim,?_⟩
  · rintro (v | j)
    · by_cases h : v ∈ Set.range (fun j => path j 0)
      · refine ⟨fun i j hij => Fin.cast_injective _ ((hv _).1 (by simpa only [hmatch h] using hij)), ?_⟩
        intro i
        rw [hmatch h, hmatch h]
        exact (hv _).2 (Fin.cast (by simp only [len, dif_pos h]) i)
      · refine ⟨fun i j _ => Fin.ext (by have hi := i.isLt; have hj := j.isLt; have := hlen h; omega), ?_⟩
        intro i
        have hi := i.isLt
        have := hlen h
        omega
    · exact (hE j).elim
  · intro v
    by_cases h : v ∈ Set.range (fun j => path j 0)
    · rw [hmatch h]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨v,h⟩)
    · simp only [p, dif_neg h]
  · intro u v huv
    obtain ⟨j,hj,hu⟩ := hpart u v huv
    have hjr : path j 0 ∈ Set.range (fun j => path j 0) := ⟨j,rfl⟩
    refine ⟨.inl (path j 0), (hpath _ hjr u v).mpr ?_, ?_⟩
    · exact (f.symm_apply_apply j).symm ▸ hj
    · rintro (w | k) hw
      · by_cases h : w ∈ Set.range (fun j => path j 0)
        · have hij := hu _ ((hpath w h u v).mp hw)
          have hw' := congrArg Subtype.val (f.apply_symm_apply ⟨w,h⟩)
          exact congrArg Sum.inl (hw'.symm.trans (congrArg (fun i => path i 0) hij))
        · obtain ⟨i,_,_⟩ := hw
          have hi := i.isLt
          have := hlen h
          omega
      · exact (hE k).elim

/-- An odd regular tournament with no sink admits a cycle partition with distinct cut vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    IsTournament D → Odd (Fintype.card V) → (¬ ∃ v, ∀ w, w ≠ v → D.Adj w v) →
    regular D → MarkedCycleCover D

/-- An odd nonregular tournament with no sink admits paths under the shifted vertex capacities. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    IsTournament D → Odd (Fintype.card V) → (¬ ∃ v, ∀ w, w ≠ v → D.Adj w v) →
    ¬ regular D → ResidualPaths D

theorem main : H1 → H2 → OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R3.H2 := by
  intro h1 h2 V _ _ D _ ht he ⟨a,ha⟩ hnosink
  classical
  let U := {v : V // v ≠ a}
  let G : Digraph U := ⟨fun u v => D.Adj u.val v.val⟩
  letI : DecidableRel G.Adj := fun u v => ‹DecidableRel D.Adj› u.val v.val
  let e := Equiv.optionSubtypeNe a
  have hcard := Fintype.card_congr e
  have hodd : Odd (Fintype.card U) := by
    rw [Fintype.card_option] at hcard
    change Fintype.card U + 1 = Fintype.card V at hcard
    obtain ⟨t,ht⟩ := he
    change Fintype.card V = t + t at ht
    refine ⟨t - 1, ?_⟩
    omega
  have htG : IsTournament G :=
    ⟨fun v => ht.1 v.val, fun u v huv => ht.2 u.val v.val (fun h => huv (Subtype.ext h))⟩
  have hnG : ¬ ∃ v : U, ∀ w, w ≠ v → G.Adj w v := by
    rintro ⟨v,hv⟩
    apply hnosink
    refine ⟨v.val, fun w hw => ?_⟩
    by_cases h : w = a
    · exact h.symm ▸ ha v.val v.property.symm
    · exact hv ⟨w,h⟩ (fun eq => hw (congrArg (fun z : U => z.val) eq).symm)
  have hG : ResidualPaths G := by
    by_cases hr : regular G
    · exact regularFromCycles G hr (h1 U G htG hodd hnG hr)
    · exact h2 U G htG hodd hnG hr
  refine residualLift G hG D e ?_
  rintro (_ | u) (_ | v)
  · exact iff_false_intro (ht.1 a) |>.symm
  · exact iff_true_intro (ha v.val v.property.symm) |>.symm
  · exact iff_false_intro ((ht.2 a u.val u.property.symm).mp (ha u.val u.property.symm)) |>.symm
  · rfl

end OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R3_H2_R1
