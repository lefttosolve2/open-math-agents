import OMAStatements.S_mo_314767

namespace OMA.S_mo_314767

/-- A partial machine has only finitely many outputs attainable by programs
of bounded length. For a machine with a chosen code for every natural output,
the lengths of the chosen codes are therefore unbounded. -/
theorem unbounded_lengths (U : List Bool → Part ℕ) (lengthFn : ℕ → ℕ)
    (hBest : ∀ n, ∃ p : List Bool, n ∈ U p ∧ p.length = lengthFn n) :
    ∀ k, ∃ n, k < lengthFn n := by
  classical
  intro k
  by_contra h
  let p (n : ℕ) : List Bool := Classical.choose (hBest n)
  have hp (n : ℕ) : n ∈ U (p n) ∧ (p n).length = lengthFn n :=
    Classical.choose_spec (hBest n)
  letI : Finite {l : List Bool // l.length ≤ k} :=
    (List.finite_length_le Bool k).to_subtype
  let boundedCode (n : ℕ) : {l : List Bool // l.length ≤ k} :=
    ⟨p n, (hp n).2.le.trans (Nat.le_of_not_gt fun hn => h ⟨n, hn⟩)⟩
  apply not_injective_infinite_finite boundedCode
  intro n m heq
  have hcode : p n = p m := congrArg Subtype.val heq
  have hm : m ∈ U (p n) := hcode.symm ▸ (hp m).1
  exact Part.mem_unique (hp n).1 hm
private def diagonalUnary (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

private theorem diagonalUnary_primrec : Primrec diagonalUnary := by
  have hp : Primrec (fun n => List.replicate n true) := by
    have h := Primrec.nat_rec₁ ([] : List Bool)
      ((Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂)
    exact h.of_eq fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ]
        exact congrArg (List.cons true) ih
  exact Primrec.list_append.comp hp (Primrec.const [false])

private theorem diagonalUnary_injective : Function.Injective diagonalUnary := by
  intro a b h
  have hl := congrArg List.length h
  simpa [diagonalUnary] using hl

private def diagonalDecode (p : List Bool) : Part ℕ :=
  Nat.rfind fun n => Part.some (decide (p = diagonalUnary n))

private theorem diagonalDecode_partrec : Partrec diagonalDecode := by
  have h : Computable₂ (fun (p : List Bool) n => decide (p = diagonalUnary n)) :=
    (Primrec.eq.decide.comp Primrec.fst (diagonalUnary_primrec.comp Primrec.snd)).to₂.to_comp
  exact Partrec.rfind h.partrec₂

private theorem diagonalDecode_on_code (n : ℕ) : n ∈ diagonalDecode (diagonalUnary n) := by
  apply Nat.mem_rfind.mpr
  refine ⟨by simp, ?_⟩
  intro m hm
  have he : diagonalUnary n ≠ diagonalUnary m := fun he =>
    (Nat.ne_of_lt hm) (diagonalUnary_injective he).symm
  simp [he]

private theorem diagonalDecode_sound {p : List Bool} {n : ℕ}
    (h : n ∈ diagonalDecode p) : p = diagonalUnary n := by
  have h' := Nat.rfind_spec h
  simpa using h'

private def diagonalSearch (K : ℕ → ℕ) (n : ℕ) : Part ℕ :=
  Nat.rfind fun x => Part.some (decide (2*n < K x))

private theorem diagonalSearch_partrec {K : ℕ → ℕ} (hK : Computable K) :
    Partrec (diagonalSearch K) := by
  have hn : Computable (fun n : ℕ => 2*n) :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
  have h : Computable₂ (fun (n x : ℕ) => decide (2*n < K x)) :=
    (Primrec.nat_lt.decide.to_comp.comp (hn.comp Computable.fst) (hK.comp Computable.snd)).to₂
  exact Partrec.rfind h.partrec₂

private theorem diagonalSearch_sound {K : ℕ → ℕ} {n x : ℕ}
    (h : x ∈ diagonalSearch K n) : 2*n < K x := by
  have h' := Nat.rfind_spec h
  simpa using h'

private theorem diagonalSearch_exists {K : ℕ → ℕ} (hu : ∀ L, ∃ x, L < K x) (n : ℕ) :
    ∃ x, x ∈ diagonalSearch K n := by
  apply Part.dom_iff_mem.mp
  apply Nat.rfind_dom.mpr
  obtain ⟨x, hx⟩ := hu (2*n)
  exact ⟨x, by simp [hx], fun _ => trivial⟩

private def diagonalMachine (K : ℕ → ℕ) (p : List Bool) : Part ℕ :=
  (diagonalDecode p).bind (diagonalSearch K)

private theorem diagonalMachine_partrec {K : ℕ → ℕ} (hK : Computable K) :
    Partrec (diagonalMachine K) :=
  diagonalDecode_partrec.bind ((diagonalSearch_partrec hK).comp Computable.snd).to₂

private theorem diagonalMachine_on_code {K : ℕ → ℕ} {n x : ℕ}
    (h : x ∈ diagonalSearch K n) : x ∈ diagonalMachine K (diagonalUnary n) :=
  Part.mem_bind_iff.mpr ⟨n, diagonalDecode_on_code n, h⟩

private theorem diagonalMachine_input_sound {K : ℕ → ℕ} {p : List Bool} {x : ℕ}
    (h : x ∈ diagonalMachine K p) : ∃ n, p = diagonalUnary n := by
  obtain ⟨n, hn, _⟩ := Part.mem_bind_iff.mp h
  exact ⟨n, diagonalDecode_sound hn⟩

private theorem diagonalUnary_prefix (a b : ℕ) (tail : List Bool)
    (h : diagonalUnary a ++ tail = diagonalUnary b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => simp [diagonalUnary, List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [diagonalUnary, List.replicate_succ] at h
    | succ b =>
      apply congrArg Nat.succ (ih b ?_)
      simpa [diagonalUnary, List.replicate_succ] using h

private theorem diagonalMachine_prefix_free {K : ℕ → ℕ} {p q tail : List Bool}
    (hp : (diagonalMachine K p).Dom) (hq : (diagonalMachine K q).Dom)
    (ht : p ++ tail = q) : p = q := by
  obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp hp
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hq
  obtain ⟨m, rfl⟩ := diagonalMachine_input_sound ha
  obtain ⟨n, rfl⟩ := diagonalMachine_input_sound hb
  rw [diagonalUnary_prefix m n tail ht]
private theorem word_primrec : Primrec word := by
  have h := Primrec.nat_rec₁ ([] : List Bool)
    ((Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂)
  exact h.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons true) ih

private def literal (x p : List Bool) : Part (List Bool) :=
  Part.ofOption (if p = [] then some x else none)

private theorem literal_prefix (x : List Bool) : PrefixMachine (literal x) := by
  have h : Computable (fun p : List Bool => if p = [] then some x else none) :=
    (Primrec.ite
      (Primrec.eq.comp Primrec.id (Primrec.const ([] : List Bool)))
      (Primrec.const (some x)) (Primrec.const none)).to_comp
  refine ⟨h.ofOption, ?_⟩
  intro p q hp hq _
  have hp' : p = [] := by
    by_contra hne
    simp [literal, hne] at hp
  have hq' : q = [] := by
    by_contra hne
    simp [literal, hne] at hq
  exact hp'.trans hq'.symm

private theorem shortest {U : List Bool →. List Bool} (hU : Optimal U) (x : List Bool) :
    ∃ p : List Bool, x ∈ U p ∧ p.length = complexity U x := by
  obtain ⟨c, hc⟩ := hU.2 (literal x) (literal_prefix x)
  obtain ⟨p, hx, _⟩ := hc [] x (by simp [literal])
  exact Nat.sInf_mem (s := {n : ℕ | ∃ p : List Bool, x ∈ U p ∧ p.length = n})
    ⟨p.length, p, hx, rfl⟩

private theorem complexity_le {U : List Bool →. List Bool} {x p : List Bool}
    (h : x ∈ U p) : complexity U x ≤ p.length :=
  Nat.sInf_le ⟨p, h, rfl⟩

private noncomputable def unaryComplexity (U : List Bool →. List Bool) (n : ℕ) : ℕ :=
  complexity U (word (n + 2))

private theorem unaryComplexity_unbounded {U : List Bool →. List Bool} (hU : Optimal U) :
    ∀ k, ∃ n, k < unaryComplexity U n := by
  apply unbounded_lengths (fun p => (U p).map fun w => w.length - 2)
  intro n
  obtain ⟨p, hp, hl⟩ := shortest hU (word (n + 2))
  refine ⟨p, (Part.mem_map_iff _).mpr ⟨word (n + 2), hp, ?_⟩, hl⟩
  simp [word]

private theorem count_step (U : List Bool →. List Bool) (n k : ℕ) :
    cdfCount U (n + 1) k - cdfCount U n k =
      if unaryComplexity U n ≤ k then 1 else 0 := by
  unfold cdfCount unaryComplexity
  rw [show n + 1 + 2 = n + 2 + 1 by omega]
  rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]

private def incrementFirst (a : ℕ × ℕ) : ℕ × ℕ :=
  (a.1.succ, a.2)

private theorem incrementFirst_comp : Computable incrementFirst := by
  have hf : Primrec (fun a : ℕ × ℕ => a.1.succ) := Primrec.succ.comp Primrec.fst
  have hg : Primrec (fun a : ℕ × ℕ => a.2) := Primrec.snd
  exact (Primrec.pair hf hg).to_comp

private theorem shiftedCount_comp {U : List Bool →. List Bool}
    (h : Computable (fun a : ℕ × ℕ => cdfCount U a.1 a.2)) :
    Computable (fun a : ℕ × ℕ => cdfCount U (a.1 + 1) a.2) := by
  exact Computable.comp (g := incrementFirst) h incrementFirst_comp

private theorem threshold_comp {U : List Bool →. List Bool}
    (h : Computable (fun a : ℕ × ℕ => cdfCount U a.1 a.2)) :
    Computable (fun a : ℕ × ℕ => decide (unaryComplexity U a.1 ≤ a.2)) := by
  have hd : Computable (fun a : ℕ × ℕ => cdfCount U (a.1 + 1) a.2 - cdfCount U a.1 a.2) :=
    Primrec.nat_sub.to_comp.comp (shiftedCount_comp h) h
  have heq : Computable (fun a : ℕ × ℕ =>
      decide (cdfCount U (a.1 + 1) a.2 - cdfCount U a.1 a.2 = 1)) :=
    Primrec.eq.decide.to_comp.comp hd (Computable.const 1)
  refine Computable.of_eq heq ?_
  rintro ⟨n, k⟩
  change decide (cdfCount U (n + 1) k - cdfCount U n k = 1) =
    decide (unaryComplexity U n ≤ k)
  rw [count_step]
  by_cases hk : unaryComplexity U n ≤ k <;> simp [hk]

private theorem threshold_rfind {U : List Bool →. List Bool} (n : ℕ) :
    unaryComplexity U n ∈ Nat.rfind (fun k => Part.some (decide (unaryComplexity U n ≤ k))) := by
  apply Nat.mem_rfind.mpr
  refine ⟨by simp, ?_⟩
  intro j hj
  simp [not_le_of_gt hj]

private theorem unaryComplexity_comp {U : List Bool →. List Bool}
    (h : Computable (fun a : ℕ × ℕ => cdfCount U a.1 a.2)) :
    Computable (unaryComplexity U) := by
  have ht : Computable₂ (fun (n k : ℕ) => decide (unaryComplexity U n ≤ k)) :=
    (threshold_comp h).to₂
  have hr : Partrec (fun n : ℕ => Nat.rfind (fun k => Part.some (decide (unaryComplexity U n ≤ k)))) :=
    Partrec.rfind ht.partrec₂
  exact Partrec.of_eq_tot hr threshold_rfind

private theorem cdf_uncomputable {U : List Bool →. List Bool} (hU : Optimal U) :
    ¬ Computable (fun a : ℕ × ℕ => cdfCount U a.1 a.2) := by
  intro h
  have hK := unaryComplexity_comp h
  let V (p : List Bool) : Part (List Bool) :=
    (diagonalMachine (unaryComplexity U) p).map (fun j => word (j + 2))
  have hw : Computable (fun j => word (j + 2)) :=
    word_primrec.to_comp.comp ((Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp)
  have hV : PrefixMachine V := by
    refine ⟨(diagonalMachine_partrec hK).map (hw.comp Computable.snd).to₂, ?_⟩
    intro p q hp hq hpre
    obtain ⟨tail, ht⟩ := hpre
    exact diagonalMachine_prefix_free hp hq ht
  obtain ⟨c, hc⟩ := hU.2 V hV
  let n := c + 1
  obtain ⟨j, hj⟩ := diagonalSearch_exists (unaryComplexity_unbounded hU) n
  have hlarge := diagonalSearch_sound hj
  have hVj : word (j+2) ∈ V (diagonalUnary n) :=
    (Part.mem_map_iff _).mpr ⟨j, diagonalMachine_on_code hj, rfl⟩
  obtain ⟨p, hp, hl⟩ := hc (diagonalUnary n) (word (j+2)) hVj
  have hsmall : unaryComplexity U j ≤ p.length := complexity_le hp
  simp [diagonalUnary, n] at hl hlarge
  omega

private theorem cdfCount_eq_prob (U : List Bool →. List Bool) (n k : ℕ) :
    (law n).toOuterMeasure {x | complexity U x ≤ k} =
      (↑(cdfCount U n k) : ENNReal) / ↑(n + 2) := by
  rw [law, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFinset_apply]
  congr 1
  · congr 1
    rw [Finset.card_filter]
    unfold cdfCount
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hj : complexity U (word j) ≤ k <;> simp [hj]
  · rw [Finset.card_range]

namespace PrefixUniverse

open Encodable
open Nat.Partrec (Code)

private abbrev Word := List Bool

/-- An event index encodes a bounded simulation time and an input word. -/
private def eventWord (e : ℕ) : Option Word :=
  decode₂ Word (Nat.unpair e).2

private def eventValue (c : Code) (e : ℕ) : Option ℕ :=
  Code.evaln (Nat.unpair e).1 c (Nat.unpair e).2

private theorem pr_eventWord : Primrec eventWord :=
  Primrec.decode₂.comp (Primrec.snd.comp Primrec.unpair)

private theorem pr_eventValue : Primrec₂ eventValue :=
  Code.primrec_evaln.comp
    ((((Primrec.fst.comp Primrec.unpair).comp Primrec.snd).pair Primrec.fst).pair
      ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd))

/-- Including every earlier event, even one itself rejected, suffices to prevent conflicts. -/
private def Conflict (j : ℕ) (cp : Code × Word) : Prop :=
  (eventWord j).isSome = true ∧ (eventValue cp.1 j).isSome = true ∧
  let q := (eventWord j).getD []
  q ≠ cp.2 ∧ (q <+: cp.2 ∨ cp.2 <+: q)

private def conflictDec (j : ℕ) (cp : Code × Word) : Decidable (Conflict j cp) := by
  unfold Conflict
  infer_instance

private theorem pr_prefix : PrimrecRel (fun (x y : Word) => x <+: y) :=
  (Primrec.eq.comp
    (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
    Primrec.fst).of_eq (by
      intro x
      change List.take x.1.length x.2 = x.1 ↔ x.1 <+: x.2
      rw [List.prefix_iff_eq_take, eq_comm])

private theorem pr_conflict : PrimrecRel Conflict := by
  let q : ℕ × (Code × Word) → Word := fun a => (eventWord a.1).getD []
  have hq : Primrec q :=
    Primrec.option_getD.comp (pr_eventWord.comp Primrec.fst) (Primrec.const [])
  have hp : Primrec fun a : ℕ × (Code × Word) => a.2.2 := Primrec.snd.comp Primrec.snd
  exact
    (Primrec.eq.comp (Primrec.option_isSome.comp (pr_eventWord.comp Primrec.fst))
      (Primrec.const true)).and
    ((Primrec.eq.comp
      (Primrec.option_isSome.comp (pr_eventValue.comp (Primrec.fst.comp Primrec.snd) Primrec.fst))
      (Primrec.const true)).and
      ((Primrec.eq.comp hq hp).not.and
        ((pr_prefix.comp hq hp).or (pr_prefix.comp hp hq))))

private def blocked (a : (Code × Word) × ℕ) : Prop :=
  ∃ j ∈ List.range a.2, Conflict j a.1

private instance (a : (Code × Word) × ℕ) : Decidable (blocked a) :=
  @List.decidableBEx ℕ (fun j => Conflict j a.1)
    (fun j => conflictDec j a.1) (List.range a.2)

private def stage (cp : Code × Word) (e : ℕ) : Option Word :=
  if eventWord e = some cp.2 then
    if blocked (cp, e) then none
    else (eventValue cp.1 e).bind decode
  else none

private theorem pr_stage : Primrec₂ stage := by
  have hp : Primrec fun a : (Code × Word) × ℕ => a.1.2 := Primrec.snd.comp Primrec.fst
  have hconf : PrimrecPred blocked :=
    pr_conflict.exists_mem_list.comp (Primrec.list_range.comp Primrec.snd) Primrec.fst
  have hdecode :
      Primrec fun a : (Code × Word) × ℕ => (eventValue a.1.1 a.2).bind (decode (α := Word)) :=
    Primrec.option_bind (pr_eventValue.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.decode.comp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp (pr_eventWord.comp Primrec.snd) (Primrec.option_some.comp hp))
    (Primrec.ite hconf (Primrec.const none) hdecode) (Primrec.const none)

private def sanitized (cp : Code × Word) : Part Word :=
  Nat.rfindOpt (stage cp)

private theorem partrec_sanitized : Partrec sanitized :=
  Partrec.rfindOpt pr_stage.to_comp

private theorem stage_iff {cp : Code × Word} {e : ℕ} {x : Word} :
    x ∈ stage cp e ↔ eventWord e = some cp.2 ∧
      (∀ j < e, ¬ Conflict j cp) ∧
      ∃ y, y ∈ eventValue cp.1 e ∧ x ∈ (decode y : Option Word) := by
  classical
  simp [stage, blocked, apply_ite (fun o : Option Word => x ∈ o), List.mem_range,
    Option.bind_eq_some_iff]

private theorem sanitized_prefix (c : Code) {p q : Word}
    (hp : (sanitized (c, p)).Dom) (hq : (sanitized (c, q)).Dom) (h : p <+: q) : p = q := by
  by_contra hne
  obtain ⟨i, x, hi⟩ := Nat.rfindOpt_dom.mp hp
  obtain ⟨j, y, hj⟩ := Nat.rfindOpt_dom.mp hq
  obtain ⟨hiw, hin, a, hia, _⟩ := stage_iff.mp hi
  obtain ⟨hjw, hjn, b, hjb, _⟩ := stage_iff.mp hj
  have hci : Conflict i (c, q) := by
    simp [Conflict, hiw, show eventValue c i = some a from hia, hne, h]
  have hcj : Conflict j (c, p) := by
    simp [Conflict, hjw, show eventValue c j = some b from hjb, Ne.symm hne, h]
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hjn i hij hci
  · exact hne (Option.some.inj (hiw.symm.trans (hij ▸ hjw)))
  · exact hin j hij hcj

/-- Soundness of the encoded simulation on a valid input. -/
private theorem simulation_mem {V : Word →. Word} {c : Code}
    (hc : Code.eval c = fun n =>
      Part.bind (decode (α := Word) n) fun a => (V a).map encode)
    {p : Word} {y : ℕ} :
    y ∈ Code.eval c (encode p) ↔ ∃ x, x ∈ V p ∧ encode x = y := by
  simp [hc, encodek, Part.mem_map_iff]

private theorem wordCode_eq {p : Word} {e : ℕ} (hw : eventWord e = some p) :
    (Nat.unpair e).2 = encode p := by
  exact (Encodable.decode₂_eq_some.mp hw).symm

private theorem event_mem {V : Word →. Word} {c : Code}
    (hc : Code.eval c = fun n =>
      Part.bind (decode (α := Word) n) fun a => (V a).map encode)
    {p : Word} {e y : ℕ} (hw : eventWord e = some p) (hy : y ∈ eventValue c e) :
    ∃ x, x ∈ V p ∧ encode x = y := by
  apply (simulation_mem hc).mp
  rw [← wordCode_eq hw]
  exact Code.evaln_sound hy

private theorem sanitized_simulates {V : Word →. Word} (hV : PrefixMachine V) :
    ∃ c : Code, ∀ p x, x ∈ V p → x ∈ sanitized (c, p) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hV.1
  refine ⟨c, ?_⟩
  intro p x hx
  obtain ⟨t, ht⟩ := Code.evaln_complete.mp ((simulation_mem hc).mpr ⟨x, hx, rfl⟩)
  let e := Nat.pair t (encode p)
  have hw : eventWord e = some p := by simp [eventWord, e]
  have hs : x ∈ stage (c, p) e := by
    apply stage_iff.mpr
    refine ⟨hw, ?_, encode x, ?_, ?_⟩
    · intro j _ hj
      rcases hq : eventWord j with _ | q
      · simp [Conflict, hq] at hj
      rcases hv : eventValue c j with _ | y
      · simp [Conflict, hq, hv] at hj
      have hqd : (V q).Dom := by
        obtain ⟨z, hz, _⟩ := event_mem hc hq (show y ∈ eventValue c j from hv)
        exact Part.dom_iff_mem.mpr ⟨z, hz⟩
      have hpd := Part.dom_iff_mem.mpr ⟨x, hx⟩
      have hconf : q ≠ p ∧ (q <+: p ∨ p <+: q) := by simpa [Conflict, hq, hv] using hj
      rcases hconf.2 with hqp | hpq
      · exact hconf.1 (hV.2 q p hqd hpd hqp)
      · exact hconf.1 (hV.2 p q hpd hqd hpq).symm
    · simpa [eventValue, e] using ht
    · simp [encodek]
  have hd : (sanitized (c, p)).Dom := Nat.rfindOpt_dom.mpr ⟨e, x, hs⟩
  obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨i, hi⟩ := Nat.rfindOpt_spec hz
  obtain ⟨hiw, _, y, hy, hdz⟩ := stage_iff.mp hi
  obtain ⟨z', hz', he⟩ := event_mem hc hiw hy
  have hh : z' = z := by simpa [← he, encodek] using hdz
  rw [Part.mem_unique hx hz', hh]
  exact hz

private def tag (i : ℕ) (p : Word) : Word :=
  List.replicate i true ++ false :: p

private def tagIndex (p : Word) : ℕ :=
  (p.takeWhile id).length

private def tagRest (p : Word) : Word :=
  p.dropWhile id

private def parse (p : Word) : Option (Code × Word) :=
  if tagRest p = [] then none
  else (decode (tagIndex p) : Option Code).map fun c => (c, (tagRest p).tail)

private theorem primrec_parse : Primrec parse := by
  have hi : Primrec tagIndex := Primrec.list_length.comp (Primrec.list_takeWhile Primrec.id)
  have hr : Primrec tagRest := Primrec.list_dropWhile Primrec.id
  exact Primrec.ite (Primrec.eq.comp hr (Primrec.const [])) (Primrec.const none)
    (Primrec.option_map (Primrec.decode.comp hi) (Primrec.snd.pair
      (Primrec.list_tail.comp (hr.comp Primrec.fst))))

private theorem tag_parts (i : ℕ) (p : Word) :
    tagIndex (tag i p) = i ∧ tagRest (tag i p) = false :: p := by
  induction i with
  | zero => simp [tagIndex, tagRest, tag]
  | succ i ih =>
    simp [tag, List.replicate_succ, tagIndex, tagRest] at ih ⊢

private theorem parse_tag (c : Code) (p : Word) :
    parse (tag (encode c) p) = some (c, p) := by
  simp [parse, (tag_parts (encode c) p).1, (tag_parts (encode c) p).2]

private theorem tag_reconstruct (p : Word) (h : tagRest p ≠ []) :
    p = tag (tagIndex p) (tagRest p).tail := by
  induction p with
  | nil => exact (h rfl).elim
  | cons b p ih =>
    cases b with
    | false => simp [tagRest, tag, tagIndex]
    | true =>
      have h' : tagRest p ≠ [] := by simpa [tagRest] using h
      simpa [tagRest, tag, tagIndex, List.replicate_succ] using congrArg (true :: ·) (ih h')

private theorem parse_mem_shape {p q : Word} {c : Code} (h : (c, q) ∈ parse p) :
    p = tag (tagIndex p) q ∧ c ∈ (decode (tagIndex p) : Option Code) := by
  classical
  unfold parse at h
  split at h
  · simp at h
  · rename_i hn
    obtain ⟨c', hc', he⟩ := Option.map_eq_some_iff.mp h
    change (c', (tagRest p).tail) = (c, q) at he
    cases he
    exact ⟨tag_reconstruct p hn, hc'⟩

private theorem tag_prefix {i j : ℕ} {p q : Word} (h : tag i p <+: tag j q) :
    i = j ∧ p <+: q := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [tag, List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [tag, List.replicate_succ] at h
    | succ j =>
      obtain ⟨rfl, hpq⟩ := ih (by simpa [tag, List.replicate_succ] using h)
      exact ⟨rfl, hpq⟩

private def universal (p : Word) : Part Word :=
  Part.bind (parse p : Part (Code × Word)) sanitized

private theorem partrec_universal : Partrec universal :=
  primrec_parse.to_comp.ofOption.bind (partrec_sanitized.comp Computable.snd).to₂

theorem optimal_exists : ∃ U : Word →. Word, Optimal U := by
  refine ⟨universal, ⟨partrec_universal, ?_⟩, ?_⟩
  · intro p q hp hq hpq
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hp
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hq
    obtain ⟨⟨c, p'⟩, hcp, hxp⟩ := Part.mem_bind_iff.mp hx
    obtain ⟨⟨d, q'⟩, hcq, hyq⟩ := Part.mem_bind_iff.mp hy
    obtain ⟨hps, hc⟩ := parse_mem_shape (Part.mem_coe.mp hcp)
    obtain ⟨hqs, hd⟩ := parse_mem_shape (Part.mem_coe.mp hcq)
    have htags : tag (tagIndex p) p' <+: tag (tagIndex q) q' := by
      conv at hpq => lhs; rw [hps]
      conv at hpq => rhs; rw [hqs]
      exact hpq
    obtain ⟨hi, hs⟩ := tag_prefix htags
    have hcd : c = d := Option.some.inj ((show _ = some c from hc).symm.trans
      (hi ▸ (show _ = some d from hd)))
    subst d
    have hp'q' := sanitized_prefix c (Part.dom_iff_mem.mpr ⟨x, hxp⟩)
      (Part.dom_iff_mem.mpr ⟨y, hyq⟩) hs
    exact hps.trans ((congrArg₂ tag hi hp'q').trans hqs.symm)
  · intro V hV
    obtain ⟨c, hc⟩ := sanitized_simulates hV
    refine ⟨encode c + 1, fun p x hx => ⟨tag (encode c) p, ?_, ?_⟩⟩
    · apply Part.mem_bind (a := (c, p)) _ (hc p x hx)
      exact Part.mem_coe.mpr (parse_tag c p)
    · simp [tag]
      omega

end PrefixUniverse
theorem solution : type_of% @main := by
  refine ⟨PrefixUniverse.optimal_exists, ?_⟩
  intro U hU
  exact ⟨cdfCount_eq_prob U, cdf_uncomputable hU⟩

end OMA.S_mo_314767

theorem OMA.solution : type_of% @OMA.S_mo_314767.main :=
  OMA.S_mo_314767.solution
