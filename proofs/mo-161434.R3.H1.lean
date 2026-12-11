import OMAReductions.R_mo_161434_R3
import Mathlib.Order.WellFounded
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Max
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.WithBot
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Constructions
import Mathlib.Computability.PartrecCode
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Set

-- Credit: @shalunov
-- Source: https://mathoverflow.net/questions/161434

/-! An arm omitting one plus reverse omega has a computable presentation.
The proof treats arbitrary convex families of isolated branches. Its split codes
enumerate exactly the noninitial elements of the family in their original order. -/

namespace OMA.S_mo_161434.CutModel

def splitDomain (T : Set (List Bool)) : Set ℕ :=
  {n | let w := (Encodable.decode (α := List Bool) n).getD []
       Encodable.encode w = n ∧ w ++ [false] ∈ T ∧ w ++ [true] ∈ T}

def word (n : ℕ) : List Bool := (Encodable.decode (α := List Bool) n).getD []
def threshold (w : List Bool) (i : ℕ) : Bool := ((w ++ [true])[i]?).getD false
def splitLT (q : ℕ × ℕ) : Prop := LexLess (threshold (word q.1)) (threshold (word q.2))
def leftOfPath (p : ℕ → Bool) (n : ℕ) : Prop := ¬ LexLess p (threshold (word n))
end OMA.S_mo_161434.CutModel

namespace OMA.S_mo_161434.CutModel

theorem lex_iff_order {a b : ℕ → Bool} : LexLess a b ↔ toLex a < toLex b := by
  change (∃ n, (∀ i < n, a i = b i) ∧ a n = false ∧ b n = true) ↔
    ∃ n, (∀ i < n, a i = b i) ∧ a n < b n
  simp only [Bool.lt_iff]

theorem threshold_before (w : List Bool) {i : ℕ} (hi : i < w.length) :
    threshold w i = w[i] := by
  simp [threshold, List.getElem?_append, hi, List.getElem?_eq_getElem hi]

theorem threshold_at (w : List Bool) : threshold w w.length = true := by
  simp [threshold, List.getElem?_append]

theorem threshold_after (w : List Bool) {i : ℕ} (hi : w.length < i) :
    threshold w i = false := by
  have hn : (w ++ [true]).length ≤ i := by simp; omega
  simp [threshold, List.getElem?_eq_none hn]

theorem threshold_injective : Function.Injective threshold := by
  intro s t he
  have hl : s.length = t.length := by
    rcases lt_trichotomy s.length t.length with h | h | h
    · have := congrFun he t.length
      simp [threshold_after s h, threshold_at] at this
    · exact h
    · have := congrFun he s.length
      simp [threshold_after t h, threshold_at] at this
  apply List.ext_getElem hl
  intro i hi hj
  simpa [threshold_before s hi, threshold_before t hj] using congrFun he i

/-- Membership below a split is decided by its finite prefix, including the splitting bit. -/
theorem below_congr (w : List Bool) {p q : ℕ → Bool}
    (h : ∀ i ≤ w.length, p i = q i) :
    LexLess p (threshold w) ↔ LexLess q (threshold w) := by
  have trans {a b : ℕ → Bool} (he : ∀ i ≤ w.length, a i = b i)
      (hl : LexLess a (threshold w)) : LexLess b (threshold w) := by
    obtain ⟨n, hsame, hn, ht⟩ := hl
    have hle : n ≤ w.length := le_of_not_gt (fun hlt => by simpa [threshold_after w hlt] using ht)
    exact ⟨n, fun i hi => (he i (le_of_lt (lt_of_lt_of_le hi hle))).symm.trans (hsame i hi),
      (he n hle).symm.trans hn, ht⟩
  exact ⟨trans h, trans fun i hi => (h i hi).symm⟩

theorem path_extending {T : Set (List Bool)} (hT : IsPAC T) {w : List Bool} (hw : w ∈ T) :
    ∃ p : ℕ → Bool, IsPath T p ∧ Extends p w := by
  classical
  let step (v : T) : T := ⟨v.val ++ [(hT.2.2.1 v.val v.property).choose],
    (hT.2.2.1 v.val v.property).choose_spec⟩
  let nodes : ℕ → T := Nat.rec ⟨w, hw⟩ (fun _ v => step v)
  have len (n : ℕ) : (nodes n).val.length = w.length + n := by
    induction n with
    | zero => simp [nodes]
    | succ n ih =>
      change ((nodes n).val ++ [_]).length = _
      simp [ih, Nat.add_assoc]
  have inc (n : ℕ) : (nodes n).val <+: (nodes (n+1)).val := List.prefix_append _ _
  have mono {i j : ℕ} (h : i ≤ j) : (nodes i).val <+: (nodes j).val := by
    induction h with
    | refl => exact List.prefix_refl _
    | step h ih => exact ih.trans (inc _)
  have enough (i : ℕ) : i < (nodes (i+1)).val.length := by
    calc
      i < i+1 := Nat.lt_succ_self i
      _ ≤ w.length + (i+1) := Nat.le_add_left _ _
      _ = (nodes (i+1)).val.length := (len (i+1)).symm
  let p (i : ℕ) := (nodes (i+1)).val[i]'(enough i)
  refine ⟨p, fun n => hT.2.1 _ (nodes n).val ?_ (nodes n).property, ?_⟩
  · apply List.prefix_iff_getElem.mpr
    refine ⟨by simp [len], ?_⟩
    intro i hi
    have hin : i < n := by simpa using hi
    simp only [List.getElem_ofFn]
    exact (mono (Nat.succ_le_of_lt hin)).getElem (enough i)
  · intro i
    exact (mono (Nat.zero_le (i+1))).getElem i.isLt

theorem extends_before {p : ℕ → Bool} {w : List Bool} {b : Bool}
    (h : Extends p (w ++ [b])) {i : ℕ} (hi : i < w.length) :
    p i = threshold w i := by
  rw [threshold_before w hi]
  have he := h ⟨i, by simp; omega⟩
  simpa [List.getElem_append_left hi] using he.symm

theorem extends_at {p : ℕ → Bool} {w : List Bool} {b : Bool}
    (h : Extends p (w ++ [b])) : p w.length = b := by
  have he := h ⟨w.length, by simp⟩
  simpa [List.getElem_append_right] using he.symm

theorem extends_right {p : ℕ → Bool} {w : List Bool} (h : Extends p (w ++ [true])) :
    ∀ i ≤ w.length, p i = threshold w i := by
  intro i hi
  rcases hi.lt_or_eq with hlt | rfl
  · exact extends_before h hlt
  · simpa [threshold_at] using extends_at h

theorem extends_left {p : ℕ → Bool} {w : List Bool} (h : Extends p (w ++ [false])) :
    LexLess p (threshold w) :=
  ⟨w.length, fun _ hi => extends_before h hi, extends_at h, threshold_at w⟩

theorem split_sides {T : Set (List Bool)} (hT : IsPAC T) (s : splitDomain T) :
    (∃ p, IsPath T p ∧ leftOfPath p s.val) ∧ (∃ p, IsPath T p ∧ ¬ leftOfPath p s.val) := by
  obtain ⟨p,hp,he⟩ := path_extending hT s.property.2.2
  obtain ⟨q,hq,hf⟩ := path_extending hT s.property.2.1
  exact ⟨⟨p,hp,fun h => lt_irrefl _ (lex_iff_order.mp ((below_congr _ (extends_right he)).mp h))⟩,
    ⟨q,hq,fun h => h (extends_left hf)⟩⟩

theorem split_separate {T : Set (List Bool)} (hT : IsPAC T) {s t : splitDomain T}
    (hlt : splitLT (s.val,t.val)) : ∃ p, IsPath T p ∧ leftOfPath p s.val ∧ ¬leftOfPath p t.val := by
  classical
  let ws := word s.val
  let wt := word t.val
  change LexLess (threshold ws) (threshold wt) at hlt
  by_cases hl : wt.length ≤ ws.length
  · obtain ⟨p,hp,he⟩ := path_extending hT s.property.2.2
    have ha : ∀ i ≤ ws.length, p i = threshold ws i := extends_right he
    refine ⟨p,hp,fun h => lt_irrefl _ (lex_iff_order.mp ((below_congr ws ha).mp h)), ?_⟩
    exact fun h => h ((below_congr wt (fun i hi => ha i (hi.trans hl))).mpr hlt)
  · obtain ⟨p,hp,he⟩ := path_extending hT t.property.2.1
    have ha : ∀ i ≤ ws.length, p i = threshold wt i := fun i hi =>
      extends_before he (lt_of_le_of_lt hi (lt_of_not_ge hl))
    exact ⟨p,hp,fun h => (lex_iff_order.mp hlt).asymm (lex_iff_order.mp ((below_congr ws ha).mp h)),
      fun h => h (extends_left he)⟩

end OMA.S_mo_161434.CutModel

namespace OMA.S_mo_161434.CutModel

private theorem word_comp : Computable word :=
  Computable.option_getD Computable.decode (Computable.const [])

private theorem threshold_comp : Computable₂ threshold :=
  (Computable.option_getD
    (Computable.list_getElem?.comp (Computable.list_append.comp
      Computable.fst (Computable.const [true])) Computable.snd)
    (Computable.const false)).to₂

private theorem threshold_zero (w : List Bool) {i : ℕ} (hi : w.length + 1 ≤ i) :
    threshold w i = false := by
  have hn : (w ++ [true]).length ≤ i := by simpa using hi
  simp only [threshold, List.getElem?_eq_none hn, Option.getD_none]

/-- Locate the first disagreement, or the end of the finite support if there is none. -/
private theorem lex_finite_right_comp {α : Type*} [Primcodable α]
    {u v : α → ℕ → Bool} {bound : α → ℕ} (hu : Computable₂ u) (hv : Computable₂ v)
    (hb : Computable bound) (hend : ∀ a i, bound a ≤ i → v a i = false) :
    ComputablePred (fun a => LexLess (u a) (v a)) := by
  classical
  let P (a : α) (i : ℕ) := i = bound a ∨ u a i ≠ v a i
  have hex : ∀ a, ∃ i, P a i := fun a => ⟨bound a, Or.inl rfl⟩
  let first (a : α) := Nat.find (hex a)
  have hP : ComputablePred (fun z : α × ℕ => P z.1 z.2) := by
    apply Computable.computablePred
    have heq : Computable (fun z : α × ℕ => decide (z.2 = bound z.1)) :=
      Primrec.eq.decide.to_comp.comp Computable.snd (hb.comp Computable.fst)
    have hne : Computable (fun z : α × ℕ => !(decide (u z.1 z.2 = v z.1 z.2))) :=
      Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp hu hv)
    exact (Primrec.or.to_comp.comp heq hne).of_eq (fun z => by simp [P])
  have hf : Computable first := Computable.find hP hex
  have hequiv (a : α) : u a (first a) = false ∧ v a (first a) = true ↔ LexLess (u a) (v a) := by
    constructor
    · rintro ⟨hl, hr⟩
      refine ⟨first a, ?_, hl, hr⟩
      intro i hi
      exact not_ne_iff.mp fun hn => Nat.find_min (hex a) hi (Or.inr hn)
    · rintro ⟨i, he, hl, hr⟩
      have hi : i < bound a := lt_of_not_ge (fun h => by simpa [hr] using hend a i h)
      have hfi : first a ≤ i := Nat.find_min' (hex a) (Or.inr (by simp [hl, hr]) : P a i)
      have eq : first a = i := le_antisymm hfi (le_of_not_gt (by
        intro h
        rcases (Nat.find_spec (hex a) : P a (first a)) with hk | hk
        · exact (not_lt_of_ge (show bound a ≤ first a from hk.symm.le)) (h.trans hi)
        · exact hk (he _ h)))
      simpa [eq] using And.intro hl hr
  have hl := (hu.comp Computable.id hf)
  have hr := (hv.comp Computable.id hf)
  refine ComputablePred.computable_iff.mpr
    ⟨fun a => !(u a (first a)) && v a (first a),
      Primrec.and.to_comp.comp (Primrec.not.to_comp.comp hl) hr, ?_⟩
  funext a
  apply propext
  simpa using (hequiv a).symm

private theorem threshold_bound_comp : Computable (fun n => (word n).length + 1) :=
  Primrec.succ.to_comp.comp (Computable.list_length.comp word_comp)

theorem splitDomain_comp {T : Set (List Bool)} (hT : IsPAC T) :
    ComputablePred (fun n => n ∈ splitDomain T) := by
  obtain ⟨test, htest, hspec⟩ := ComputablePred.computable_iff.mp hT.1
  have hmem (w : List Bool) : w ∈ T ↔ test w = true := (congrFun hspec w).to_iff
  have hbit (b : Bool) : Computable (fun n => test (word n ++ [b])) :=
    htest.comp (Computable.list_append.comp word_comp (Computable.const [b]))
  let mask (n : ℕ) := (Encodable.encode (word n) == n) &&
    (test (word n ++ [false]) && test (word n ++ [true]))
  refine ComputablePred.computable_iff.mpr ⟨mask, Primrec.and.to_comp.comp
    (Primrec.beq.to_comp.comp (Computable.encode.comp word_comp) Computable.id)
    (Primrec.and.to_comp.comp (hbit false) (hbit true)), ?_⟩
  funext n
  apply propext
  change (Encodable.encode (word n) = n ∧ word n ++ [false] ∈ T ∧ word n ++ [true] ∈ T) ↔
    mask n = true
  simp only [mask, Bool.and_eq_true, beq_iff_eq]
  exact and_congr Iff.rfl (and_congr (hmem _) (hmem _))

theorem splitLT_comp : ComputablePred splitLT := by
  have hleft : Computable₂ (fun q : ℕ × ℕ => threshold (word q.1)) :=
    threshold_comp.comp₂ ((word_comp.comp Computable.fst).comp Computable.fst).to₂ Computable.snd.to₂
  have hright : Computable₂ (fun q : ℕ × ℕ => threshold (word q.2)) :=
    threshold_comp.comp₂ ((word_comp.comp Computable.snd).comp Computable.fst).to₂ Computable.snd.to₂
  exact lex_finite_right_comp hleft hright (threshold_bound_comp.comp Computable.snd)
    fun q _ h => threshold_zero (word q.2) h

theorem leftOfPath_comp {p : ℕ → Bool} (hp : Computable p) : ComputablePred (leftOfPath p) := by
  exact (lex_finite_right_comp (hp.comp Computable.snd).to₂
    (threshold_comp.comp₂ (word_comp.comp Computable.fst).to₂ Computable.snd.to₂)
    threshold_bound_comp (fun n _ h => threshold_zero (word n) h)).not

end OMA.S_mo_161434.CutModel

namespace OMA.S_mo_161434.CutModel
open Set OMA.S_mo_161434

private theorem exprLex {a b : ℕ → Bool} :
    LexLess a b ↔ toLex a < toLex b := by
  change (∃ n, (∀ i < n, a i = b i) ∧ a n = false ∧ b n = true) ↔
    ∃ n, (∀ i < n, a i = b i) ∧ a n < b n
  simp only [Bool.lt_iff]

private theorem clopenPrefixTest (n : ℕ) (s : Set (Fin n → Bool)) :
    IsClopen {p : ℕ → Bool | (fun i : Fin n => p i.val) ∈ s} := by
  have hc : Continuous (fun p : ℕ → Bool => fun i : Fin n => p i) :=
    continuous_pi (fun i => continuous_apply (i : ℕ))
  exact ⟨(isClosed_discrete s).preimage hc, (isOpen_discrete s).preimage hc⟩

private theorem closedPathSpace (T : Set (List Bool)) : IsClosed {p | IsPath T p} := by
  change IsClosed {p : ℕ → Bool | ∀ n : ℕ, List.ofFn (fun i : Fin n => p i) ∈ T}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => (clopenPrefixTest n {b | List.ofFn b ∈ T}).1

private theorem clopenExtends (w : List Bool) :
    IsClopen {q : ℕ → Bool | Extends q w} :=
  clopenPrefixTest w.length {b | ∀ i : Fin w.length, w[i] = b i}

private theorem openBelow (p : ℕ → Bool) : IsOpen {q | LexLess q p} := by
  change IsOpen {q : ℕ → Bool | ∃ n, (∀ i < n, q i = p i) ∧ q n = false ∧ p n = true}
  rw [Set.ofPred_exists]
  apply isOpen_iUnion
  intro n
  let B : Set (Fin (n+1) → Bool) := {b | (∀ i : Fin n, b i.castSucc = p i) ∧ b (Fin.last n) = false ∧ p n = true}
  convert (clopenPrefixTest (n+1) B).2 using 1
  ext q
  change ((∀ i < n, q i = p i) ∧ _) ↔ ((∀ i : Fin n, q i = p i) ∧ _)
  simp only [Fin.forall_iff, Fin.val_last]

private theorem openAbove (p : ℕ → Bool) : IsOpen {q | LexLess p q} := by
  change IsOpen {q : ℕ → Bool | ∃ n, (∀ i < n, p i = q i) ∧ p n = false ∧ q n = true}
  rw [Set.ofPred_exists]
  apply isOpen_iUnion
  intro n
  let B : Set (Fin (n+1) → Bool) := {b | (∀ i : Fin n, p i = b i.castSucc) ∧ p n = false ∧ b (Fin.last n) = true}
  convert (clopenPrefixTest (n+1) B).2 using 1
  ext q
  change ((∀ i < n, p i = q i) ∧ _) ↔ ((∀ i : Fin n, p i = q i) ∧ _)
  simp only [Fin.forall_iff, Fin.val_last]

/-- Ordered clopen final segments that distinguish successive coordinates realize every cut. -/
private theorem realizeCuts {P D : Type*} [TopologicalSpace P] [LinearOrder P]
    [CompactSpace P] [Nonempty P] [ClosedIciTopology P] [ClosedIicTopology P]
    [LinearOrder D] (U : D → Set P) (hcl : ∀ d, IsClopen (U d))
    (hup : ∀ d, IsUpperSet (U d)) (hne : ∀ d, (U d).Nonempty)
    (hproper : ∀ d, ((U d)ᶜ).Nonempty)
    (hsep : ∀ {s t : D}, s < t → ∃ a, a ∈ U s ∧ a ∉ U t)
    {C : Set D} (hc : IsLowerSet C) : ∃ x, ∀ s, x ∈ U s ↔ s ∈ C := by
  classical
  let L : Set P := {x | ∀ t : {d // d ∉ C}, x ∉ U t.val}
  have hL : IsClosed L := by
    change IsClosed {x : P | ∀ t : {d // d ∉ C}, x ∉ U t.val}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => (hcl t.val).2.isClosed_compl
  obtain ⟨p, _, hmin⟩ := (isCompact_univ (X := P)).exists_isLeast univ_nonempty
  have hpl : p ∈ L := by
    intro t hpt
    obtain ⟨q, hq⟩ := hproper t.val
    exact hq (hup t.val (hmin (mem_univ q)) hpt)
  obtain ⟨x, hx, hmax⟩ := hL.isCompact.exists_isGreatest ⟨p, hpl⟩
  refine ⟨x, fun s => ⟨fun hxs => ?_, fun hs => ?_⟩⟩
  · by_contra hsc
    exact hx ⟨s, hsc⟩ hxs
  · obtain ⟨m, hm, hleast⟩ := (hcl s).1.isCompact.exists_isLeast (hne s)
    apply hup s _ hm
    apply hmax
    intro t hmt
    have hst : s < t.val := lt_of_not_ge (fun h => t.property (hc h hs))
    obtain ⟨z, hz, hz'⟩ := hsep hst
    exact hz' (hup t.val (hleast hz) hmt)

theorem clopenOfPrefix {T : Set (List Bool)} (n : ℕ)
    (U : Set {p // IsPath T p})
    (h : ∀ p q : {p // IsPath T p}, (∀ i < n, p.val i = q.val i) → (p ∈ U ↔ q ∈ U)) :
    IsClopen U := by
  let r : {p // IsPath T p} → (Fin n → Bool) := fun p i => p.val i
  let B := r '' U
  have hc : Continuous r :=
    continuous_pi fun i => (continuous_apply (i : ℕ)).comp continuous_subtype_val
  have heq : r ⁻¹' B = U := by
    ext p
    change (∃ q ∈ U, r q = r p) ↔ p ∈ U
    constructor
    · rintro ⟨q, hq, eq⟩
      exact (h q p (fun i hi => congrFun eq ⟨i, hi⟩)).mp hq
    · exact fun hp => ⟨p, hp, rfl⟩
  rw [← heq]
  exact ⟨(isClosed_discrete B).preimage hc, (isOpen_discrete B).preimage hc⟩

theorem realizePathCuts {T : Set (List Bool)} (h : ∃ p, IsPath T p)
    {I : Type*} [LinearOrder I] (U : I → Set {p // IsPath T p})
    (hcl : ∀ d, IsClopen (U d))
    (hup : ∀ d (p q : {p // IsPath T p}), ¬ LexLess q.val p.val → p ∈ U d → q ∈ U d)
    (hne : ∀ d, (U d).Nonempty) (hproper : ∀ d, ((U d)ᶜ).Nonempty)
    (hsep : ∀ {s t : I}, s < t → ∃ a, a ∈ U s ∧ a ∉ U t)
    {C : Set I} (hc : IsLowerSet C) : ∃ x, ∀ s, x ∈ U s ↔ s ∈ C := by
  classical
  let P := {q // IsPath T q}
  let lin : LinearOrder P := LinearOrder.lift' (fun q : P => toLex q.val)
    (fun _ _ h => Subtype.ext (congrArg ofLex h))
  letI : LinearOrder P := lin
  letI : PartialOrder P := lin.toPartialOrder
  letI : Preorder P := lin.toPreorder
  letI : LT P := lin.toLT
  letI : LE P := lin.toLE
  have equivLT (q r : P) : LexLess q.val r.val ↔ q < r := by
    change LexLess q.val r.val ↔ toLex q.val < toLex r.val
    exact exprLex
  letI : Nonempty P := ⟨⟨h.choose, h.choose_spec⟩⟩
  letI : CompactSpace P := isCompact_iff_compactSpace.mp (closedPathSpace T).isCompact
  letI : ClosedIciTopology P := ⟨fun q => by
    rw [← compl_Iio]
    apply IsOpen.isClosed_compl
    convert (openBelow q.val).preimage (continuous_subtype_val (p := fun r => IsPath T r)) using 1
    ext r; exact (equivLT r q).symm⟩
  letI : ClosedIicTopology P := ⟨fun q => by
    rw [← compl_Ioi]
    apply IsOpen.isClosed_compl
    convert (openAbove q.val).preimage (continuous_subtype_val (p := fun r => IsPath T r)) using 1
    ext r; exact (equivLT q r).symm⟩
  apply realizeCuts (P := P) U hcl _ hne hproper hsep hc
  intro d a b hab ha
  exact hup d a b (fun hba => (not_lt_of_ge hab) ((equivLT b a).mp hba)) ha

end OMA.S_mo_161434.CutModel

open Set OMA.S_mo_161434

namespace Greedy

private theorem coneLeastCountable {T : Set (List Bool)} (h : IsPAC T) :
    {p | IsPath T p}.Countable := by
  let F : {p // IsPath T p} → {f : ℕ → ℕ // Computable f} :=
    fun p => ⟨fun n => Encodable.encode (p.val n), Computable.encode.comp (h.2.2.2 _ p.property)⟩
  apply Function.Injective.countable (f := F)
  intro p q he
  apply Subtype.ext
  funext n
  apply Encodable.encode_injective
  exact congrArg (fun g : {f : ℕ → ℕ // Computable f} => g.val n) he

private theorem coneLeastClosedCountable {B : Set (ℕ → Bool)}
    (hb : IsClosed B) (hc : B.Countable) (hn : B.Nonempty) :
    ∃ p ∈ B, ∃ n : ℕ, ∀ q ∈ B, (∀ i < n, q i = p i) → q = p := by
  classical
  letI : Countable B := hc
  letI : Nonempty B := hn.to_subtype
  letI : LocallyCompactSpace B := hb.locallyCompactSpace
  obtain ⟨p, q, hq⟩ := nonempty_interior_of_iUnion_of_closed
    (X := B) (f := fun p : B => ({p} : Set B)) (fun _ => isClosed_singleton)
    (by
      apply Set.eq_univ_of_forall
      intro y
      exact Set.mem_iUnion.mpr ⟨y, Set.mem_singleton y⟩)
  have hqp : q = p := Set.mem_singleton_iff.mp (interior_subset hq)
  subst q
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp (isOpen_interior (s := ({p} : Set B)))
  have hpU : p.val ∈ U := by
    change p ∈ Subtype.val ⁻¹' U
    rw [hpre]
    exact hq
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU p.val hpU
  refine ⟨p.val, p.property, I.sup id + 1, ?_⟩
  intro q hqB agree
  have hqU : q ∈ U := hsub (fun i hi => by
    rw [agree i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
    exact (hu i hi).2)
  have hqint : (⟨q, hqB⟩ : B) ∈ interior ({p} : Set B) := by
    rw [← hpre]
    exact hqU
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp (interior_subset hqint))
private theorem coneLeastClopenTest (n : ℕ) (s : Set (Fin n → Bool)) :
    IsClopen {p : ℕ → Bool | (fun i : Fin n => p i.val) ∈ s} := by
  have hc : Continuous (fun p : ℕ → Bool => fun i : Fin n => p i) :=
    continuous_pi (fun i => continuous_apply (i : ℕ))
  exact ⟨(isClosed_discrete s).preimage hc, (isOpen_discrete s).preimage hc⟩

private theorem coneLeastClosedPaths (T : Set (List Bool)) : IsClosed {p | IsPath T p} := by
  change IsClosed {p : ℕ → Bool | ∀ n : ℕ, List.ofFn (fun i : Fin n => p i) ∈ T}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => (coneLeastClopenTest n {b | List.ofFn b ∈ T}).1

private theorem coneLeastClopenExtends (w : List Bool) :
    IsClopen {q : ℕ → Bool | Extends q w} :=
  coneLeastClopenTest w.length {b | ∀ i : Fin w.length, w[i] = b i}

/-- Isolated paths are dense at any path of a PAC tree. -/
theorem coneLeastDensePath {T : Set (List Bool)} (hT : IsPAC T)
    {p : ℕ → Bool} (hp : IsPath T p) (n : ℕ) :
    ∃ q, IsIsolatedPath T q ∧ ∀ i < n, q i = p i := by
  classical
  let w := List.ofFn (fun i : Fin n => p i)
  let B : Set (ℕ → Bool) := {r | IsPath T r ∧ Extends r w}
  have hpw : Extends p w := by simp [Extends, w]
  have hclosed : IsClosed B := (coneLeastClosedPaths T).inter (coneLeastClopenExtends w).1
  have hcount : B.Countable := (coneLeastCountable hT).mono (fun _ h => h.1)
  obtain ⟨q, hq, k, hk⟩ := coneLeastClosedCountable hclosed hcount ⟨p, hp, hpw⟩
  have hagree : ∀ i < n, q i = p i := by
    intro i hi
    have hiw : i < w.length := by simpa [w] using hi
    exact (hq.2 ⟨i, hiw⟩).symm.trans (hpw ⟨i, hiw⟩)
  refine ⟨q, ⟨hq.1, List.ofFn (fun i : Fin (max n k) => q i), by simp [Extends], ?_⟩, hagree⟩
  intro r hr hs
  have hrq : ∀ i < max n k, r i = q i := by
    intro i hi
    have v := hs ⟨i, by simpa using hi⟩
    simpa using v.symm
  apply hk r ⟨hr, ?_⟩ (fun i hi => hrq i (lt_of_lt_of_le hi (le_max_right n k)))
  intro i
  have hi : i.val < n := by simpa [w] using i.isLt
  exact (hq.2 i).trans (hrq i (lt_of_lt_of_le hi (le_max_left n k))).symm

end Greedy

open Set OMA.S_mo_161434 OMA.S_mo_161434.CutModel
namespace Greedy

/-- A noninitial isolated branch is the least branch above a particular split. -/
theorem nearestSplit {T : Set (List Bool)} {S : Set (ℕ → Bool)}
    (paths : ∀ r ∈ S, IsPath T r) {q : ℕ → Bool} (hq : IsIsolatedPath T q)
    (below : ∃ z ∈ S, LexLess z q) :
    ∃ s : splitDomain T, (∃z∈S, LexLess z (threshold (word s.val))) ∧
      ¬ LexLess q (threshold (word s.val)) ∧
      ∀ r ∈ S, LexLess r q → LexLess r (threshold (word s.val)) := by
  classical
  obtain ⟨hqpath, w, hw, iso⟩ := hq
  let P (n : ℕ) := ∃ z ∈ S, (∀ i < n, z i = q i) ∧ z n = false ∧ q n = true
  have bound {n} (h : P n) : n ≤ w.length := by
    obtain ⟨z, hz, ag, zl, qr⟩ := h
    by_contra! too
    have e : z = q := iso z (paths z hz) (fun i => (hw i).trans (ag i (i.isLt.trans too)).symm)
    have bits := congrFun e n
    simp [zl, qr] at bits
  obtain ⟨z, hz, n₀, a₀, z₀, q₀⟩ := below
  have valid : P n₀ := ⟨z, hz, a₀, z₀, q₀⟩
  let n := Nat.findGreatest P w.length
  obtain ⟨u, hu, uagr, ubit, qbit⟩ : P n := Nat.findGreatest_spec (bound valid) valid
  let v := List.ofFn (fun i : Fin n => q i.val)
  have uv : List.ofFn (fun i : Fin n => u i.val) = v := by
    congr 1
    funext i
    exact uagr _ i.isLt
  have vl : v ++ [false] ∈ T := by
    simpa only [List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last, ubit, uv] using (paths u hu) (n+1)
  have vr : v ++ [true] ∈ T := by
    simpa only [List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last, qbit, v] using hqpath (n+1)
  let s : splitDomain T := ⟨Encodable.encode v, by simpa [splitDomain] using And.intro vl vr⟩
  have ws : word s.val = v := by simp [s,word]
  have len : v.length = n := List.length_ofFn
  have pre {i} (hi : i < n) : q i = threshold v i := by
    rw [threshold_before v (len ▸ hi)]
    simp [v]
  have bit : threshold v n = true := len ▸ threshold_at v
  refine ⟨s,?_,?_,?_⟩ <;> rw [ws]
  · exact ⟨u,hu,n,fun i hi => (uagr i hi).trans (pre hi),ubit,bit⟩
  · apply fun h => lt_irrefl _ (lex_iff_order.mp ((below_congr v ?_).mp h))
    intro i hi
    rw [len] at hi
    rcases hi.lt_or_eq with hl | rfl
    · exact pre hl
    · exact qbit.trans bit.symm
  · rintro r hr ⟨k, a, l, h⟩
    have pk : P k := ⟨r,hr,a,l,h⟩
    have kn : k ≤ n := Nat.le_findGreatest (bound pk) pk
    refine ⟨k, fun i hi => (a i hi).trans (pre (hi.trans_le kn)), l, ?_⟩
    rcases kn.lt_or_eq with hl | rfl
    · exact (pre hl).symm.trans h
    · exact bit

end Greedy

open Set OMA.S_mo_161434 OMA.S_mo_161434.CutModel
namespace Greedy

private theorem cutLeast (S : Set (ℕ → Bool)) (t : ℕ → Bool)
    (low : ∃a∈S, LexLess a t) (hi : ∃q∈S, ¬ LexLess q t)
    (hOmit : ¬ (∃ a : S, ∃ f : ℕ → S, (∀ n, LexLess a.val (f n).val) ∧
      ∀ n, LexLess (f (n+1)).val (f n).val)) :
    ∃ q : S, ¬LexLess q.val t ∧ ∀ r : S, ¬LexLess r.val t → ¬LexLess r.val q.val := by
  classical
  obtain ⟨a,ha,hat⟩ := low
  obtain ⟨q,hq,hqt⟩ := hi
  let B := {x : S // ¬LexLess x.val t}
  by_contra absent
  have step (x : B) : ∃ y : B, LexLess y.val.val x.val.val := by
    by_contra none
    apply absent
    refine ⟨x.val,x.property,?_⟩
    intro r hr less
    exact none ⟨⟨r,hr⟩,less⟩
  let f (n : ℕ) : B := Nat.rec ⟨⟨q,hq⟩,hqt⟩ (fun _ x => (step x).choose) n
  apply hOmit
  refine ⟨⟨a,ha⟩,fun n => (f n).val,?_,fun n => (step (f n)).choose_spec⟩
  intro n
  apply lex_iff_order.mpr
  exact (lex_iff_order.mp hat).trans_le (le_of_not_gt (fun h => (f n).property (lex_iff_order.mpr h)))

private theorem codeInj {T : Set (List Bool)} {a b : splitDomain T}
    (he : threshold (word a.val) = threshold (word b.val)) : a = b := by
  apply Subtype.ext
  exact a.property.1.symm.trans ((congrArg Encodable.encode (threshold_injective he)).trans b.property.1)

theorem cutCoding {T : Set (List Bool)} (hT : IsPAC T)
    (S : Set (ℕ → Bool)) (iso : ∀ q∈S, IsIsolatedPath T q)
    (conv : ∀ x∈S, ∀ y∈S, ∀ r, IsIsolatedPath T r → LexLess x r → LexLess r y → r∈S)
    (hOmit : ¬ (∃ a : S, ∃ f : ℕ → S, (∀ n, LexLess a.val (f n).val) ∧
      ∀ n, LexLess (f (n+1)).val (f n).val))
    (D : Set ℕ) (hD : ∀ n, n∈D ↔ n∈splitDomain T ∧
      (∃a∈S, LexLess a (threshold (word n))) ∧ (∃b∈S, ¬LexLess b (threshold (word n)))) :
    ∃ F : D → S, (∀ a b, splitLT (a.val,b.val) ↔ LexLess (F a).val (F b).val) ∧
      Function.Injective F ∧ ∀ x : S, (∃ z:S, LexLess z.val x.val) ↔ ∃ d, F d = x := by
  classical
  let κ (d : D) := threshold (word d.val)
  have cut (d : D) := (hD d.val).mp d.property
  have minimum (d : D) := cutLeast S (κ d) (cut d).2.1 (cut d).2.2 hOmit
  let F (d : D) : S := (minimum d).choose
  have large (d : D) : ¬ LexLess (F d).val (κ d) := (minimum d).choose_spec.1
  have least (d : D) (q : S) (h : ¬ LexLess q.val (κ d)) : ¬LexLess q.val (F d).val :=
    (minimum d).choose_spec.2 q h
  let idx (d : D) : splitDomain T := ⟨d.val,(cut d).1⟩
  have strict (a b : D) (lt : splitLT (a.val,b.val)) : LexLess (F a).val (F b).val := by
    obtain ⟨z,hz,z₁,z₂⟩ := split_separate hT (s:=idx a) (t:=idx b) lt
    have zz₁ : ¬LexLess z (κ a) := z₁
    have zz₂ : LexLess z (κ b) := Classical.not_not.mp z₂
    let n := max (word a.val).length (word b.val).length + 1
    obtain ⟨r,hr,ag⟩ := coneLeastDensePath hT hz n
    have l : ¬LexLess r (κ a) := fun h =>
      zz₁ ((below_congr _ (fun i hi => ag i (Nat.lt_succ_of_le (hi.trans (le_max_left _ _))))).mp h)
    have u : LexLess r (κ b) :=
      (below_congr _ (fun i hi => ag i (Nat.lt_succ_of_le (hi.trans (le_max_right _ _))))).mpr zz₂
    obtain ⟨x,hx,hxa⟩ := (cut a).2.1
    obtain ⟨y,hy,hyb⟩ := (cut b).2.2
    have xr : LexLess x r := lex_iff_order.mpr ((lex_iff_order.mp hxa).trans_le
      (le_of_not_gt (fun h => l (lex_iff_order.mpr h))))
    have ry : LexLess r y := lex_iff_order.mpr ((lex_iff_order.mp u).trans_le
      (le_of_not_gt (fun h => hyb (lex_iff_order.mpr h))))
    have rs : r∈S := conv x hx y hy r hr xr ry
    have fr : toLex (F a).val ≤ toLex r :=
      le_of_not_gt (fun h => least a ⟨r,rs⟩ l (lex_iff_order.mpr h))
    exact lex_iff_order.mpr ((fr.trans_lt (lex_iff_order.mp u)).trans_le
      (le_of_not_gt (fun h => large b (lex_iff_order.mpr h))))
  have idxeq (a b : D) (h : toLex (κ a) = toLex (κ b)) : a = b := by
    exact Subtype.ext (congrArg (fun z : splitDomain T => z.val) (codeInj (a:=idx a) (b:=idx b) (congrArg ofLex h)))
  have ord (a b : D) : splitLT (a.val,b.val) ↔ LexLess (F a).val (F b).val := by
    refine ⟨strict a b, fun h => ?_⟩
    rcases lt_trichotomy (toLex (κ a)) (toLex (κ b)) with lo | eq | gt
    · exact lex_iff_order.mpr lo
    · rw [idxeq a b eq] at h
      exact False.elim ((lt_irrefl _ (lex_iff_order.mp h)))
    · exact False.elim ((lex_iff_order.mp h).asymm
        (lex_iff_order.mp (strict b a (lex_iff_order.mpr gt))))
  refine ⟨F,ord,?_,?_⟩
  · intro a b h
    apply idxeq
    apply le_antisymm <;> apply le_of_not_gt
    · intro gt
      have bad := strict b a (lex_iff_order.mpr gt)
      rw [h] at bad
      exact lt_irrefl _ (lex_iff_order.mp bad)
    · intro lt
      have bad := strict a b (lex_iff_order.mpr lt)
      rw [h] at bad
      exact lt_irrefl _ (lex_iff_order.mp bad)
  · intro x
    constructor
    · rintro ⟨z,hzx⟩
      obtain ⟨s,hs0,hs1,all⟩ := nearestSplit (fun r hr => (iso r hr).1) (iso x.val x.property)
        ⟨z.val,z.property,hzx⟩
      let d : D := ⟨s.val,(hD _).mpr ⟨s.property,hs0,x.val,x.property,hs1⟩⟩
      refine ⟨d,Subtype.ext (congrArg ofLex (le_antisymm ?_ ?_))⟩
      · exact le_of_not_gt (fun h => least d x hs1 (lex_iff_order.mpr h))
      · exact le_of_not_gt (fun h => large d (all (F d).val (F d).property (lex_iff_order.mpr h)))
    · rintro ⟨d,rfl⟩
      obtain ⟨z,hz,hlt⟩ := (cut d).2.1
      refine ⟨⟨z,hz⟩,lex_iff_order.mpr ((lex_iff_order.mp hlt).trans_le ?_)⟩
      exact le_of_not_gt (fun h => large d (lex_iff_order.mpr h))

end Greedy

namespace Greedy
open Set OMA.S_mo_161434 OMA.S_mo_161434.CutModel

private theorem conjunctive_test {p q : ℕ → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun n => p n ∧ q n) := by
  obtain ⟨f,hf,rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g,hg,rfl⟩ := ComputablePred.computable_iff.mp hq
  refine ComputablePred.computable_iff.mpr ⟨fun n => f n && g n, Primrec.and.to_comp.comp hf hg, ?_⟩
  funext n
  apply propext
  exact Bool.and_eq_true_iff.symm

private theorem lower_threshold_test {T : Set (List Bool)} (hT : IsPAC T)
    (hnon : ∃ p, IsPath T p) (F : ℕ → Prop)
    (lower : ∀ s t : splitDomain T,
      toLex (threshold (word s.val)) ≤ toLex (threshold (word t.val)) → F t.val → F s.val) :
    ∃ A : Set ℕ, ComputablePred (fun n => n ∈ A) ∧
      ∀ n ∈ splitDomain T, n ∈ A ↔ F n := by
  classical
  let I := splitDomain T
  let P := {p : ℕ → Bool // IsPath T p}
  let f (s : I) := toLex (threshold (word s.val))
  have fi : Function.Injective f := by
    intro a b he
    have hw : word a.val = word b.val := threshold_injective (congrArg ofLex he)
    have ha : Encodable.encode (word a.val) = a.val := a.property.1
    have hb : Encodable.encode (word b.val) = b.val := b.property.1
    exact Subtype.ext (ha.symm.trans ((congrArg Encodable.encode hw).trans hb))
  let inst : LinearOrder I := LinearOrder.lift' f fi
  letI : LinearOrder I := inst
  letI : PartialOrder I := inst.toPartialOrder
  letI : Preorder I := inst.toPreorder
  letI : LT I := inst.toLT
  letI : LE I := inst.toLE
  have hlt (a b : I) : a < b ↔ splitLT (a.val,b.val) := lex_iff_order.symm
  let U (s : I) : Set P := {p | leftOfPath p.val s.val}
  have hmem (s : I) (p : P) : p ∈ U s ↔ f s ≤ toLex p.val := by
    change (¬ LexLess _ _) ↔ _
    exact ⟨fun h => le_of_not_gt (h ∘ lex_iff_order.mpr),
      fun h hl => (not_lt_of_ge h) (lex_iff_order.mp hl)⟩
  have hup (s : I) (p q : P) (hpq : ¬LexLess q.val p.val) (hp : p ∈ U s) : q ∈ U s :=
    (hmem s q).mpr (((hmem s p).mp hp).trans (le_of_not_gt (fun h => hpq (lex_iff_order.mpr h))))
  have hclosed (s : I) : IsClopen (U s) := by
    apply clopenOfPrefix ((word s.val).length+1)
    intro p q hh
    change (¬ LexLess _ _) ↔ (¬ LexLess _ _)
    exact not_congr (below_congr _ (fun i hi => hh i (Nat.lt_succ_of_le hi)))
  have hne (s : I) : (U s).Nonempty := by
    obtain ⟨p,hp,hs⟩ := (split_sides hT s).1
    exact ⟨⟨p,hp⟩,hs⟩
  have hprop (s : I) : ((U s)ᶜ).Nonempty := by
    obtain ⟨p,hp,hs⟩ := (split_sides hT s).2
    exact ⟨⟨p,hp⟩,hs⟩
  have hsep {s t : I} (hst : s < t) : ∃ p, p ∈ U s ∧ p ∉ U t := by
    obtain ⟨p,hp,hs,ht⟩ := split_separate hT ((hlt s t).mp hst)
    exact ⟨⟨p,hp⟩,hs,ht⟩
  let C : Set I := {s | F s.val}
  have hc : IsLowerSet C := by
    intro a b hab hb
    exact lower b a hab hb
  obtain ⟨p, hp⟩ := realizePathCuts hnon U hclosed hup hne hprop hsep hc
  refine ⟨{n | leftOfPath p.val n}, leftOfPath_comp (hT.2.2.2 _ p.property), ?_⟩
  intro n hn
  exact hp ⟨n,hn⟩

/-- The split thresholds separated strictly below and weakly above by a set
of reals form a computable subset of the split codes of a PAC tree. -/
theorem cutDomain {T : Set (List Bool)} (hT : IsPAC T) (hp : ∃ p, IsPath T p)
    (S : Set (ℕ → Bool)) :
    ∃ D : Set ℕ, ComputablePred (fun n => n ∈ D) ∧ ∀ n, n ∈ D ↔
      n ∈ splitDomain T ∧
      (∃ a ∈ S, LexLess a (threshold (word n))) ∧
      (∃ b ∈ S, ¬ LexLess b (threshold (word n))) := by
  classical
  let lo (n : ℕ) := ∃ a ∈ S, LexLess a (threshold (word n))
  let hi (n : ℕ) := ∃ b ∈ S, ¬ LexLess b (threshold (word n))
  obtain ⟨A, hA, HA⟩ := lower_threshold_test hT hp (fun n => ¬ lo n) (by
    intro s t hst ht hs
    obtain ⟨a, ha, h⟩ := hs
    exact ht ⟨a, ha, lex_iff_order.mpr ((lex_iff_order.mp h).trans_le hst)⟩)
  obtain ⟨B, hB, HB⟩ := lower_threshold_test hT hp hi (by
    rintro s t hst ⟨b, hb, h⟩
    refine ⟨b,hb, ?_⟩
    exact fun hlt => h (lex_iff_order.mpr ((lex_iff_order.mp hlt).trans_le hst)))
  refine ⟨{n | n ∈ splitDomain T ∧ n ∉ A ∧ n ∈ B},
    conjunctive_test (splitDomain_comp hT) (conjunctive_test hA.not hB), ?_⟩
  intro n
  change (n ∈ splitDomain T ∧ n ∉ A ∧ n ∈ B) ↔ n ∈ splitDomain T ∧ lo n ∧ hi n
  constructor
  · rintro ⟨hn, hna, hb⟩
    exact ⟨hn, Classical.byContradiction (fun h => hna ((HA n hn).mpr h)), (HB n hn).mp hb⟩
  · rintro ⟨hn, hl, hh⟩
    exact ⟨hn, fun h => (HA n hn).mp h hl, (HB n hn).mpr hh⟩

end Greedy

namespace OMA.S_mo_161434.Greedy

open Set

private theorem small_copy (A : Set (ℕ → Bool)) (h : A.Subsingleton) :
    ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop),
      ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ e : A ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val, (e q).val) := by
  classical
  have hc {α : Type} [Primcodable α] : ComputablePred (fun _ : α => False) :=
    (show PrimrecPred (fun _ : α => False) from
      ⟨inferInstance, Primrec.const false⟩).computablePred
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · refine ⟨∅, fun _ => False, hc, hc, Equiv.equivOfIsEmpty _ _, ?_⟩
    exact fun p => isEmptyElim p
  · let e : A ≃ ({0} : Set ℕ) :=
      { toFun := fun _ => ⟨0, rfl⟩
        invFun := fun _ => ⟨a, ha⟩
        left_inv := fun p => Subtype.ext (h ha p.property)
        right_inv := fun n => Subtype.ext (Set.mem_singleton_iff.mp n.property).symm }
    have hD : ComputablePred (fun n : ℕ => n = 0) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
    refine ⟨{0}, fun _ => False, hD, hc, e, ?_⟩
    intro p q
    refine ⟨?_, False.elim⟩
    rintro ⟨n, _, h₀, h₁⟩
    rw [h p.property q.property] at h₀
    exact Bool.noConfusion (h₀.symm.trans h₁)

private theorem lex_asymm₃ {p q : ℕ → Bool} (hp : LexLess p q) : ¬ LexLess q p := by
  have hh (a b : ℕ → Bool) : LexLess a b ↔ toLex a < toLex b := by
    change (∃ n, (∀ i < n, a i = b i) ∧ a n = false ∧ b n = true) ↔
      ∃ n, (∀ i < n, a i = b i) ∧ a n < b n
    simp only [Bool.lt_iff]
  exact fun hq => ((hh p q).mp hp).asymm ((hh q p).mp hq)

private theorem finite_concat :
  let G := fun A : Set (ℕ → Bool) =>
    ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop), ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ e : A ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val,(e q).val)
  ∀ A B : Set (ℕ → Bool), (∀ p ∈ A, ∀ q ∈ B, LexLess p q) →
    G A → G B → G (A ∪ B) := by
  classical
  intro G A B sep cpA cpB
  obtain ⟨D, rA, hD, hrA, eA, hEA⟩ := cpA
  obtain ⟨E, rB, hE, hrB, eB, hEB⟩ := cpB
  have hd : Disjoint A B :=
    Set.disjoint_left.mpr (fun _ hp hq => lex_asymm₃ (sep _ hp _ hq) (sep _ hp _ hq))
  let u := Equiv.Set.union hd
  let pool : Set ℕ := {n | if n.bodd then n.div2 ∈ E else n.div2 ∈ D}
  let rel : ℕ × ℕ → Prop := fun z =>
    if z.1.bodd then
      if z.2.bodd then rB (z.1.div2, z.2.div2) else False
    else if z.2.bodd then True else rA (z.1.div2, z.2.div2)
  have hpool : ComputablePred (fun n => n ∈ pool) := by
    apply ComputablePred.computable_iff.mpr
    refine ⟨fun n : ℕ => cond n.bodd (decide (n.div2 ∈ E)) (decide (n.div2 ∈ D)),
      Primrec.nat_bodd.to_comp.cond (hE.decide.comp Primrec.nat_div2.to_comp)
        (hD.decide.comp Primrec.nat_div2.to_comp), ?_⟩
    funext n
    apply propext
    cases hb : n.bodd <;> simp [pool, hb]
  have hrel : ComputablePred rel := by
    let v := fun z : ℕ × ℕ => (z.1.div2, z.2.div2)
    have hv : Computable v := (Primrec.nat_div2.to_comp.comp Computable.fst).pair
      (Primrec.nat_div2.to_comp.comp Computable.snd)
    have hfst := Primrec.nat_bodd.to_comp.comp (Computable.fst (α := ℕ) (β := ℕ))
    have hsnd := Primrec.nat_bodd.to_comp.comp (Computable.snd (α := ℕ) (β := ℕ))
    apply ComputablePred.computable_iff.mpr
    refine ⟨fun z : ℕ × ℕ => cond z.1.bodd
      (cond z.2.bodd (decide (rB (v z))) false) (cond z.2.bodd true (decide (rA (v z)))),
      hfst.cond (hsnd.cond (hrB.decide.comp hv) (Computable.const false))
        (hsnd.cond (Computable.const true) (hrA.decide.comp hv)), ?_⟩
    funext z
    apply propext
    cases hl : z.1.bodd <;> cases hr : z.2.bodd <;> simp [rel, v, hl, hr]
  let code : A ⊕ B → ℕ := Sum.elim (fun a => Nat.bit false (eA a).val)
    (fun b => Nat.bit true (eB b).val)
  have hcode (s : A ⊕ B) : code s ∈ pool := by
    rcases s with a | b
    · simpa [pool, code, Nat.bodd_bit, Nat.div2_bit] using (eA a).property
    · simpa [pool, code, Nat.bodd_bit, Nat.div2_bit] using (eB b).property
  let pack : A ⊕ B → pool := fun s => ⟨code s, hcode s⟩
  have hinj : Function.Injective pack := by
    intro s t he
    have eq : code s = code t := congrArg Subtype.val he
    rcases s with a | b <;> rcases t with a' | b'
    · apply congrArg Sum.inl
      apply eA.injective
      apply Subtype.ext
      simpa [code, Nat.div2_bit] using congrArg Nat.div2 eq
    · simpa [code, Nat.bodd_bit] using congrArg Nat.bodd eq
    · simpa [code, Nat.bodd_bit] using congrArg Nat.bodd eq
    · apply congrArg Sum.inr
      apply eB.injective
      apply Subtype.ext
      simpa [code, Nat.div2_bit] using congrArg Nat.div2 eq
  have hsurj : Function.Surjective pack := by
    rintro ⟨n, hn⟩
    cases hb : n.bodd with
    | false =>
      have hn' : n.div2 ∈ D := by simpa [pool, hb] using hn
      refine ⟨Sum.inl (eA.symm ⟨n.div2, hn'⟩), Subtype.ext ?_⟩
      simpa [pack, code, hb] using Nat.bit_bodd_div2 n
    | true =>
      have hn' : n.div2 ∈ E := by simpa [pool, hb] using hn
      refine ⟨Sum.inr (eB.symm ⟨n.div2, hn'⟩), Subtype.ext ?_⟩
      simpa [pack, code, hb] using Nat.bit_bodd_div2 n
  have law (s t : A ⊕ B) :
      LexLess (u.symm s).val (u.symm t).val ↔ rel (code s, code t) := by
    rcases s with a | b <;> rcases t with a' | b'
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using hEA a a'
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using sep _ a.property _ b'.property
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using lex_asymm₃ (sep _ a'.property _ b.property)
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using hEB b b'
  refine ⟨pool, rel, hpool, hrel, u.trans (Equiv.ofBijective pack ⟨hinj, hsurj⟩), ?_⟩
  intro p q
  change LexLess p.val q.val ↔ rel (code (u p), code (u q))
  simpa using law (u p) (u q)

/-- When every point with a smaller predecessor occurs in the presentation,
the complement consists of at most its left endpoint. -/
theorem assembleCopy {S : Set (ℕ → Bool)} {D : Set ℕ} {r : ℕ × ℕ → Prop}
    (hD : ComputablePred (fun n => n ∈ D)) (hr : ComputablePred r) (F : D → S)
    (hord : ∀ a b : D, r (a.val, b.val) ↔ LexLess (F a).val (F b).val)
    (hinj : Function.Injective F)
    (hF : ∀ x : S, (∃ z : S, LexLess z.val x.val) ↔ ∃ d, F d = x) :
    ∃ (E : Set ℕ) (s : ℕ × ℕ → Prop), ComputablePred (fun n => n ∈ E) ∧
      ComputablePred s ∧ ∃ e : S ≃ E, ∀ p q, LexLess p.val q.val ↔ s ((e p).val, (e q).val) := by
  classical
  let f : D → (ℕ → Bool) := fun d => (F d).val
  let Y := Set.range f
  have hY : Y ⊆ S := by
    rintro _ ⟨d, rfl⟩
    exact (F d).property
  have he : Function.Injective f := fun _ _ h => hinj (Subtype.ext h)
  let e : D ≃ Y := Equiv.ofInjective f he
  have hh (a b : ℕ → Bool) : LexLess a b ↔ toLex a < toLex b := by
    change (∃ n, (∀ i < n, a i = b i) ∧ a n = false ∧ b n = true) ↔
      ∃ n, (∀ i < n, a i = b i) ∧ a n < b n
    simp only [Bool.lt_iff]
  have least {x y : ℕ → Bool} (hx : x ∈ S \ Y) (hy : y ∈ S) :
      toLex x ≤ toLex y := by
    apply le_of_not_gt
    intro hyx
    obtain ⟨d, hd⟩ := (hF ⟨x, hx.1⟩).mp ⟨⟨y, hy⟩, (hh y x).mpr hyx⟩
    exact hx.2 ⟨d, congrArg Subtype.val hd⟩
  have small : (S \ Y).Subsingleton := by
    intro x hx y hy
    exact toLex.injective (le_antisymm (least hx hy.1) (least hy hx.1))
  have sep : ∀ x ∈ S \ Y, ∀ y ∈ Y, LexLess x y := by
    intro x hx y hy
    apply (hh x y).mpr
    apply lt_of_le_of_ne (least hx (hY hy))
    exact fun h => hx.2 (toLex.injective h ▸ hy)
  have cover : (S \ Y) ∪ Y = S := sdiff_union_of_subset hY
  rw [← cover]
  apply finite_concat (S \ Y) Y sep (small_copy _ small)
  refine ⟨D, r, hD, hr, e.symm, ?_⟩
  intro p q
  obtain ⟨a, rfl⟩ := e.surjective p
  obtain ⟨b, rfl⟩ := e.surjective q
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact (hord a b).symm

end OMA.S_mo_161434.Greedy

open Set OMA.S_mo_161434 OMA.S_mo_161434.CutModel
namespace Greedy

/-- Every convex suborder of the isolated paths omitting one plus reverse omega
has a computable presentation. Both conditions refer only to the suborder. -/
theorem convexArmCopy {T : Set (List Bool)} (hT : IsPAC T) (hn : ∃p, IsPath T p)
    (S : Set (ℕ → Bool)) (iso : ∀ q∈S, IsIsolatedPath T q)
    (conv : ∀ x∈S, ∀ y∈S, ∀ r, IsIsolatedPath T r → LexLess x r → LexLess r y → r∈S)
    (hOmit : ¬ (∃ a : S, ∃ f : ℕ → S, (∀ n, LexLess a.val (f n).val) ∧
      ∀ n, LexLess (f (n+1)).val (f n).val)) :
    ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop),
      ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ e : S ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val, (e q).val) := by
  obtain ⟨D, hd, spec⟩ := cutDomain hT hn S
  obtain ⟨F, ord, inj, image⟩ := cutCoding hT S iso conv hOmit D spec
  exact OMA.S_mo_161434.Greedy.assembleCopy hd splitLT_comp F ord inj image

end Greedy

open Set OMA.S_mo_161434
namespace Greedy

/-- A one-sided arm is convex among the isolated paths. -/
theorem armConvex (T : Set (List Bool)) (p : ℕ → Bool) (m : ℕ) (b : Bool) :
    let S := {q | IsIsolatedPath T q ∧ (∀ i < m, q i = p i) ∧
      (if b then LexLess p q else LexLess q p)}
    ∀ x ∈ S, ∀ y ∈ S, ∀ r, IsIsolatedPath T r → LexLess x r → LexLess r y → r ∈ S := by
  intro S x hx y hy r hr hxr hry
  obtain ⟨n, same, xn, rn⟩ := hxr
  have hmn : m ≤ n := by
    by_contra! hnm
    have hyr : LexLess y r := ⟨n, fun i hi =>
      (hy.2.1 i (hi.trans hnm)).trans ((hx.2.1 i (hi.trans hnm)).symm.trans (same i hi)),
      (hy.2.1 n hnm).trans ((hx.2.1 n hnm).symm.trans xn), rn⟩
    exact (CutModel.lex_iff_order.mp hry).asymm (CutModel.lex_iff_order.mp hyr)
  refine ⟨hr, fun i hi => (same i (hi.trans_le hmn)).symm.trans (hx.2.1 i hi), ?_⟩
  have hxr' := CutModel.lex_iff_order.mp (show LexLess x r from ⟨n, same, xn, rn⟩)
  cases b with
  | false =>
    exact CutModel.lex_iff_order.mpr
      ((CutModel.lex_iff_order.mp hry).trans (CutModel.lex_iff_order.mp hy.2.2))
  | true =>
    exact CutModel.lex_iff_order.mpr ((CutModel.lex_iff_order.mp hx.2.2).trans hxr')

end Greedy

open OMA.S_mo_161434

namespace Greedy

open Set OMA.S_mo_161434 OMA.S_mo_161434.CutModel

/-- A convex set without a computable copy has a proper convex suborder
without a computable copy, leaving a descending sequence on one side.
The dividing point can be chosen in the original set. -/
theorem splitBadConvex {T : Set (List Bool)} (hT : IsPAC T) (hn : ∃ p, IsPath T p) :
    let G := fun A : Set (ℕ → Bool) =>
      ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop), ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
        ∃ e : A ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val,(e q).val)
    let Bad := fun A : Set (ℕ → Bool) =>
      (∀ q ∈ A, IsIsolatedPath T q) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ r, IsIsolatedPath T r → LexLess x r → LexLess r y → r ∈ A) ∧ ¬ G A
    ∀ S, Bad S → ∃ V, Bad V ∧ V ⊆ S ∧ ∃ f : ℕ → (ℕ → Bool),
      (∀ n, f n ∈ S) ∧ (∀ n, LexLess (f (n+1)) (f n)) ∧
      ((∀ n, ∀ x ∈ V, LexLess (f n) x) ∨ (∀ n, ∀ x ∈ V, LexLess x (f n))) := by
  classical
  intro G Bad S hS
  obtain ⟨iso, convex, fail⟩ := hS
  let D (x : ℕ → Bool) := ∃ f : ℕ → (ℕ → Bool), (∀ n, f n ∈ S) ∧
    (∀ n, LexLess (f (n+1)) (f n)) ∧ (∀ n, LexLess (f n) x)
  have trans {a b c : ℕ → Bool} (h : LexLess a b) (k : LexLess b c) : LexLess a c :=
    lex_iff_order.mpr ((lex_iff_order.mp h).trans (lex_iff_order.mp k))
  have up {x y} (h : D x) (k : LexLess x y) : D y := by
    obtain ⟨f, mem, desc, low⟩ := h
    exact ⟨f, mem, desc, fun n => trans (low n) k⟩
  let A := {x ∈ S | ¬ D x}
  let B := {x ∈ S | D x}
  have ha : G A := by
    refine convexArmCopy hT hn A (fun q h => iso q h.1) ?_ ?_
    · intro x hx y hy r hr l u
      exact ⟨convex x hx.1 y hy.1 r hr l u, fun h => hy.2 (up h u)⟩
    · rintro ⟨a, f, _, desc⟩
      apply (f 0).property.2
      have lt (n : ℕ) : LexLess (f (n+1)).val (f 0).val := by
        induction n with
        | zero => exact desc 0
        | succ n ih => exact trans (desc (n+1)) ih
      exact ⟨fun n => (f (n+1)).val, fun n => (f (n+1)).property.1, fun n => desc (n+1), lt⟩
  have hb : ¬ G B := by
    intro h
    have sep : ∀ x ∈ A, ∀ y ∈ B, LexLess x y := by
      intro x hx y hy
      rcases lt_trichotomy (toLex x) (toLex y) with hxy | eq | hyx
      · exact lex_iff_order.mpr hxy
      · have hxy : x = y := congrArg ofLex eq
        exact (hx.2 (hxy.symm ▸ hy.2)).elim
      · exact (hx.2 (up hy.2 (lex_iff_order.mpr hyx))).elim
    have hab : A ∪ B = S := by
      ext x
      by_cases hd : D x <;> simp [A, B, hd]
    apply fail
    rw [← hab]
    exact OMA.S_mo_161434.Greedy.finite_concat A B sep ha h
  have anchor : ∃ a : B, ∃ f : ℕ → B, (∀ n, LexLess a.val (f n).val) ∧
      ∀ n, LexLess (f (n+1)).val (f n).val := by
    by_contra h
    apply hb
    refine convexArmCopy hT hn B (fun q h => iso q h.1) ?_ h
    intro x hx y hy r hr l u
    exact ⟨convex x hx.1 y hy.1 r hr l u, up hx.2 l⟩
  obtain ⟨a, f, high, desc⟩ := anchor
  obtain ⟨g, memg, descg, low⟩ := a.property.2
  let L := {x ∈ S | ¬ LexLess a.val x}
  let R := {x ∈ S | LexLess a.val x}
  have sep : ∀ x ∈ L, ∀ y ∈ R, LexLess x y := by
    intro x hx y hy
    exact lex_iff_order.mpr ((le_of_not_gt (fun h => hx.2 (lex_iff_order.mpr h))).trans_lt
      (lex_iff_order.mp hy.2))
  by_cases hL : G L
  · have hR : ¬ G R := by
      intro hR
      have heq : L ∪ R = S := by
        ext x
        by_cases h : LexLess a.val x <;> simp [L, R, h]
      apply fail
      rw [← heq]
      exact OMA.S_mo_161434.Greedy.finite_concat L R sep hL hR
    refine ⟨R, ⟨fun q h => iso q h.1, ?_, hR⟩, fun _ h => h.1, g, memg, descg,
      Or.inl (fun n _ h => trans (low n) h.2)⟩
    intro x hx y hy r hr l u
    exact ⟨convex x hx.1 y hy.1 r hr l u, trans hx.2 l⟩
  · refine ⟨L, ⟨fun q h => iso q h.1, ?_, hL⟩, fun _ h => h.1, fun n => (f n).val,
      fun n => (f n).property.1, desc, Or.inr ?_⟩
    · intro x hx y hy r hr l u
      exact ⟨convex x hx.1 y hy.1 r hr l u, fun h => hy.2 (trans h u)⟩
    · exact fun n x hx => sep x hx _ ⟨(f n).property.1, high n⟩

end Greedy

namespace Greedy

/-- From a nested sequence of bad pieces, retain discarded descending chains on
one side. Their relative order is either that of the naturals or its reverse. -/
theorem ordered_descending_blocks {α : Type*} (Bad : Set α → Prop) (r : α → α → Prop)
    {U : Set α} (hU : Bad U)
    (step : ∀ S, Bad S → ∃ T, Bad T ∧ T ⊆ S ∧ ∃ f : ℕ → α,
      (∀ n, f n ∈ S) ∧ (∀ n, r (f (n+1)) (f n)) ∧
      ((∀ n, ∀ x ∈ T, r (f n) x) ∨ (∀ n, ∀ x ∈ T, r x (f n)))) :
    ∃ z : ℕ → ℕ → α, (∀ i n, z i n ∈ U) ∧ (∀ i n, r (z i (n+1)) (z i n)) ∧
      ((∀ i j, i < j → ∀ n m, r (z i n) (z j m)) ∨
       (∀ i j, i < j → ∀ n m, r (z j m) (z i n))) := by
  classical
  let B := {S : Set α // Bad S}
  let next (S : B) : B :=
    ⟨(step S.val S.property).choose, (step S.val S.property).choose_spec.1⟩
  let S (i : ℕ) : B := Nat.rec (⟨U, hU⟩ : B) (fun _ => next) i
  have nest : Antitone (fun i => (S i).val) := by
    apply antitone_nat_of_succ_le
    intro i
    exact (step (S i).val (S i).property).choose_spec.2.1
  have discard (i : ℕ) : ∃ f : ℕ → α, (∀ n, f n ∈ (S i).val) ∧
      (∀ n, r (f (n+1)) (f n)) ∧
      ((∀ n, ∀ x ∈ (S (i+1)).val, r (f n) x) ∨
       (∀ n, ∀ x ∈ (S (i+1)).val, r x (f n))) :=
    (step (S i).val (S i).property).choose_spec.2.2
  choose f hmem hdesc hside using discard
  have later {i j : ℕ} (h : i < j) (m : ℕ) : f j m ∈ (S (i+1)).val :=
    nest (Nat.succ_le_of_lt h) (hmem j m)
  have inside (i n : ℕ) : f i n ∈ U := nest (Nat.zero_le i) (hmem i n)
  let P (i : ℕ) := ∀ n, ∀ x ∈ (S (i+1)).val, r (f i n) x
  by_cases often : ∀ k : ℕ, ∃ i, k ≤ i ∧ P i
  · choose g hge hg using often
    let a (i : ℕ) : ℕ := Nat.rec (g 0) (fun _ j => g (j+1)) i
    have ha : StrictMono a := strictMono_nat_of_lt_succ fun i => hge (a i + 1)
    have hp (i : ℕ) : P (a i) := by
      cases i with
      | zero => exact hg 0
      | succ i => exact hg (a i + 1)
    exact ⟨fun i => f (a i), fun i => inside (a i), fun i => hdesc (a i),
      Or.inl fun i j hij n m => hp i n _ (later (ha hij) m)⟩
  · push Not at often
    obtain ⟨k, hk⟩ := often
    exact ⟨fun i => f (k+i), fun i => inside (k+i), fun i => hdesc (k+i),
      Or.inr fun i j hij n m =>
        ((hside (k+i)).resolve_left (hk _ (Nat.le_add_right k i))) n _
          (later (Nat.add_lt_add_left hij k) m)⟩

end Greedy

namespace Greedy

open Set OMA.S_mo_161434

/-- Any convex suborder of the isolated paths without a computable copy
contains an omega-sum or reverse-omega-sum of copies of reverse omega.
There is no uniformity assumption on the presentations of its subintervals. -/
theorem repeatedBlocksOfNoCopy {T : Set (List Bool)} (hT : IsPAC T)
    (U : Set (ℕ → Bool)) (iso : ∀ q ∈ U, IsIsolatedPath T q)
    (conv : ∀ x ∈ U, ∀ y ∈ U, ∀ r, IsIsolatedPath T r → LexLess x r → LexLess r y → r ∈ U)
    (noCopy : ¬ ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop),
      ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ e : U ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val,(e q).val)) :
    ∃ z : ℕ → ℕ → (ℕ → Bool), (∀ i n, z i n ∈ U) ∧
      (∀ i n, LexLess (z i (n+1)) (z i n)) ∧
      ((∀ i j, i < j → ∀ n m, LexLess (z i n) (z j m)) ∨
       (∀ i j, i < j → ∀ n m, LexLess (z j m) (z i n))) := by
  classical
  have hn : ∃ p, IsPath T p := by
    by_contra h
    apply noCopy
    apply OMA.S_mo_161434.Greedy.small_copy
    exact fun a ha _ _ => (h ⟨a, (iso a ha).1⟩).elim
  exact ordered_descending_blocks _ LexLess (U := U) ⟨iso, conv, noCopy⟩ (splitBadConvex hT hn)

end Greedy

private theorem certifiedArmCopy : OMA.R_mo_161434_R3.H1 := by
  intro T hT p _hp m b S hOmit
  by_contra noCopy
  obtain ⟨z, mem, desc, order⟩ := Greedy.repeatedBlocksOfNoCopy hT S
    (fun _ h => h.1) (Greedy.armConvex T p m b) noCopy
  apply hOmit
  rcases order with inc | dec
  · exact ⟨⟨z 0 0, mem 0 0⟩, fun n => ⟨z 1 n, mem 1 n⟩, fun n => inc 0 1 (by decide) 0 n, desc 1⟩
  · exact ⟨⟨z 1 0, mem 1 0⟩, fun n => ⟨z 0 n, mem 0 n⟩, fun n => dec 0 1 (by decide) n 0, desc 0⟩

open Set OMA.S_mo_161434
namespace Greedy

/-- The lower boundary of a nonempty family of paths belongs to its closure.
Every finite prefix of the boundary occurs in the family. -/
theorem lowerBoundary {S : Set (ℕ → Bool)} (hne : S.Nonempty) :
    ∃ p : ℕ → Bool, (∀ q ∈ S, ¬ LexLess q p) ∧
      ∀ n : ℕ, ∃ q ∈ S, ∀ i < n, q i = p i := by
  classical
  let available (n : ℕ) (a z : S) := (∀ i < n, z.val i = a.val i) ∧ z.val n = false
  let next (n : ℕ) (a : S) : S := if h : ∃ z, available n a z then h.choose else a
  have stable (n : ℕ) (a : S) (i : ℕ) (hi : i < n) : (next n a).val i = a.val i := by
    unfold next
    split
    next h => exact h.choose_spec.1 i hi
    next => rfl
  have goLeft (n : ℕ) (a z : S) (ok : available n a z) : (next n a).val n = false := by
    have h : ∃ t, available n a t := ⟨z, ok⟩
    simpa only [next, dif_pos h] using h.choose_spec.2
  let a : ℕ → S := Nat.rec (⟨hne.choose, hne.choose_spec⟩ : S) next
  let p (i : ℕ) := (a (i+1)).val i
  have shadow (i n : ℕ) (hi : i < n) : (a n).val i = p i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
      · exact (stable n (a n) i h).trans (ih h)
      · subst i
        rfl
  refine ⟨p, ?_, fun n => ⟨(a n).val, (a n).property, fun i hi => shadow i n hi⟩⟩
  intro q hq
  rintro ⟨n, same, qbit, pbit⟩
  have hx : available n (a n) ⟨q, hq⟩ :=
    ⟨fun i hi => (same i hi).trans (shadow i n hi).symm, qbit⟩
  have hf : p n = false := goLeft n (a n) ⟨q, hq⟩ hx
  simp [hf] at pbit

/-- A nonempty final segment with no least point is exactly the isolated
paths strictly above a computable path. -/
theorem finalSegmentBoundary {T : Set (List Bool)} (hT : IsPAC T)
    (S : Set (ℕ → Bool)) (hne : S.Nonempty)
    (iso : ∀ q ∈ S, IsIsolatedPath T q)
    (upper : ∀ q ∈ S, ∀ r, IsIsolatedPath T r → LexLess q r → r ∈ S)
    (noLeast : ∀ q ∈ S, ∃ t ∈ S, LexLess t q) :
    ∃ p : ℕ → Bool, IsPath T p ∧ Computable p ∧ S = {q | IsIsolatedPath T q ∧ LexLess p q} := by
  obtain ⟨p, lower, shadow⟩ := lowerBoundary hne
  have hp : IsPath T p := by
    intro n
    obtain ⟨q, hq, same⟩ := shadow n
    have he : List.ofFn (fun i : Fin n => q i) = List.ofFn (fun i : Fin n => p i) := by
      congr 1
      funext i
      exact same i i.isLt
    rw [← he]
    exact (iso q hq).1 n
  refine ⟨p, hp, hT.2.2.2 _ hp, Set.ext fun r => ⟨?_, ?_⟩⟩
  · intro hr
    obtain ⟨t, ht, htr⟩ := noLeast _ hr
    have hpt : toLex p ≤ toLex t := le_of_not_gt (fun h => lower _ ht (CutModel.lex_iff_order.mpr h))
    exact ⟨iso _ hr, CutModel.lex_iff_order.mpr (hpt.trans_lt (CutModel.lex_iff_order.mp htr))⟩
  · rintro ⟨hr, n, same, pn, rn⟩
    obtain ⟨t, ht, shadow'⟩ := shadow (n+1)
    exact upper t ht r hr ⟨n, fun i hi => (shadow' i (hi.trans (Nat.lt_succ_self n))).trans (same i hi),
      (shadow' n (Nat.lt_succ_self n)).trans pn, rn⟩

/-- A nonempty final segment without a least element and with
well-founded strict principal final segments has a computable presentation. -/
theorem finalSegmentCopy
    {T : Set (List Bool)} (hT : IsPAC T) (S : Set (ℕ → Bool)) (hne : S.Nonempty)
    (iso : ∀ q ∈ S, IsIsolatedPath T q)
    (upper : ∀ q ∈ S, ∀ r, IsIsolatedPath T r → LexLess q r → r ∈ S)
    (noLeast : ∀ q ∈ S, ∃ t ∈ S, LexLess t q)
    (tails : ∀ a : S, WellFounded (fun q r : {t : S // LexLess a.val t.val} =>
      LexLess q.val.val r.val.val)) :
    ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop), ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ e : S ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val, (e q).val) := by
  obtain ⟨p, hp, _, heq⟩ := finalSegmentBoundary hT S hne iso upper noLeast
  have hOmit : ¬ (∃ a : S, ∃ f : ℕ → S, (∀ n, LexLess a.val (f n).val) ∧
      ∀ n, LexLess (f (n+1)).val (f n).val) := by
    rintro ⟨a, f, ha, desc⟩
    exact (wellFounded_iff_isEmpty_descending_chain.mp (tails a)).false
      ⟨fun n => ⟨f n, ha n⟩, desc⟩
  let A := {q | IsIsolatedPath T q ∧ (∀ i < 0, q i = p i) ∧
    (if true then LexLess p q else LexLess q p)}
  have hSA : S = A := by simpa [A] using heq
  rw [hSA] at hOmit ⊢
  exact certifiedArmCopy T hT p hp 0 true hOmit

end Greedy

theorem OMA.solution : OMA.R_mo_161434_R3.H1 := certifiedArmCopy
