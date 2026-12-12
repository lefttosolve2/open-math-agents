import OMAReductions.R_mo_161434_R2
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Max
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.WithBot
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Constructions

-- Credit: @shalunov
-- Source: https://mathoverflow.net/questions/161434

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

/-- The first difference of two paths is a split separating their associated cuts. -/
theorem path_split_separate {T : Set (List Bool)} {p q : ℕ → Bool}
    (hp : IsPath T p) (hq : IsPath T q) (hlt : LexLess p q) :
    ∃ s : splitDomain T, ¬leftOfPath p s.val ∧ leftOfPath q s.val := by
  obtain ⟨n,he,hp0,hq1⟩ := hlt
  let w := List.ofFn (fun i : Fin n => p i.val)
  have wq : List.ofFn (fun i : Fin n => q i.val) = w := by
    change List.ofFn _ = List.ofFn _
    congr 1
    funext i
    exact (he _ i.isLt).symm
  have hleft : w ++ [false] ∈ T := by
    simpa only [List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last, hp0, w] using hp (n+1)
  have hright : w ++ [true] ∈ T := by
    simpa only [List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last, hq1, wq] using hq (n+1)
  let s : splitDomain T := ⟨Encodable.encode w, by simpa [splitDomain] using And.intro hleft hright⟩
  have hw : word s.val = w := by simp [s, word]
  have hlen : w.length = n := List.length_ofFn
  have he0 : ∀ i < n, p i = threshold w i := by
    intro i hi
    rw [threshold_before w (by simpa [hlen] using hi)]
    simp [w]
  have hl : LexLess p (threshold w) :=
    ⟨n,he0,hp0,hlen ▸ threshold_at w⟩
  refine ⟨s,fun h => h (by simpa [hw] using hl), ?_⟩
  change ¬ LexLess q (threshold (word s.val))
  rw [hw]
  apply fun h => lt_irrefl _ (lex_iff_order.mp ((below_congr w ?_).mp h))
  intro i hi
  rcases (show i ≤ n from hlen ▸ hi).lt_or_eq with hlt | rfl
  · exact (he i hlt).symm.trans (he0 i hlt)
  · exact hq1.trans (hlen ▸ threshold_at w).symm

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

namespace OMA.S_mo_161434.CutModel
open Set

/-- A path records its side of each split, and every initial segment of the split
order gives exactly one path. A computable path decides its side at a split by
inspecting the finite word ending at the splitting coordinate. -/
theorem splitModel : OMA.R_mo_161434_R2.H1 := by
  classical
  intro T hT hnon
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
  let cut (p : P) : {C : Set I // IsLowerSet C} :=
    ⟨{s | p ∈ U s}, fun _ _ h hs => (hmem _ p).mpr (le_trans h ((hmem _ p).mp hs))⟩
  have surj : Function.Surjective cut := by
    intro C
    obtain ⟨p,hp⟩ := realizePathCuts hnon U hclosed hup hne hprop hsep C.property
    exact ⟨p, Subtype.ext (Set.ext hp)⟩
  have inc {p q : P} (hpq : toLex p.val ≤ toLex q.val) : (cut p).val ⊆ (cut q).val :=
    fun s hs => (hmem s q).mpr (((hmem s p).mp hs).trans hpq)
  have strict {p q : P} (hpq : LexLess p.val q.val) : (cut p).val ⊂ (cut q).val := by
    obtain ⟨s,hs,ht⟩ := path_split_separate p.property q.property hpq
    exact ⟨inc (lex_iff_order.mp hpq).le, fun h => hs (h ht)⟩
  have inj : Function.Injective cut := by
    intro p q h
    rcases lt_trichotomy (toLex p.val) (toLex q.val) with hl | he | hg
    · exact False.elim ((strict (lex_iff_order.mpr hl)).ne (congrArg Subtype.val h))
    · exact Subtype.ext (congrArg ofLex he)
    · exact False.elim ((strict (lex_iff_order.mpr hg)).ne (congrArg Subtype.val h.symm))
  refine ⟨I,inst,splitLT,splitDomain_comp hT,splitLT_comp,hlt,?_,
    Equiv.ofBijective cut ⟨inj,surj⟩,?_⟩
  · intro C hc
    obtain ⟨p,he⟩ := surj ⟨C,hc⟩
    refine ⟨{n | leftOfPath p.val n}, leftOfPath_comp (hT.2.2.2 _ p.property), ?_⟩
    exact fun s => (Set.ext_iff.mp (congrArg Subtype.val he) s).symm
  · intro p q
    change LexLess p.val q.val ↔ (cut p).val ⊂ (cut q).val
    exact ⟨strict, fun h => lex_iff_order.mpr (lt_of_not_ge (fun hle => h.2 (inc hle)))⟩

end OMA.S_mo_161434.CutModel

theorem OMA.solution : OMA.R_mo_161434_R2.H1 := OMA.S_mo_161434.CutModel.splitModel
