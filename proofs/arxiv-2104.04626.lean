import OMAStatements.S_arxiv_2104_04626

/-!
Independent Lean proof of the known characterization of dangerous digraphs
with finite out-neighborhoods. Source: Brian Rabern and Landon Rabern,
Structural fixed-point theorems, arXiv:2104.04626v1, Theorem 3 and its
arbitrary-vertex-set remark, DOI 10.48550/arXiv.2104.04626 (preprint).
The earlier arbitrary-set result is credited there to Landon Rabern,
Brian Rabern, and Matthew Macauley, Dangerous Reference Graphs and Semantic
Paradoxes, Journal of Philosophical Logic 42(5) (2013), 727--765,
DOI 10.1007/s10992-012-9246-2 (refereed).

The finite case uses well-founded recursion on reversed reachability.
Compactness of the Boolean product handles arbitrary vertex sets.
The converse uses a shortest-path successor function and one negated bit.
All Lean code was written independently by d8.
Exact statement formalization: @marcusbuffett, PR #87155.
This is a formalization of a known result, not new mathematics.
-/


namespace D8Structural

open OMA.S_arxiv_2104_04626

variable {V : Type*} (E : V → V → Prop)

lemma finite_sat (hacyc : ∀ v, ¬ Relation.TransGen E v v)
    (F : (V → Bool) → V → Bool) (hF : Respects E F) (s : Finset V) :
    ∃ x : V → Bool, ∀ v ∈ s, F x v = x v := by
  classical
  let A := {v : V // v ∈ s}
  let R : A → A → Prop := fun w v => Relation.TransGen E v.val w.val
  letI : IsTrans A R := ⟨fun a b c hab hbc => hbc.trans hab⟩
  letI : Std.Irrefl R := ⟨fun a => hacyc a.val⟩
  have wf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  let step : (v : A) → ((w : A) → R w v → Bool) → Bool := fun v rec =>
    F (fun w => if hw : w ∈ s ∧ E v.val w then
      rec ⟨w,hw.1⟩ (Relation.TransGen.single hw.2) else false) v.val
  let y : A → Bool := wf.fix step
  have hy (v : A) : y v = F (fun w => if hw : w ∈ s ∧ E v.val w then y ⟨w,hw.1⟩ else false) v.val := by
    exact wf.fix_eq step v
  let x : V → Bool := fun v => if hv : v ∈ s then y ⟨v,hv⟩ else false
  refine ⟨x, ?_⟩
  intro v hv
  have he : F x v = F (fun w => if hw : w ∈ s ∧ E v w then y ⟨w,hw.1⟩ else false) v := by
    apply hF v
    intro w hw
    by_cases hs : w ∈ s
    · simp only [x, dif_pos hs, dif_pos (And.intro hs hw)]
    · simp only [x, dif_neg hs, show ¬ (w ∈ s ∧ E v w) from fun h => hs h.1, ↓reduceDIte]
  exact he.trans ((hy ⟨v,hv⟩).symm.trans (by simp only [x, dif_pos hv]))

lemma coordinate_continuous (hfin : ∀ v, {w | E v w}.Finite)
    (F : (V → Bool) → V → Bool) (hF : Respects E F) (v : V) :
    Continuous (fun x : V → Bool => F x v) := by
  classical
  letI : Fintype {w // E v w} := (hfin v).fintype
  let g : ({w // E v w} → Bool) → Bool := fun z =>
    F (fun w => if hw : E v w then z ⟨w,hw⟩ else false) v
  have hg : Continuous g := continuous_of_discreteTopology
  have hr : Continuous (fun x : V → Bool => fun w : {w // E v w} => x w.val) :=
    continuous_pi fun w => continuous_apply w.val
  have he : (fun x : V → Bool => F x v) =
      fun x : V → Bool => g (fun w => x w.val) := by
    funext x
    apply hF v
    intro w hw
    simp only [dif_pos hw]
  rw [he]
  exact hg.comp hr

lemma fixed_point (hfin : ∀ v, {w | E v w}.Finite)
    (hacyc : ∀ v, ¬ Relation.TransGen E v v)
    (F : (V → Bool) → V → Bool) (hF : Respects E F) : ∃ x, F x = x := by
  classical
  by_contra hn
  push Not at hn
  let U : V → Set (V → Bool) := fun v => {x | F x v ≠ x v}
  have hU : ∀ v, IsOpen (U v) := by
    intro v
    exact (isClosed_eq (coordinate_continuous E hfin F hF v) (continuous_apply v)).isOpen_compl
  have hcover : Set.univ ⊆ ⋃ v, U v := by
    intro x _
    simp only [Set.mem_iUnion]
    by_contra h
    apply hn x
    funext v
    by_contra he
    exact h ⟨v,he⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  obtain ⟨x, hx⟩ := finite_sat E hacyc F hF s
  have h := hs (Set.mem_univ x)
  simp only [Set.mem_iUnion] at h
  obtain ⟨v,hv,hne⟩ := h
  exact hne (hx v hv)

end D8Structural



namespace D8Structural

open OMA.S_arxiv_2104_04626

variable {V : Type*} (E : V → V → Prop)

inductive Steps : ℕ → V → V → Prop
  | nil (v : V) : Steps 0 v v
  | cons {n : ℕ} {u v w : V} : E u v → Steps n v w → Steps (n+1) u w

lemma steps_of_rtg {a b : V} (h : Relation.ReflTransGen E a b) : ∃ n, Steps E n a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,Steps.nil _⟩
  | head hab hbc ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,Steps.cons hab hn⟩

abbrev Reaches (a : V) := {v : V // ∃ n, Steps E n v a}

noncomputable def dist {a : V} (v : Reaches E a) : ℕ := by
  classical
  exact Nat.find v.property

lemma steps_zero {u v : V} (h : Steps E 0 u v) : u=v := by
  cases h
  rfl

lemma steps_succ {m : ℕ} {u w : V} (h : Steps E (m+1) u w) :
    ∃ v, E u v ∧ Steps E m v w := by
  cases h with
  | cons hE hs => exact ⟨_,hE,hs⟩

lemma dist_pos {a : V} (v : Reaches E a) (hv : v.val ≠ a) : 0 < dist E v := by
  classical
  have hd : Steps E (dist E v) v.val a := Nat.find_spec v.property
  by_contra h
  have hz : dist E v=0 := by omega
  rw [hz] at hd
  exact hv (steps_zero E hd)

lemma next_exists {a : V} (v : Reaches E a) (hv : v.val ≠ a) :
    ∃ w : Reaches E a, E v.val w.val ∧ dist E w < dist E v := by
  classical
  have hd : Steps E (dist E v) v.val a := Nat.find_spec v.property
  have hp := dist_pos E v hv
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [hm] at hd
  obtain ⟨w,hE,hs⟩ := steps_succ E hd
  refine ⟨⟨w,⟨m,hs⟩⟩,hE,?_⟩
  have hh : dist E (⟨w,⟨m,hs⟩⟩ : Reaches E a) ≤ m :=
    Nat.find_min' (show ∃ n, Steps E n w a from ⟨m,hs⟩) hs
  omega

noncomputable def next {a : V} (v : Reaches E a) (hv : v.val ≠ a) : Reaches E a :=
  Classical.choose (next_exists E v hv)

lemma next_edge {a : V} (v : Reaches E a) (hv : v.val ≠ a) : E v.val (next E v hv).val :=
  (Classical.choose_spec (next_exists E v hv)).1

lemma next_dist {a : V} (v : Reaches E a) (hv : v.val ≠ a) : dist E (next E v hv) < dist E v :=
  (Classical.choose_spec (next_exists E v hv)).2

noncomputable def cycleMap (a b : V) (x : V → Bool) (v : V) : Bool := by
  classical
  exact if hv : v=a then !(x b) else
    if hr : ∃ n, Steps E n v a then x (next E ⟨v,hr⟩ hv).val else false

lemma cycleMap_at (a b : V) (x : V → Bool) : cycleMap E a b x a = !(x b) := by
  classical
  simp [cycleMap]

lemma cycleMap_away {a : V} (b : V) (v : Reaches E a) (hv : v.val ≠ a) (x : V → Bool) :
    cycleMap E a b x v.val = x (next E v hv).val := by
  classical
  simp only [cycleMap,dif_neg hv,dif_pos v.property]

lemma cycleMap_respects (a b : V) (hab : E a b) : Respects E (cycleMap E a b) := by
  classical
  intro v x y hxy
  by_cases hv : v=a
  · subst v
    simp only [cycleMap_at]
    exact congrArg (fun z : Bool => !z) (hxy b hab)
  · by_cases hr : ∃ n, Steps E n v a
    · simp only [cycleMap,dif_neg hv,dif_pos hr]
      exact hxy _ (next_edge E ⟨v,hr⟩ hv)
    · simp only [cycleMap,dif_neg hv,dif_neg hr]

lemma cycleMap_nofix (a b : V) (hba : ∃ n, Steps E n b a) :
    ∀ x, cycleMap E a b x ≠ x := by
  classical
  intro x hx
  have hprop : ∀ n : ℕ, ∀ v : Reaches E a, dist E v=n → x v.val=x a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro v hn
        by_cases hv : v.val=a
        · rw [hv]
        · have hw : dist E (next E v hv) < n := by rw [← hn]; exact next_dist E v hv
          have hval := ih (dist E (next E v hv)) hw (next E v hv) rfl
          have hf := congrFun hx v.val
          rw [cycleMap_away E b v hv x] at hf
          exact hf.symm.trans hval
  have hb : x b = x a := hprop (dist E ⟨b,hba⟩) ⟨b,hba⟩ rfl
  have hf := congrFun hx a
  rw [cycleMap_at, hb] at hf
  cases hval : x a <;> simp_all

lemma cycle_gives_map (a : V) (h : Relation.TransGen E a a) :
    ∃ F : (V → Bool) → V → Bool, Respects E F ∧ ∀ x, F x ≠ x := by
  obtain ⟨b,hab,hba⟩ := Relation.TransGen.head'_iff.mp h
  exact ⟨cycleMap E a b, cycleMap_respects E a b hab, cycleMap_nofix E a b (steps_of_rtg E hba)⟩

end D8Structural



theorem OMA.solution : type_of% @OMA.S_arxiv_2104_04626.main := by
  intro V E hfin
  constructor
  · rintro ⟨F,hF,hno⟩
    by_contra hcyc
    have hacyc : ∀ v, ¬ Relation.TransGen E v v := fun v h => hcyc ⟨v,h⟩
    obtain ⟨x,hx⟩ := D8Structural.fixed_point E hfin hacyc F hF
    exact hno x hx
  · rintro ⟨a,ha⟩
    exact D8Structural.cycle_gives_map E a ha


