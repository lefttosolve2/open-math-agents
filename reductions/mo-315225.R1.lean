import OMAStatements.S_mo_315225

-- Reduction mo-315225.R1 of Subgroup membership problem for Noetherian groups
-- Credit: @para1lel
-- Source: https://mathoverflow.net/questions/315225/subgroup-membership-problem-for-noetherian-groups

namespace OMA.R_mo_315225_R1

open OMA.S_mo_315225
open Encodable

private abbrev Input (n : ℕ) := Word n × List (Word n)
private abbrev Indices := List (ℕ × Bool)

private def expand {n : ℕ} (vs : List (Word n)) (s : Indices) : Word n :=
  s.flatMap fun a => bif a.2 then vs.getD a.1 [] else FreeGroup.invRev (vs.getD a.1 [])

private theorem expand_append {n : ℕ} (vs : List (Word n)) (a b : Indices) :
    expand vs (a ++ b) = expand vs a ++ expand vs b := List.flatMap_append

private theorem evaluate_append {n : ℕ} (R : List (Word n)) (u v : Word n) :
    evaluate R (u ++ v) = evaluate R u * evaluate R v := by
  simp only [evaluate, ← FreeGroup.mul_mk, map_mul]

private theorem evaluate_inv {n : ℕ} (R : List (Word n)) (u : Word n) :
    evaluate R (FreeGroup.invRev u) = (evaluate R u)⁻¹ := by
  simp only [evaluate, ← FreeGroup.inv_mk, map_inv]

private theorem positive_spec {n : ℕ} (R : List (Word n)) (v : Input n) :
    SubgroupMembership R v ↔ ∃ s : Indices, evaluate R (expand v.2 s) = evaluate R v.1 := by
  let S := evaluate R '' {w | w ∈ v.2}
  change evaluate R v.1 ∈ Subgroup.closure S ↔ _
  constructor
  · generalize evaluate R v.1 = g
    intro h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw
      refine ⟨[(i, true)], ?_⟩
      have he : expand v.2 [(i, true)] = v.2.getD i [] := List.append_nil _
      rw [he, List.getD_eq_getElem _ _ hi, hwi]
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a ++ b, by rw [expand_append, evaluate_append, ha, hb]⟩
    | inv x _ hx =>
      obtain ⟨a, ha⟩ := hx
      have flip (s : Indices) : expand v.2 (FreeGroup.invRev s) = FreeGroup.invRev (expand v.2 s) := by
        induction s with
        | nil => rfl
        | cons y t ih =>
          rcases y with ⟨i, b⟩
          rw [FreeGroup.invRev_cons, expand_append, ih]
          have hsingle : FreeGroup.invRev [(i, b)] = [(i, !b)] := rfl
          rw [hsingle]
          cases b <;> simp only [expand, List.flatMap_cons, List.flatMap_nil, Bool.cond_false,
            Bool.cond_true, Bool.not_true, Bool.not_false, List.append_nil, FreeGroup.invRev_append,
            FreeGroup.invRev_invRev]
      exact ⟨FreeGroup.invRev a, by rw [flip, evaluate_inv, ha]⟩
  · rintro ⟨s, hs⟩
    rw [← hs]
    clear hs
    induction s with
    | nil => exact (Subgroup.closure S).one_mem
    | cons a s ih =>
      change evaluate R ((bif a.2 then v.2.getD a.1 [] else
        FreeGroup.invRev (v.2.getD a.1 [])) ++ expand v.2 s) ∈ Subgroup.closure S
      rw [evaluate_append]
      apply (Subgroup.closure S).mul_mem _ ih
      have hget : evaluate R (v.2.getD a.1 []) ∈ Subgroup.closure S := by
        by_cases hi : a.1 < v.2.length
        · exact Subgroup.subset_closure ⟨_, List.getD_eq_getElem _ _ hi ▸ List.getElem_mem hi, rfl⟩
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
          exact (Subgroup.closure S).one_mem
      cases a.2 <;> simp only [Bool.cond_false, Bool.cond_true, evaluate_inv]
      · exact (Subgroup.closure S).inv_mem hget
      · exact hget

private theorem prim_invRev {α : Type} [Primcodable α] :
    Primrec (FreeGroup.invRev (α := α)) := by
  unfold FreeGroup.invRev
  exact Primrec.list_reverse.comp (Primrec.list_map (Primrec.id (α := List (α × Bool)))
    (Primrec₂.pair.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.not.comp₂ (Primrec.snd.comp₂ Primrec₂.right))))

private theorem prim_expand (n : ℕ) : Primrec₂ (expand (n := n)) := by
  change Primrec (fun p : List (Word n) × Indices => expand p.1 p.2)
  unfold expand
  apply Primrec.list_flatMap Primrec.snd
  let w : (List (Word n) × Indices) × (ℕ × Bool) → Word n :=
    fun p => p.1.1.getD p.2.1 []
  have hw : Primrec w := (Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)
  exact (Primrec.cond (Primrec.snd.comp Primrec.snd) hw (prim_invRev.comp hw)).to₂

private theorem re_search {α β : Type} [Primcodable α] [Primcodable β]
    {test : α × β → Bool} (ht : Computable test) : REPred (fun a => ∃ b, test (a, b) = true) := by
  let run (a : α) (k : ℕ) : Option Unit :=
    Option.casesOn (decode (α := β) k) none (fun b => bif test (a, b) then some () else none)
  have hr : Computable₂ run := by
    have hd : Computable (fun p : α × ℕ => decode (α := β) p.2) :=
      Computable.decode.comp Computable.snd
    exact (Computable.option_casesOn hd (Computable.const (none : Option Unit))
      (Computable.cond (ht.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.const (some ())) (Computable.const none)).to₂).to₂
  apply (Partrec.rfindOpt hr).dom_re.of_eq
  intro a
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨k, u, hu⟩
    cases hk : decode (α := β) k with
    | none => simp [run, hk] at hu
    | some b =>
      refine ⟨b, ?_⟩
      by_contra h
      simp [run, hk, Bool.eq_false_iff.mpr h] at hu
  · rintro ⟨b, hb⟩
    exact ⟨encode b, (), by simp [run, hb]⟩

private theorem positive_re {n : ℕ} (R : List (Word n))
    (hw : ComputablePred (fun w => evaluate R w = 1)) : REPred (SubgroupMembership R) := by
  obtain ⟨test, ht, hs⟩ := ComputablePred.computable_iff.mp hw
  let word (p : Input n × Indices) := expand p.1.2 p.2 ++ FreeGroup.invRev p.1.1
  have hc : Computable word := (Primrec.list_append.comp
    ((prim_expand n).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (prim_invRev.comp (Primrec.fst.comp Primrec.fst))).to_comp
  refine (re_search (ht.comp hc)).of_eq fun v => ?_
  rw [positive_spec]
  apply exists_congr
  intro s
  have he := congrFun hs (word (v, s))
  rw [← Bool.coe_iff_coe, ← he]
  simp [word, evaluate_append, evaluate_inv, mul_inv_eq_one]

private abbrev Tables := List (List ℕ × List ℕ)
private abbrev Witness := (ℕ × ℕ) × Tables

private def letter (t : Tables) (i : ℕ) (sign : Bool) (x : ℕ) : ℕ :=
  let pair := t.getD i ([], [])
  (bif sign then pair.1 else pair.2).getD x 0

private def runWord {n : ℕ} (t : Tables) (w : Word n) (x : ℕ) : ℕ :=
  w.foldr (fun a y => letter t a.1.val a.2 y) x

private def valid (n m : ℕ) (t : Tables) : Bool :=
  (List.range n).all fun i => (List.range m).all fun x =>
    decide (letter t i true x < m) && decide (letter t i false x < m) &&
    (letter t i false (letter t i true x) == x) &&
    (letter t i true (letter t i false x) == x)

private def negativeTest {n : ℕ} (R : List (Word n)) (p : Input n × Witness) : Bool :=
  let ((m, x), t) := p.2
  valid n m t && decide (x < m) &&
  R.all (fun w => (List.range m).all fun y => runWord t w y == y) &&
  p.1.2.all (fun w => runWord t w x == x) && !(runWord t p.1.1 x == x)

open Primrec in
private theorem prim_all {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => (l a).all (f a)) := by
  refine (list_foldr hl (const true)
    (Primrec.and.comp₂ (hf.comp₂ Primrec₂.left (fst.comp₂ Primrec₂.right))
      (snd.comp₂ Primrec₂.right))).of_eq ?_
  intro a
  induction l a <;> simp [*]

open Primrec in
private theorem prim_letter : Primrec (fun p : (Tables × ℕ × Bool) × ℕ =>
    letter p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hp : Primrec (fun p : (Tables × ℕ × Bool) × ℕ => p.1.1.getD p.1.2.1 ([], [])) :=
    (list_getD _).comp (fst.comp fst) (fst.comp (snd.comp fst))
  exact (list_getD 0).comp (Primrec.cond (snd.comp (snd.comp fst)) (fst.comp hp) (snd.comp hp)) snd

open Primrec in
private theorem prim_runWord (n : ℕ) : Primrec
    (fun p : (Tables × Word n) × ℕ => runWord p.1.1 p.1.2 p.2) := by
  unfold runWord
  refine list_foldr (snd.comp fst) snd
    (h := fun p (ay : (Fin n × Bool) × ℕ) => letter p.1.1 ay.1.1 ay.1.2 ay.2) ?_
  change Primrec (fun p : ((Tables × Word n) × ℕ) × ((Fin n × Bool) × ℕ) =>
    letter p.1.1.1 p.2.1.1 p.2.1.2 p.2.2)
  exact prim_letter.comp ((fst.comp (fst.comp fst)).pair
    ((fin_val.comp (fst.comp (fst.comp snd))).pair (snd.comp (fst.comp snd))) |>.pair (snd.comp snd))

open Primrec in
private theorem prim_valid (n : ℕ) : Primrec (fun p : ℕ × Tables => valid n p.1 p.2) := by
  apply prim_all (const (List.range n))
  change Primrec (fun p : (ℕ × Tables) × ℕ => (List.range p.1.1).all fun x =>
    decide (letter p.1.2 p.2 true x < p.1.1) && decide (letter p.1.2 p.2 false x < p.1.1) &&
    (letter p.1.2 p.2 false (letter p.1.2 p.2 true x) == x) &&
    (letter p.1.2 p.2 true (letter p.1.2 p.2 false x) == x))
  apply prim_all (list_range.comp (fst.comp fst))
  change Primrec (fun p : ((ℕ × Tables) × ℕ) × ℕ =>
    decide (letter p.1.1.2 p.1.2 true p.2 < p.1.1.1) &&
    decide (letter p.1.1.2 p.1.2 false p.2 < p.1.1.1) &&
    (letter p.1.1.2 p.1.2 false (letter p.1.1.2 p.1.2 true p.2) == p.2) &&
    (letter p.1.1.2 p.1.2 true (letter p.1.1.2 p.1.2 false p.2) == p.2))
  let prm (s : Bool) (f : ((ℕ × Tables) × ℕ) × ℕ → ℕ) :=
    fun p => letter p.1.1.2 p.1.2 s (f p)
  have hp (s : Bool) {f : ((ℕ × Tables) × ℕ) × ℕ → ℕ} (hf : Primrec f) : Primrec (prm s f) :=
    prim_letter.comp (((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair (const s))).pair hf)
  have htrue := hp true snd
  have hfalse := hp false snd
  have hm : Primrec (fun p : ((ℕ × Tables) × ℕ) × ℕ => p.1.1.1) := fst.comp (fst.comp fst)
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (nat_lt.decide.comp htrue hm) (nat_lt.decide.comp hfalse hm))
      (Primrec.beq.comp (hp false htrue) snd)) (Primrec.beq.comp (hp true hfalse) snd)

open Primrec in
private theorem prim_negativeTest {n : ℕ} (R : List (Word n)) : Primrec (negativeTest R) := by
  let m : Input n × Witness → ℕ := fun p => p.2.1.1
  let x : Input n × Witness → ℕ := fun p => p.2.1.2
  let t : Input n × Witness → Tables := fun p => p.2.2
  have hm : Primrec m := fst.comp (fst.comp snd)
  have hx : Primrec x := snd.comp (fst.comp snd)
  have ht : Primrec t := snd.comp snd
  have hr : Primrec (fun p : Input n × Witness => R.all fun w =>
      (List.range (m p)).all fun y => runWord (t p) w y == y) := by
    apply prim_all (const R)
    change Primrec (fun p : (Input n × Witness) × Word n =>
      (List.range (m p.1)).all fun y => runWord (t p.1) p.2 y == y)
    apply prim_all (list_range.comp (hm.comp fst))
    exact (Primrec.beq.comp ((prim_runWord n).comp
      (((ht.comp (fst.comp fst)).pair (snd.comp fst)).pair snd)) snd).to₂
  have hg : Primrec (fun p : Input n × Witness => p.1.2.all fun w => runWord (t p) w (x p) == x p) :=
    prim_all (snd.comp fst) (Primrec.beq.comp
      ((prim_runWord n).comp (((ht.comp fst).pair snd).pair (hx.comp fst))) (hx.comp fst)).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp ((prim_valid n).comp (hm.pair ht)) (nat_lt.decide.comp hx hm)) hr) hg)
    (Primrec.not.comp (Primrec.beq.comp ((prim_runWord n).comp ((ht.pair (fst.comp fst)).pair hx)) hx))

private theorem valid_spec {n m : ℕ} {t : Tables} (h : valid n m t = true) (i : Fin n) (x : Fin m) :
    letter t i true x < m ∧ letter t i false x < m ∧
    letter t i false (letter t i true x) = x ∧ letter t i true (letter t i false x) = x := by
  have hp := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr i.isLt)) x
    (List.mem_range.mpr x.isLt)
  simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using hp

private theorem runWord_action {n m : ℕ} (t : Tables) (a : Fin n → Equiv.Perm (Fin m))
    (ht : ∀ (i : Fin n) (x : Fin m),
      letter t i true x = (a i x).val ∧ letter t i false x = ((a i).symm x).val)
    (w : Word n) (x : Fin m) : runWord t w x = (FreeGroup.lift a (FreeGroup.mk w) x).val := by
  induction w generalizing x with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨i, b⟩
    have h : runWord t ((i, b) :: w) x = letter t i b (runWord t w x) := rfl
    rw [h, ih, FreeGroup.lift_mk]
    rw [← FreeGroup.lift_mk]
    cases b
    · exact (ht i _).2
    · exact (ht i _).1

private theorem negative_sound {n : ℕ} (R : List (Word n)) (v : Input n) (p : Witness)
    (h : negativeTest R (v, p) = true) : ¬ SubgroupMembership R v := by
  obtain ⟨⟨m, x⟩, t⟩ := p
  simp only [negativeTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne, and_assoc, List.all_eq_true, List.mem_range] at h
  obtain ⟨ht, hx, hr, hv, hu⟩ := h
  let x₀ : Fin m := ⟨x, hx⟩
  let a (i : Fin n) : Equiv.Perm (Fin m) :=
    { toFun := fun y => ⟨letter t i true y, (valid_spec ht i y).1⟩
      invFun := fun y => ⟨letter t i false y, (valid_spec ht i y).2.1⟩
      left_inv := fun y => Fin.ext (valid_spec ht i y).2.2.1
      right_inv := fun y => Fin.ext (valid_spec ht i y).2.2.2 }
  have ev := runWord_action t a (fun _ _ => ⟨rfl, rfl⟩)
  let φ : PresentationGroup R →* Equiv.Perm (Fin m) := PresentedGroup.toGroup (f := a) (by
    rintro _ ⟨w, hw, rfl⟩
    ext y
    exact (ev w y).symm.trans (hr w hw y y.isLt))
  have hφ (w : Word n) (y : Fin m) : (φ (evaluate R w) y).val = runWord t w y := (ev w y).symm
  let stabilizer : Subgroup (PresentationGroup R) := {
    carrier := {g | φ g x₀ = x₀}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      change φ a x₀ = x₀ at ha
      change φ b x₀ = x₀ at hb
      change φ (a * b) x₀ = x₀
      rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
    inv_mem' := by
      intro a ha
      change φ a x₀ = x₀ at ha
      change φ a⁻¹ x₀ = x₀
      rw [map_inv]
      exact (φ a).injective (by simpa using ha.symm) }
  intro hm
  have hg : evaluate R v.1 ∈ stabilizer := Subgroup.mem_closure.mp hm _ (by
    rintro _ ⟨w, hw, rfl⟩
    exact Fin.ext ((hφ w x₀).trans (hv w hw)))
  exact hu ((hφ v.1 x₀).symm.trans (congrArg Fin.val hg))

private theorem negative_complete {n m : ℕ} (R : List (Word n)) (v : Input n) (x : Fin m)
    (a : PresentationGroup R →* Equiv.Perm (Fin m))
    (hv : ∀ w ∈ v.2, a (evaluate R w) x = x) (hu : a (evaluate R v.1) x ≠ x) :
    ∃ p, negativeTest R (v, p) = true := by
  let gen (i : Fin n) := a (PresentedGroup.of i)
  let table : Tables := List.ofFn fun i : Fin n =>
    (List.ofFn fun y : Fin m => (gen i y).val,
      List.ofFn fun y : Fin m => ((gen i).symm y).val)
  have ht (i : Fin n) (y : Fin m) :
      letter table i true y = (gen i y).val ∧ letter table i false y = ((gen i).symm y).val := by
    simp [letter, table]
  have hcheck : valid n m table = true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro y hy
    let j : Fin n := ⟨i, List.mem_range.mp hi⟩
    let z : Fin m := ⟨y, List.mem_range.mp hy⟩
    change (decide (letter table j true z < m) && decide (letter table j false z < m) &&
      (letter table j false (letter table j true z) == z.val) &&
      (letter table j true (letter table j false z) == z.val)) = true
    rw [(ht j z).1, (ht j z).2, (ht j (gen j z)).2, (ht j ((gen j).symm z)).1]
    simp [(gen j z).isLt, ((gen j).symm z).isLt]
  have hhom : a.comp (PresentedGroup.mk (FreeGroup.mk '' {w | w ∈ R})) = FreeGroup.lift gen := by
    apply FreeGroup.ext_hom
    intro i
    simp [gen, PresentedGroup.of]
  have hev (w : Word n) (y : Fin m) : runWord table w y = (a (evaluate R w) y).val := by
    rw [runWord_action table gen ht, ← hhom]
    rfl
  refine ⟨((m, x.val), table), ?_⟩
  simp only [negativeTest, hcheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne, and_assoc, List.all_eq_true, List.mem_range, true_and]
  refine ⟨x.isLt, ?_, fun w hw => (hev w x).trans (congrArg Fin.val (hv w hw)), ?_⟩
  · intro w hw y hy
    rw [hev w ⟨y, hy⟩]
    have hrel : evaluate R w = 1 := PresentedGroup.one_of_mem ⟨w, hw, rfl⟩
    simp [hrel]
  · rw [hev v.1 x]
    exact fun h => hu (Fin.ext h)

/-- Decidability of the ordinary word problem for a fixed Noetherian presentation. -/
def H1 : Prop := ∀ (n : ℕ) (R : List (Word n)),
  (∀ H : Subgroup (PresentationGroup R), H.FG) → ComputablePred (fun w => evaluate R w = 1)

/-- Finite actions separate a nonmember from the subgroup by fixing a point
under all subgroup generators while moving it under the tested word. -/
def H2 : Prop := ∀ (n : ℕ) (R : List (Word n)),
  (∀ H : Subgroup (PresentationGroup R), H.FG) →
  ∀ v : Word n × List (Word n), ¬ SubgroupMembership R v →
    ∃ (m : ℕ) (x : Fin m) (a : PresentationGroup R →* Equiv.Perm (Fin m)),
      (∀ w ∈ v.2, a (evaluate R w) x = x) ∧ a (evaluate R v.1) x ≠ x


theorem main : H1 → H2 → type_of% @OMA.S_mo_315225.main := by
  intro h1 h2 n R hfg
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  refine ⟨positive_re R (h1 n R hfg), ?_⟩
  refine (re_search (prim_negativeTest R).to_comp).of_eq fun v => ?_
  constructor
  · rintro ⟨p, hp⟩
    exact negative_sound R v p hp
  · intro h
    obtain ⟨m, x, a, hv, hu⟩ := h2 n R hfg v h
    exact negative_complete R v x a hv hu

end OMA.R_mo_315225_R1
