import OMAStatements.S_mo_508003

open FirstOrder Cardinal
open scoped symmDiff

namespace OMA508Proof

private abbrev Branch := ℕ → Bool

-- Each tree node carries two bits. Each branch carries a countable fiber of finite sets.
private abbrev Carrier := (List Bool × Bool) ⊕ (Branch × Finset ℕ)

private def node (s : List Bool) (b : Bool) : Carrier := .inl (s, b)
private def fiber (r : Branch) (F : Finset ℕ) : Carrier := .inr (r, F)

private def branchNode (r : Branch) : ℕ → List Bool
  | 0 => []
  | n + 1 => r n :: branchNode r n

@[simp] private theorem branchNode_length (r : Branch) (n : ℕ) :
    (branchNode r n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [branchNode, ih]

private theorem branchNode_eq_at {r t : Branch} {i n : ℕ}
    (hi : i < n) (h : branchNode r n = branchNode t n) : r i = t i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have he := List.cons.inj h
    by_cases hs : i = n
    · subst i
      exact he.1
    · exact ih (by omega) he.2

private inductive Fn (K : Type) : ℕ → Type
  | root : K → Fn K 0
  | toggle : Finset ℕ → Fn K 1

private inductive TreeRel : ℕ → Type
  | pair : List Bool → TreeRel 1
  | read : ℕ → TreeRel 2
  | parity : TreeRel 3

private abbrev lang (K : Type) : FirstOrder.Language.{0, 0} := ⟨Fn K, TreeRel⟩

private instance fnCountable (K : Type) [Countable K] :
    Countable (Σ n, (lang K).Functions n) := by
  let encode : (Σ n, Fn K n) → K ⊕ Finset ℕ
    | ⟨_, .root k⟩ => .inl k
    | ⟨_, .toggle F⟩ => .inr F
  refine (show Function.Injective encode from ?_).countable
  rintro ⟨_, a⟩ ⟨_, b⟩ h
  cases a <;> cases b <;> simp_all [encode]

private instance relCountable (K : Type) :
    Countable (Σ n, (lang K).Relations n) := by
  let encode : (Σ n, TreeRel n) → (List Bool ⊕ ℕ) ⊕ Unit
    | ⟨_, .pair s⟩ => .inl (.inl s)
    | ⟨_, .read n⟩ => .inl (.inr n)
    | ⟨_, .parity⟩ => .inr ()
  refine (show Function.Injective encode from ?_).countable
  rintro ⟨_, a⟩ ⟨_, b⟩ h
  cases a <;> cases b <;> simp_all [encode]

private def toggle (F : Finset ℕ) : Carrier → Carrier
  | .inl p => .inl p
  | .inr (r, G) => fiber r (F ∆ G)

private abbrev interpret (root : K → Bool) : (lang K).Structure Carrier where
  funMap
    | .root k, _ => node [] (root k)
    | .toggle F, v => toggle F (v 0)
  RelMap
    | .pair s, v => ∃ b, v 0 = node s b
    | .read n, v => ∃ r F, v 0 = fiber r F ∧
        v 1 = node (branchNode r n) (decide (n ∈ F))
    | .parity, v => ∃ s a b, v 0 = node s (Bool.xor a b) ∧
        v 1 = node (false :: s) a ∧ v 2 = node (true :: s) b

private instance big : (lang Bool).Structure Carrier := interpret id

private def forgetRoot (b : Bool) : lang Unit →ᴸ lang Bool where
  onFunction := fun {_} f => match f with
    | .root _ => .root b
    | .toggle F => .toggle F
  onRelation := fun {_} r => r

private abbrev small (b : Bool) : (lang Unit).Structure Carrier :=
  (forgetRoot b).reduct Carrier

private abbrev SmallSub (b : Bool) :=
  @FirstOrder.Language.ElementarySubstructure (lang Unit) Carrier (small b)

private def reduceSub (S : (lang Bool).ElementarySubstructure Carrier) (b : Bool) :
    SmallSub b := by
  letI : (lang Unit).Structure Carrier := small b
  let I := forgetRoot b
  letI : I.IsExpansionOn Carrier := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let T := I.substructureReduct S.toSubstructure
  letI : (lang Unit).Structure T := T.inducedStructure
  letI : (lang Bool).Structure T := S.toSubstructure.inducedStructure
  letI : I.IsExpansionOn T := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨T, ?_⟩
  intro n φ x
  exact (I.realize_onFormula φ (v := Subtype.val ∘ x)).symm.trans
    ((S.isElementary (I.onFormula φ) x).trans (I.realize_onFormula φ (v := x)))

private theorem branch_card : #Branch = 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool, Cardinal.lift_id, Cardinal.lift_id]
  rfl

private theorem carrier_card : #Carrier = 𝔠 := by
  have hnode : #(List Bool × Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hfin : #(Finset ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hprod : #(Branch × Finset ℕ) = 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, branch_card,
      Cardinal.mul_eq_max_of_aleph0_le_left aleph0_le_continuum
        (Cardinal.mk_ne_zero (Finset ℕ)), max_eq_left (hfin.trans aleph0_le_continuum)]
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hprod,
    Cardinal.add_eq_max' aleph0_le_continuum, max_eq_right (hnode.trans aleph0_le_continuum)]

private def label : Carrier → List Bool ⊕ Branch
  | .inl (s, _) => .inl s
  | .inr (r, _) => .inr r

private theorem countable_label (x : Carrier) : {y : Carrier | label y = label x}.Countable := by
  cases x with
  | inl p =>
    obtain ⟨s, b⟩ := p
    apply (Set.countable_range (node s)).mono
    rintro (⟨t,c⟩ | ⟨t,F⟩) h
    · have ht : t = s := Sum.inl.inj h
      exact ⟨c, by subst t; rfl⟩
    · cases h
  | inr p =>
    obtain ⟨r, F⟩ := p
    apply (Set.countable_range (fiber r)).mono
    rintro (⟨s,b⟩ | ⟨t,G⟩) h
    · cases h
    · have ht : t = r := Sum.inr.inj h
      exact ⟨G, by subst t; rfl⟩

private def branchFlip (r : Branch) (s : List Bool) : Bool :=
  decide (s = branchNode r s.length)

private theorem branchFlip_step (r : Branch) (s : List Bool) :
    branchFlip r s =
      Bool.xor (branchFlip r (false :: s)) (branchFlip r (true :: s)) := by
  cases h : r s.length <;> simp [branchFlip, branchNode, h]

private theorem commonPrefixes_finite {r t : Branch} (h : r ≠ t) :
    {n | branchNode t n = branchNode r n}.Finite := by
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ r i := by
    by_contra! h'
    exact h (funext fun i => (h' i).symm)
  refine (Set.finite_lt_nat (i + 1)).subset ?_
  intro n hn
  change n < i + 1
  by_contra! hg
  exact hi (branchNode_eq_at (by omega) hn)

private noncomputable def mask (r t : Branch) : Finset ℕ := by
  classical
  exact if h : r ≠ t then (commonPrefixes_finite h).toFinset else ∅

private theorem mem_mask {r t : Branch} (h : r ≠ t) (n : ℕ) :
    n ∈ mask r t ↔ branchNode t n = branchNode r n := by
  classical
  simp [mask, h]

private noncomputable def flipBranch (r : Branch) : Carrier → Carrier
  | .inl (s, b) => node s (Bool.xor b (branchFlip r s))
  | .inr (t, F) => fiber t (F ∆ mask r t)

private theorem flip_involutive (r : Branch) : Function.Involutive (flipBranch r) := by
  rintro (⟨s,b⟩ | ⟨t,F⟩)
  · change node s (Bool.xor (Bool.xor b (branchFlip r s)) (branchFlip r s)) = node s b
    cases b <;> cases branchFlip r s <;> rfl
  · change fiber t (F ∆ mask r t ∆ mask r t) = fiber t F
    rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]

private theorem flip_label (r : Branch) (x : Carrier) : label (flipBranch r x) = label x := by
  rcases x with (⟨s,b⟩ | ⟨t,F⟩) <;> rfl

private theorem flip_read {r t : Branch} (h : r ≠ t) (F : Finset ℕ) (n : ℕ) :
    flipBranch r (node (branchNode t n) (decide (n ∈ F))) =
      node (branchNode t n) (decide (n ∈ F ∆ mask r t)) := by
  change node _ (Bool.xor _ (branchFlip r (branchNode t n))) = node _ _
  congr 1
  simp only [branchFlip, branchNode_length, Finset.mem_symmDiff, mem_mask h]
  by_cases hn : n ∈ F <;> by_cases hp : branchNode t n = branchNode r n <;> simp [hn, hp]

private def path (a : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => (!(a (false :: path a n))) :: path a n

private def pathBranch (a : List Bool → Bool) (n : ℕ) : Bool := !(a (false :: path a n))

private theorem path_branchNode (a : List Bool → Bool) (n : ℕ) :
    branchNode (pathBranch a) n = path a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [branchNode, pathBranch, ih, path]

private theorem path_true (a : List Bool → Bool) (hroot : a [] = true)
    (hstep : ∀ s, a s = Bool.xor (a (false :: s)) (a (true :: s))) (n : ℕ) :
    a (path a n) = true := by
  induction n with
  | zero => exact hroot
  | succ n ih =>
    have h := (hstep (path a n)).symm.trans ih
    cases hc : a (false :: path a n)
    · have hr : a (true :: path a n) = true := by
        simpa only [hc, Bool.false_xor] using h
      simpa only [path, hc, Bool.not_false] using hr
    · simp only [path, hc, Bool.not_true]

private abbrev holds {n : ℕ} (R : TreeRel n) (v : Fin n → Carrier) : Prop :=
  @FirstOrder.Language.Structure.RelMap (lang Bool) Carrier big n R v

private abbrev ModelIso :=
  @FirstOrder.Language.Equiv (lang Unit) Carrier Carrier (small false) (small true)

-- A root flip forces a branch of flipped bits. Its empty support would map to an infinite support.
private theorem no_iso : ¬ Nonempty ModelIso := by
  intro ⟨e⟩
  let f := @FirstOrder.Language.Equiv.toEquiv (lang Unit) Carrier Carrier (small false) (small true) e
  have mapRel {n : ℕ} (R : TreeRel n) (v : Fin n → Carrier) :
      holds R (f ∘ v) ↔ holds R v :=
    @FirstOrder.Language.Equiv.map_rel' (lang Unit) Carrier Carrier (small false) (small true) e n R v
  have he (s : List Bool) : ∃ c, f (node s false) = node s c :=
    (mapRel (.pair s) (fun _ => node s false)).2 ⟨false, rfl⟩
  let a (s : List Bool) : Bool := (he s).choose
  have ha (s : List Bool) : f (node s false) = node s (a s) := (he s).choose_spec
  have hroot : a [] = true := by
    have h := @FirstOrder.Language.Equiv.map_fun' (lang Unit) Carrier Carrier
      (small false) (small true) e 0 (.root ()) default
    change f (node [] false) = node [] true at h
    rw [ha] at h
    simpa [node] using h
  have hstep (s : List Bool) :
      a s = Bool.xor (a (false :: s)) (a (true :: s)) := by
    have h := (mapRel .parity ![node s false, node (false :: s) false,
      node (true :: s) false]).2 ⟨s, false, false, rfl, rfl, rfl⟩
    change ∃ t p q, f (node s false) = node t (Bool.xor p q) ∧
      f (node (false :: s) false) = node (false :: t) p ∧
      f (node (true :: s) false) = node (true :: t) q at h
    obtain ⟨t, p, q, h₀, h₁, h₂⟩ := h
    rw [ha] at h₀ h₁ h₂
    have hp := (Prod.mk.inj (Sum.inl.inj h₁)).2
    have hq := (Prod.mk.inj (Sum.inl.inj h₂)).2
    simpa only [hp, hq] using (Prod.mk.inj (Sum.inl.inj h₀)).2
  let r := pathBranch a
  have hb (n : ℕ) : f (node (branchNode r n) false) = node (branchNode r n) true := by
    rw [ha, path_branchNode, path_true a hroot hstep]
  have hread (n : ℕ) : ∃ t F, f (fiber r ∅) = fiber t F ∧
      node (branchNode r n) true = node (branchNode t n) (decide (n ∈ F)) := by
    have h := (mapRel (.read n) ![fiber r ∅, node (branchNode r n) false]).2
      ⟨r, ∅, rfl, by simp⟩
    change ∃ t F, f (fiber r ∅) = fiber t F ∧
      f (node (branchNode r n) false) = node (branchNode t n) (decide (n ∈ F)) at h
    rwa [hb] at h
  obtain ⟨t, F, htF, _⟩ := hread 0
  have hall (n : ℕ) : n ∈ F := by
    obtain ⟨u, G, huG, h⟩ := hread n
    rw [htF] at huG
    have hg : F = G := (Prod.mk.inj (Sum.inr.inj huG)).2
    have hm : true = decide (n ∈ G) := (Prod.mk.inj (Sum.inl.inj h)).2
    simpa [hg] using hm.symm
  have hfin : (Set.univ : Set ℕ).Finite := F.finite_toSet.subset (fun n _ => hall n)
  exact Set.infinite_univ.not_finite hfin

private theorem flip_toggle (r : Branch) (D : Finset ℕ) (x : Carrier) :
    flipBranch r (toggle D x) = toggle D (flipBranch r x) := by
  rcases x with (⟨s,b⟩ | ⟨t,F⟩)
  · rfl
  · change fiber t (D ∆ F ∆ mask r t) = fiber t (D ∆ (F ∆ mask r t))
    rw [symmDiff_assoc]

private theorem flip_rel_forward (r : Branch) {n : ℕ} (R : TreeRel n) (v : Fin n → Carrier)
    (hv : ∀ i t F, v i = fiber t F → r ≠ t) (h : holds R v) :
    holds R (flipBranch r ∘ v) := by
  cases R with
  | pair s =>
    obtain ⟨b, hb⟩ := h
    exact ⟨Bool.xor b (branchFlip r s), by simp [Function.comp_apply, hb, flipBranch, node]⟩
  | read j =>
    obtain ⟨t, F, h₀, h₁⟩ := h
    exact ⟨t, F ∆ mask r t, by rw [Function.comp_apply, h₀]; rfl,
      by rw [Function.comp_apply, h₁, flip_read (hv 0 t F h₀)]⟩
  | parity =>
    obtain ⟨s, b, c, h₀, h₁, h₂⟩ := h
    refine ⟨s, Bool.xor b (branchFlip r (false :: s)), Bool.xor c (branchFlip r (true :: s)),
      ?_, ?_, ?_⟩
    · rw [Function.comp_apply, h₀]
      change node s (Bool.xor (Bool.xor b c) (branchFlip r s)) = node s _
      rw [branchFlip_step r s]
      cases b <;> cases c <;> cases branchFlip r (false :: s) <;>
        cases branchFlip r (true :: s) <;> rfl
    · rw [Function.comp_apply, h₁]
      rfl
    · rw [Function.comp_apply, h₂]
      rfl

private theorem flip_rel (r : Branch) {n : ℕ} (R : TreeRel n) (v : Fin n → Carrier)
    (hv : ∀ i t F, v i = fiber t F → r ≠ t) :
    holds R (flipBranch r ∘ v) ↔ holds R v := by
  refine ⟨?_, flip_rel_forward r R v hv⟩
  intro h
  have huv (i : Fin n) (t : Branch) (F : Finset ℕ)
      (hi : (flipBranch r ∘ v) i = fiber t F) : r ≠ t := by
    apply hv i t (F ∆ mask r t)
    have hi' := congrArg (flipBranch r) hi
    change flipBranch r (flipBranch r (v i)) = fiber t (F ∆ mask r t) at hi'
    rwa [flip_involutive r (v i)] at hi'
  have hh := flip_rel_forward r R (flipBranch r ∘ v) huv h
  have heq : flipBranch r ∘ (flipBranch r ∘ v) = v := funext fun i => flip_involutive r (v i)
  rwa [heq] at hh

private theorem flip_mem (S : (lang Bool).ElementarySubstructure Carrier)
    (hnode : ∀ s b, node s b ∈ S) (r : Branch) {x : Carrier} (hx : x ∈ S) :
    flipBranch r x ∈ S := by
  rcases x with (⟨s,b⟩ | ⟨t,F⟩)
  · exact hnode s _
  · have h := S.toSubstructure.fun_mem (Fn.toggle (mask r t)) (fun _ => .inr (t, F))
      (fun _ => hx)
    change fiber t (mask r t ∆ F) ∈ S at h
    simpa only [flipBranch, symmDiff_comm] using h

private noncomputable def localIso (S : (lang Bool).ElementarySubstructure Carrier)
    (hnode : ∀ s b, node s b ∈ S) (r : Branch) (hr : ∀ F, fiber r F ∉ S) :
    @FirstOrder.Language.Equiv (lang Unit) (reduceSub S false) (reduceSub S true)
      (@FirstOrder.Language.ElementarySubstructure.inducedStructure _ _ (small false) (reduceSub S false))
      (@FirstOrder.Language.ElementarySubstructure.inducedStructure _ _ (small true) (reduceSub S true)) where
  toFun x := ⟨flipBranch r x.val, flip_mem S hnode r x.prop⟩
  invFun x := ⟨flipBranch r x.val, flip_mem S hnode r x.prop⟩
  left_inv x := Subtype.ext (flip_involutive r x.val)
  right_inv x := Subtype.ext (flip_involutive r x.val)
  map_fun' := by
    intro n f x
    apply Subtype.ext
    cases f with
    | root k =>
      change flipBranch r (node [] false) = node [] true
      rfl
    | toggle F =>
      exact flip_toggle r F (x 0).val
  map_rel' := by
    intro n R x
    apply flip_rel r R (fun i => (x i).val)
    intro i t F ht
    rintro rfl
    exact hr F (ht ▸ (x i).prop)

-- The common expansion names both root bits, so either reduct has the same elementary carrier.
private theorem small_common (A B : Set Carrier) (hA : #A < 𝔠) (hB : #B < 𝔠) :
    ∃ (S : (lang Bool).ElementarySubstructure Carrier) (r : Branch),
      A ⊆ S ∧ B ⊆ S ∧ (∀ s b, node s b ∈ S) ∧ (∀ F, fiber r F ∉ S) := by
  let nodes := Set.range (fun x : List Bool × Bool => node x.1 x.2)
  let C := (A ∪ B) ∪ nodes
  have hn : #nodes ≤ ℵ₀ := Cardinal.mk_range_le.trans Cardinal.mk_le_aleph0
  have hc : #C < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt aleph0_le_continuum
        ((Cardinal.mk_union_le A B).trans_lt
          (Cardinal.add_lt_of_lt aleph0_le_continuum hA hB))
        (hn.trans_lt aleph0_lt_continuum))
  let κ := max ℵ₀ #C
  have hk : κ < 𝔠 := max_lt_iff.mpr ⟨aleph0_lt_continuum, hc⟩
  have hL : (lang Bool).card ≤ ℵ₀ := by
    unfold FirstOrder.Language.card
    exact Cardinal.mk_le_aleph0
  have hM : κ ≤ #Carrier := by
    rw [carrier_card]
    exact hk.le
  obtain ⟨S, hS, hcard⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq (lang Bool) C κ
    (le_max_left _ _) (by simpa only [Cardinal.lift_id] using le_max_right ℵ₀ #C)
    (by simpa only [Cardinal.lift_id] using hL.trans (le_max_left ℵ₀ #C))
    (by simpa only [Cardinal.lift_id] using hM)
  have hsmall : #S < 𝔠 := by
    have hcard' : #S = κ := by simpa using hcard
    rw [hcard']
    exact hk
  let project : Carrier → Branch
    | .inl _ => fun _ => false
    | .inr (r, _) => r
  have hproper : project '' (S : Set Carrier) ≠ Set.univ := by
    intro h
    have hl : #(project '' (S : Set Carrier)) ≤ #S := Cardinal.mk_image_le
    rw [h, Cardinal.mk_univ, branch_card] at hl
    exact hsmall.not_ge hl
  obtain ⟨r, hr⟩ : ∃ r, r ∉ project '' (S : Set Carrier) := by
    by_contra! h
    exact hproper (Set.eq_univ_of_forall h)
  refine ⟨S, r, fun x hx => hS (Or.inl (Or.inl hx)),
    fun x hx => hS (Or.inl (Or.inr hx)), fun s b => hS (Or.inr ⟨(s, b), rfl⟩), ?_⟩
  exact fun F hF => hr ⟨fiber r F, hF, rfl⟩

end OMA508Proof

open OMA508Proof

theorem OMA.solution : type_of% @OMA.S_mo_508003.main := by
  refine ⟨lang Unit, Carrier, Carrier, small false, small true, inferInstance, inferInstance,
    carrier_card.trans branch_card.symm, carrier_card.trans branch_card.symm, ?_, no_iso⟩
  let allowed (x : Carrier) : Set Carrier := {y | label y = label x}
  refine ⟨allowed, allowed, countable_label, countable_label, ?_⟩
  intro A B hA hB
  rw [branch_card] at hA hB
  obtain ⟨S, r, hSA, hSB, hnode, hr⟩ := small_common A B hA hB
  refine ⟨reduceSub S false, reduceSub S true, hSA, hSB, localIso S hnode r hr, ?_, ?_⟩
  · intro m
    exact flip_label r m.val
  · intro n
    exact flip_label r n.val
