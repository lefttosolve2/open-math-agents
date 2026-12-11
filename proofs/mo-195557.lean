import OMAStatements.S_mo_195557
import Mathlib

-- Root proof assembled from the merged reduction R1 and proofs of its two steps H1, H2.
namespace OMA.Root_mo_195557_R1
open OMA.S_mo_195557 Filter

/-- Large-girth finite-by-Z groups realize locally tree-like electrical data. -/
def H1 : Prop := ∀ r : ℕ, 0 < r → ∃ (G : Type) (_ : Group G) (S : Finset G),
  marking S ∧ S.card = 4 ∧ finiteByZ G ∧ ∀ s ∈ S, finiteR S 1 s r = 1

/-- Foster's upper bound per vertex in an infinite virtually cyclic Cayley graph. -/
def H2 : Prop := ∀ (G : Type) [Group G] (S : Finset G), marking S → finiteByZ G →
  ∑ s ∈ S, freeR S 1 s ≤ 2

lemma nested {G : Type} [Group G] (S : Finset G) : Monotone (ball S) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  change ball S n ⊆ ball S n ∪ _
  exact Finset.subset_union_left

lemma captured {G : Type} [Group G] {S : Finset G} (hm : marking S)
    (f : Current G) : ∃ N, ∀ n ≥ N, fits f (ball S n) := by
  classical
  choose r hr using hm.2.2
  let R := f.support.sup (fun e => max (r e.1) (r e.2))
  refine ⟨R, fun n hn e he => ?_⟩
  have hle : max (r e.1) (r e.2) ≤ R := Finset.le_sup (f := fun z : G × G => max (r z.1) (r z.2)) he
  exact ⟨nested S ((le_max_left _ _).trans (hle.trans hn)) (hr e.1),
         nested S ((le_max_right _ _).trans (hle.trans hn)) (hr e.2)⟩

lemma bounded {G : Type} [Group G] (S : Finset G) (x y : G) (allow : Current G → Prop) :
    BddBelow (energies S x y allow) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨f, _, _, rfl⟩
  unfold energy Finsupp.sum
  positivity

lemma exhaustion {G : Type} [Group G] (S : Finset G) (x y : G) (hm : marking S)
    (hxy : ∃ f, unitFlow S x y f) :
    Tendsto (finiteR S x y) atTop (nhds (freeR S x y)) := by
  have ne : (energies S x y fun _ => True).Nonempty := by
    obtain ⟨f, hf⟩ := hxy
    exact ⟨_, f, hf, trivial, rfl⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hlt : sInf (energies S x y fun _ => True) < freeR S x y + ε := by
    change freeR S x y < _
    linarith
  obtain ⟨t, ⟨f, hu, _, hval⟩, ht⟩ := exists_lt_of_csInf_lt ne hlt
  obtain ⟨N, hN⟩ := captured hm f
  refine ⟨N, fun n hn => ?_⟩
  have hmem : t ∈ energies S x y (fun j => fits j (ball S n)) :=
    ⟨f, hu, hN n hn, hval⟩
  have upper : finiteR S x y n ≤ t := csInf_le (bounded _ _ _ _) hmem
  have lower : freeR S x y ≤ finiteR S x y n := by
    apply csInf_le_csInf (bounded _ _ _ _) ⟨t, hmem⟩
    rintro _ ⟨g, hg, _, he⟩
    exact ⟨g, hg, trivial, he⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lower)]
  linarith

lemma main : H1 → H2 → type_of% @OMA.S_mo_195557.main := by
  intro construct foster
  refine ⟨fun G _ S x y => exhaustion S x y, ?_⟩
  intro r hr
  obtain ⟨G, group, S, hm, size, hZ, hlocal⟩ := construct r hr
  let : Group G := group
  refine ⟨G, group, S, hm, size, hZ, ?_⟩
  have hsmall : ∃ s ∈ S, freeR S 1 s ≤ 1/2 := by
    by_contra! hall
    have ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsum := Finset.sum_lt_sum_of_nonempty ne hall
    have hbound := foster G S hm hZ
    simp only [Finset.sum_const, size, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linarith
  obtain ⟨s, hs, hval⟩ := hsmall
  exact ⟨s, hs, hlocal s hs, hval⟩

end OMA.Root_mo_195557_R1

namespace OMA.Proof_mo_195557_R1_H1

open OMA.S_mo_195557 OMA.Root_mo_195557_R1

private lemma mem_ball_zero {G : Type} [Group G] (S : Finset G) (x : G) :
    x ∈ ball S 0 ↔ x = 1 := by
  unfold ball
  simp

private lemma mem_ball_succ {G : Type} [Group G] (S : Finset G) (n : ℕ) (x : G) :
    x ∈ ball S (n + 1) ↔ x ∈ ball S n ∨ ∃ u ∈ ball S n, ∃ s ∈ S, u * s = x := by
  unfold ball
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]

private abbrev Letter := Bool × Bool

private def invLetter (c : Letter) : Letter := (c.1, !c.2)

private lemma invLetter_invLetter (c : Letter) : invLetter (invLetter c) = c := by
  rcases c with ⟨a, b⟩
  simp [invLetter]

private def isReduced : List Letter → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ invLetter b ∧ isReduced (b :: rest)

private def stepL (c : Letter) : List Letter → List Letter
  | [] => [c]
  | d :: rest => if d = invLetter c then rest else c :: d :: rest

private def stepR : List Letter → Letter → List Letter
  | [], c => [c]
  | [d], c => if d = invLetter c then [] else [d, c]
  | a :: b :: rest, c => a :: stepR (b :: rest) c

private lemma stepL_isReduced (c : Letter) : ∀ {w : List Letter}, isReduced w → isReduced (stepL c w)
  | [], _ => trivial
  | [d], _ => by
    simp only [stepL]
    split_ifs with h
    · trivial
    · refine ⟨?_, trivial⟩
      intro hne
      apply h
      rw [hne, invLetter_invLetter]
  | d :: e :: rest, ⟨hde, hrest⟩ => by
    simp only [stepL]
    split_ifs with h
    · exact hrest
    · refine ⟨?_, hde, hrest⟩
      intro hne
      apply h
      rw [hne, invLetter_invLetter]

private lemma stepL_inv_cancel (c : Letter) :
    ∀ {w : List Letter}, isReduced w → stepL (invLetter c) (stepL c w) = w
  | [], _ => by simp [stepL, invLetter_invLetter]
  | [d], _ => by
    simp only [stepL]
    split_ifs with h
    · subst h; simp
    · simp [invLetter_invLetter]
  | d :: e :: rest, ⟨hde, _⟩ => by
    simp only [stepL]
    split_ifs with h
    · subst h
      have hne : e ≠ invLetter (invLetter c) := by
        intro he
        apply hde
        rw [he, invLetter_invLetter]
      simp [hne]
    · simp [invLetter_invLetter]

private lemma stepR_isReduced : ∀ {w : List Letter} (c : Letter), isReduced w → isReduced (stepR w c)
  | [], _, _ => trivial
  | [d], c, _ => by
    simp only [stepR]
    split_ifs with h
    · trivial
    · exact ⟨h, trivial⟩
  | [a, b], c, ⟨hab, _⟩ => by
    simp only [stepR]
    split_ifs with h
    · trivial
    · exact ⟨hab, h, trivial⟩
  | a :: b :: d :: rest, c, ⟨hab, hbd, hrest⟩ => by
    simp only [stepR, isReduced]
    have ih : isReduced (stepR (b :: d :: rest) c) := stepR_isReduced (w := b :: d :: rest) c ⟨hbd, hrest⟩
    exact ⟨hab, ih⟩

private lemma stepR_length_le : ∀ (w : List Letter) (c : Letter), (stepR w c).length ≤ w.length + 1
  | [], _ => by simp [stepR]
  | [d], c => by simp only [stepR]; split_ifs <;> simp
  | a :: b :: rest, c => by
    simp only [stepR, List.length_cons]
    have ih := stepR_length_le (b :: rest) c
    simp only [List.length_cons] at ih
    omega

private lemma stepR_head_change : ∀ (w : List Letter) (c c₀ : Letter),
    w.head? ≠ some c₀ → (stepR w c).head? = some c₀ → w = [] ∧ c = c₀
  | [], c, c₀, _, h2 => by
    simp only [stepR, List.head?_cons, Option.some.injEq] at h2
    exact ⟨rfl, h2⟩
  | [d], c, c₀, h1, h2 => by
    simp only [stepR] at h2
    split_ifs at h2 with h
    · simp at h2
    · simp only [List.head?_cons] at h1 h2
      exact absurd h2 h1
  | a :: b :: rest, c, c₀, h1, h2 => by
    simp only [stepR, List.head?_cons] at h1 h2
    exact absurd h2 h1

private abbrev RedWord (L : ℕ) := {w : List Letter // w.length ≤ L ∧ isReduced w}

private lemma finite_redWord (L : ℕ) : Finite (RedWord L) := by
  let f : RedWord L → (Fin (L + 1) → Option Letter) := fun w i => w.1[i.1]?
  refine Finite.of_injective f ?_
  intro w₁ w₂ h
  apply Subtype.ext
  apply List.ext_getElem?
  intro k
  by_cases hk : k < L + 1
  · exact congrFun h ⟨k, hk⟩
  · rw [List.getElem?_eq_none (by have := w₁.2.1; omega),
        List.getElem?_eq_none (by have := w₂.2.1; omega)]

private noncomputable def extendPartialEquiv {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (eIn : {a // P a} ≃ {a // Q a}) : Equiv.Perm α :=
  let eOut : {a // ¬P a} ≃ {a // ¬Q a} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr eIn])
  (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl Q))

private lemma extendPartialEquiv_apply {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (eIn : {a // P a} ≃ {a // Q a}) {a : α} (ha : P a) :
    extendPartialEquiv P Q eIn a = (eIn ⟨a, ha⟩).1 := by
  have h1 : (Equiv.sumCompl P).symm a = Sum.inl ⟨a, ha⟩ := by
    apply (Equiv.sumCompl P).injective; simp
  change (Equiv.sumCompl Q) ((Equiv.sumCongr eIn _) ((Equiv.sumCompl P).symm a)) = _
  rw [h1]; rfl

private lemma extendPartialEquiv_symm_apply {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (eIn : {a // P a} ≃ {a // Q a}) {b : α} (hb : Q b) :
    (extendPartialEquiv P Q eIn).symm b = (eIn.symm ⟨b, hb⟩).1 := by
  apply (extendPartialEquiv P Q eIn).injective
  rw [Equiv.apply_symm_apply, extendPartialEquiv_apply P Q eIn (eIn.symm ⟨b, hb⟩).2]
  simp

private noncomputable def permGen (L : ℕ) (g : Bool) : Equiv.Perm (RedWord L) :=
  let _ : Fintype (RedWord L) := @Fintype.ofFinite _ (finite_redWord L)
  let c : Letter := (g, true)
  let c' : Letter := (g, false)
  let eIn : {w : RedWord L // (stepL c w.1).length ≤ L} ≃
      {w : RedWord L // (stepL c' w.1).length ≤ L} :=
    { toFun := fun w => ⟨⟨stepL c w.1.1, w.2, stepL_isReduced c w.1.2.2⟩, by
        change (stepL (invLetter c) (stepL c w.1.1)).length ≤ L
        rw [stepL_inv_cancel c w.1.2.2]
        exact w.1.2.1⟩
      invFun := fun w => ⟨⟨stepL c' w.1.1, w.2, stepL_isReduced c' w.1.2.2⟩, by
        change (stepL (invLetter c') (stepL c' w.1.1)).length ≤ L
        rw [stepL_inv_cancel c' w.1.2.2]
        exact w.1.2.1⟩
      left_inv := fun w => by
        apply Subtype.ext; apply Subtype.ext
        exact stepL_inv_cancel c w.1.2.2
      right_inv := fun w => by
        apply Subtype.ext; apply Subtype.ext
        exact stepL_inv_cancel c' w.1.2.2 }
  extendPartialEquiv _ _ eIn

private noncomputable def genPerm (L : ℕ) (c : Letter) : Equiv.Perm (RedWord L) :=
  if c.2 then permGen L c.1 else (permGen L c.1)⁻¹

private lemma genPerm_inv (L : ℕ) (c : Letter) :
    genPerm L (invLetter c) = (genPerm L c)⁻¹ := by
  rcases c with ⟨g, b⟩
  cases b <;> simp [genPerm, invLetter]

private lemma genPerm_apply_of_le (L : ℕ) (c : Letter) (w : RedWord L)
    (hlen : (stepL c w.1).length ≤ L) :
    (genPerm L c w).1 = stepL c w.1 := by
  let _ : Fintype (RedWord L) := @Fintype.ofFinite _ (finite_redWord L)
  rcases c with ⟨g, b⟩
  cases b with
  | true =>
    change (permGen L g w).1 = stepL (g, true) w.1
    unfold permGen
    dsimp only
    exact congrArg Subtype.val (extendPartialEquiv_apply (a := w) _ _ _ hlen)
  | false =>
    change ((permGen L g).symm w).1 = stepL (g, false) w.1
    unfold permGen
    dsimp only
    exact congrArg Subtype.val (extendPartialEquiv_symm_apply (b := w) _ _ _ hlen)

private noncomputable def evalPerm (L : ℕ) : List Letter → Equiv.Perm (RedWord L)
  | [] => 1
  | c :: rest => genPerm L c * evalPerm L rest

private lemma evalPerm_stepR (L : ℕ) : ∀ (w : List Letter) (c : Letter),
    evalPerm L (stepR w c) = evalPerm L w * genPerm L c
  | [], c => by simp [stepR, evalPerm]
  | [d], c => by
    simp only [stepR, evalPerm, mul_one]
    split_ifs with h
    · subst h; rw [genPerm_inv, inv_mul_cancel]; rfl
    · simp [evalPerm]
  | a :: b :: rest, c => by
    simp only [stepR, evalPerm]
    rw [evalPerm_stepR L (b :: rest) c, mul_assoc]
    rfl

private def nilWord (L : ℕ) : RedWord L := ⟨[], Nat.zero_le L, trivial⟩

private lemma evalPerm_nil (L : ℕ) :
    ∀ {w : List Letter}, w.length ≤ L → isReduced w →
      (evalPerm L w (nilWord L)).1 = w
  | [], _, _ => rfl
  | [c], hlen, _ => by
    simp only [evalPerm, mul_one]
    exact genPerm_apply_of_le L c (nilWord L) (by simpa [nilWord, stepL] using hlen)
  | a :: b :: rest, hlen, ⟨hab, hred⟩ => by
    have hsub_len : (b :: rest).length ≤ L := by simp only [List.length_cons] at hlen ⊢; omega
    have ih := evalPerm_nil L hsub_len hred
    have hstep_eq : stepL a (evalPerm L (b :: rest) (nilWord L)).1 = a :: b :: rest := by
      rw [ih]
      have hne : b ≠ invLetter a := fun h => hab (by rw [h, invLetter_invLetter])
      simp [stepL, hne]
    change (genPerm L a (evalPerm L (b :: rest) (nilWord L))).1 = a :: b :: rest
    rw [genPerm_apply_of_le L a _ (by rw [hstep_eq]; exact hlen), hstep_eq]

private def zOf (c : Letter) : Multiplicative ℤ :=
  Multiplicative.ofAdd (if c.2 then (1 : ℤ) else -1)

private lemma zOf_inv (c : Letter) : zOf (invLetter c) = (zOf c)⁻¹ := by
  rcases c with ⟨g, b⟩
  cases b <;> simp [zOf, invLetter, ← ofAdd_neg]

private noncomputable def evalZ : List Letter → Multiplicative ℤ
  | [] => 1
  | c :: rest => zOf c * evalZ rest

private lemma evalZ_stepR : ∀ (w : List Letter) (c : Letter),
    evalZ (stepR w c) = evalZ w * zOf c
  | [], c => by simp [stepR, evalZ]
  | [d], c => by
    simp only [stepR, evalZ, mul_one]
    split_ifs with h
    · subst h; rw [zOf_inv, inv_mul_cancel]; rfl
    · simp [evalZ]
  | a :: b :: rest, c => by
    simp only [stepR, evalZ]
    rw [evalZ_stepR (b :: rest) c, mul_assoc]
    rfl

private noncomputable def genAmb (L : ℕ) (c : Letter) : Equiv.Perm (RedWord L) × Multiplicative ℤ :=
  (genPerm L c, zOf c)

private noncomputable def evalAmb (L : ℕ) (w : List Letter) :
    Equiv.Perm (RedWord L) × Multiplicative ℤ :=
  (evalPerm L w, evalZ w)

private lemma evalAmb_stepR (L : ℕ) (w : List Letter) (c : Letter) :
    evalAmb L (stepR w c) = evalAmb L w * genAmb L c :=
  Prod.ext (evalPerm_stepR L w c) (evalZ_stepR w c)

private noncomputable def GSub (L : ℕ) : Subgroup (Equiv.Perm (RedWord L) × Multiplicative ℤ) :=
  Subgroup.closure (Set.range (genAmb L))

private noncomputable def genG (L : ℕ) (c : Letter) : GSub L :=
  ⟨genAmb L c, Subgroup.subset_closure ⟨c, rfl⟩⟩

private lemma genG_inv (L : ℕ) (c : Letter) : genG L (invLetter c) = (genG L c)⁻¹ := by
  apply Subtype.ext
  exact Prod.ext (genPerm_inv L c) (zOf_inv c)

private lemma genG_injective (L : ℕ) (hL : 1 ≤ L) : Function.Injective (genG L) := by
  intro c₁ c₂ h
  have h1 : (genPerm L c₁ (nilWord L)).1 = (genPerm L c₂ (nilWord L)).1 :=
    congrArg (fun g : GSub L => (g.1.1 (nilWord L)).1) h
  rw [genPerm_apply_of_le L c₁ (nilWord L) (by simpa [nilWord, stepL] using hL),
      genPerm_apply_of_le L c₂ (nilWord L) (by simpa [nilWord, stepL] using hL)] at h1
  simpa [nilWord, stepL] using h1

private noncomputable def SFin (L : ℕ) : Finset (GSub L) := by
  classical
  exact Finset.univ.image (genG L)

private lemma mem_SFin_iff (L : ℕ) (s : GSub L) : s ∈ SFin L ↔ ∃ c : Letter, genG L c = s := by
  unfold SFin
  simp

private lemma SFin_card (L : ℕ) (hL : 1 ≤ L) : (SFin L).card = 4 := by
  classical
  unfold SFin
  rw [Finset.card_image_of_injective _ (genG_injective L hL), Finset.card_univ]
  decide

private lemma one_not_mem_SFin (L : ℕ) : (1 : GSub L) ∉ SFin L := by
  rw [mem_SFin_iff]
  rintro ⟨c, hc⟩
  have hz : zOf c = (1 : Multiplicative ℤ) := congrArg (fun g : GSub L => g.1.2) hc
  rcases c with ⟨g, b⟩
  cases b <;> simp [zOf] at hz

private lemma SFin_symm (L : ℕ) : ∀ s ∈ SFin L, s⁻¹ ∈ SFin L := by
  intro s hs
  rw [mem_SFin_iff] at hs ⊢
  rcases hs with ⟨c, rfl⟩
  exact ⟨invLetter c, genG_inv L c⟩

private lemma mem_ball_of_mem_SFin (L : ℕ) : ∀ x : GSub L, ∃ n, x ∈ ball (SFin L) n := by
  intro x
  have hx_mem : x ∈ Subgroup.closure (SFin L : Set (GSub L)) := by
    have hx := x.2
    refine Subgroup.closure_induction
      (p := fun y hy => (⟨y, hy⟩ : GSub L) ∈ Subgroup.closure (SFin L : Set (GSub L)))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨c, rfl⟩
      exact Subgroup.subset_closure (Finset.mem_coe.mpr ((mem_SFin_iff L _).mpr ⟨c, rfl⟩))
    · exact Subgroup.one_mem _
    · intro a b ha hb iha ihb
      exact Subgroup.mul_mem _ iha ihb
    · intro a ha iha
      exact Subgroup.inv_mem _ iha
  refine Subgroup.closure_induction
    (p := fun y _ => ∃ n, y ∈ ball (SFin L) n) ?_ ?_ ?_ ?_ hx_mem
  · intro s hs
    refine ⟨1, (mem_ball_succ (SFin L) 0 s).mpr (Or.inr ⟨1, (mem_ball_zero _ _).mpr rfl, s, hs, one_mul s⟩)⟩
  · exact ⟨0, (mem_ball_zero _ _).mpr rfl⟩
  · rintro a b _ _ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have hmul : ∀ k, ∀ u v : GSub L, u ∈ ball (SFin L) n₁ → v ∈ ball (SFin L) k →
        u * v ∈ ball (SFin L) (n₁ + k) := by
      intro k
      induction k with
      | zero =>
        intro u v hu hv
        rw [(mem_ball_zero _ _).mp hv, mul_one]
        exact hu
      | succ k ih =>
        intro u v hu hv
        rcases (mem_ball_succ _ _ _).mp hv with hv_k | ⟨y, hy, s, hs, rfl⟩
        · exact nested (SFin L) (Nat.le_succ _) (ih u v hu hv_k)
        · rw [← mul_assoc]
          exact (mem_ball_succ _ _ _).mpr (Or.inr ⟨u * y, ih u y hu hy, s, hs, rfl⟩)
    exact ⟨n₁ + n₂, hmul n₂ a b hn₁ hn₂⟩
  · rintro a _ ⟨n, hn⟩
    have hinv : ∀ k, ∀ u : GSub L, u ∈ ball (SFin L) k → u⁻¹ ∈ ball (SFin L) k := by
      intro k
      induction k with
      | zero =>
        intro u hu
        rw [(mem_ball_zero _ _).mp hu, inv_one]
        exact (mem_ball_zero _ _).mpr rfl
      | succ k ih =>
        intro u hu
        rcases (mem_ball_succ _ _ _).mp hu with hu_k | ⟨y, hy, s, hs, rfl⟩
        · exact nested (SFin L) (Nat.le_succ _) (ih u hu_k)
        · rw [mul_inv_rev]
          have hs_inv : s⁻¹ ∈ SFin L := SFin_symm L s hs
          have hmul_left : ∀ m, ∀ v : GSub L, v ∈ ball (SFin L) m →
              s⁻¹ * v ∈ ball (SFin L) (m + 1) := by
            intro m
            induction m with
            | zero =>
              intro v hv
              rw [(mem_ball_zero _ _).mp hv, mul_one]
              exact (mem_ball_succ _ _ _).mpr
                (Or.inr ⟨1, (mem_ball_zero _ _).mpr rfl, s⁻¹, hs_inv, one_mul _⟩)
            | succ m ihm =>
              intro v hv
              rcases (mem_ball_succ _ _ _).mp hv with hv_m | ⟨z, hz, t, ht, rfl⟩
              · exact nested (SFin L) (Nat.le_succ _) (ihm v hv_m)
              · rw [← mul_assoc]
                exact (mem_ball_succ _ _ _).mpr (Or.inr ⟨s⁻¹ * z, ihm z hz, t, ht, rfl⟩)
          exact hmul_left k y⁻¹ (ih y hy)
    exact ⟨n, hinv n a hn⟩

private lemma finiteByZ_GSub (L : ℕ) : finiteByZ (GSub L) := by
  let π : GSub L →* Multiplicative ℤ :=
    (MonoidHom.snd (Equiv.Perm (RedWord L)) (Multiplicative ℤ)).comp (GSub L).subtype
  refine ⟨π, ?_, ?_⟩
  · intro z
    let zInt : ℤ := Multiplicative.toAdd z
    refine ⟨(genG L (false, true)) ^ zInt, ?_⟩
    rw [map_zpow]
    have h1 : π (genG L (false, true)) = Multiplicative.ofAdd (1 : ℤ) := rfl
    rw [h1, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]
    exact ofAdd_toAdd z
  · have _ : Finite (Equiv.Perm (RedWord L)) := by
      have _ := finite_redWord L
      infer_instance
    refine Set.Finite.of_finite_image (f := fun g : GSub L => g.1.1) (Set.toFinite _) ?_
    intro g₁ hg₁ g₂ hg₂ hfst
    apply Subtype.ext
    have hz₁ : g₁.1.2 = 1 := hg₁
    have hz₂ : g₂.1.2 = 1 := hg₂
    exact Prod.ext hfst (hz₁.trans hz₂.symm)

private noncomputable def wordOf (L : ℕ) (g : GSub L) : List Letter :=
  (g.1.1 (nilWord L)).1

private lemma ball_word_eq (L : ℕ) :
    ∀ n ≤ L, ∀ g ∈ ball (SFin L) n,
      (wordOf L g).length ≤ n ∧ g.1 = evalAmb L (wordOf L g) := by
  intro n
  induction n with
  | zero =>
    intro _ g hg
    rw [(mem_ball_zero _ _).mp hg]
    exact ⟨le_rfl, rfl⟩
  | succ n ih =>
    intro hn g hg
    rcases (mem_ball_succ _ _ _).mp hg with hgn | ⟨u, hu, s, hs, rfl⟩
    · obtain ⟨hlen, heval⟩ := ih (by omega) g hgn
      exact ⟨hlen.trans (Nat.le_succ n), heval⟩
    · rcases (mem_SFin_iff L s).mp hs with ⟨c, rfl⟩
      obtain ⟨hu_len, hu_eval⟩ := ih (by omega) u hu
      have hu_red : isReduced (wordOf L u) := (u.1.1 (nilWord L)).2.2
      let w' := stepR (wordOf L u) c
      have hw'_red : isReduced w' := stepR_isReduced c hu_red
      have hw'_len : w'.length ≤ n + 1 := (stepR_length_le (wordOf L u) c).trans (Nat.succ_le_succ hu_len)
      have heval_us : (u * genG L c).1 = evalAmb L w' := by
        change u.1 * genAmb L c = evalAmb L w'
        rw [hu_eval, ← evalAmb_stepR]
      have hword_us : wordOf L (u * genG L c) = w' := by
        unfold wordOf
        rw [heval_us]
        exact evalPerm_nil L (hw'_len.trans hn) hw'_red
      rw [hword_us]
      exact ⟨hw'_len, heval_us⟩

private lemma finiteR_eq_one (r : ℕ) (hr : 0 < r) :
    let L := 2 * r + 2
    ∀ s ∈ SFin L, finiteR (SFin L) 1 s r = 1 := by
  classical
  intro L s hs
  have hL_ge : 1 ≤ L := by omega
  have hr_le_L : r ≤ L := by omega
  have hr1_le_L : r + 1 ≤ L := by omega
  have hs_ne_one : s ≠ 1 := fun h => one_not_mem_SFin L (h ▸ hs)
  have h1_ball : (1 : GSub L) ∈ ball (SFin L) r :=
    nested (SFin L) (Nat.zero_le r) ((mem_ball_zero _ _).mpr rfl)
  have hs_ball : s ∈ ball (SFin L) r := by
    have hs1 : s ∈ ball (SFin L) 1 :=
      (mem_ball_succ _ _ _).mpr (Or.inr ⟨1, (mem_ball_zero _ _).mpr rfl, s, hs, one_mul s⟩)
    exact nested (SFin L) hr hs1
  let f₀ : Current (GSub L) := Finsupp.single (1, s) (1 : ℝ) - Finsupp.single (s, 1) (1 : ℝ)
  have hf₀_apply : ∀ a b : GSub L, f₀ (a, b) = (if (a, b) = (1, s) then 1 else 0) -
      (if (a, b) = (s, 1) then 1 else 0) := by
    intro a b
    simp [f₀, Finsupp.single_apply, eq_comm]
  have hf₀_supp_sub : f₀.support ⊆ {(1, s), (s, 1)} := by
    intro e he
    have hne : f₀ e ≠ 0 := Finsupp.mem_support_iff.mp he
    rcases e with ⟨a, b⟩
    rw [hf₀_apply] at hne
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2] at hne
  have hpair_ne : ((1 : GSub L), s) ≠ (s, 1) := fun h => hs_ne_one (Prod.mk.inj h).1.symm
  have hf₀_unit : unitFlow (SFin L) 1 s f₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      rw [hf₀_apply, hf₀_apply]
      have h1 : ((a, b) = (1, s)) ↔ ((b, a) = (s, 1)) := by simp [Prod.ext_iff, and_comm]
      have h2 : ((a, b) = (s, 1)) ↔ ((b, a) = (1, s)) := by simp [Prod.ext_iff, and_comm]
      simp only [h1, h2]
      ring
    · intro e he
      rcases Finset.mem_insert.mp (hf₀_supp_sub he) with rfl | he'
      · simpa using hs
      · rw [Finset.mem_singleton.mp he']
        simpa using SFin_symm L s hs
    · intro v
      unfold net
      rw [Finsupp.sum_of_support_subset f₀ hf₀_supp_sub _ (fun _ _ => by simp)]
      rw [Finset.sum_pair hpair_ne, hf₀_apply, hf₀_apply]
      simp only [↓reduceIte, hpair_ne, hpair_ne.symm, sub_zero, zero_sub]
      by_cases hv1 : v = 1
      · subst hv1; simp [hs_ne_one, hs_ne_one.symm]
      · by_cases hvs : v = s
        · subst hvs; simp [hs_ne_one, hs_ne_one.symm]
        · simp [hv1, hvs, Ne.symm hv1, Ne.symm hvs]
  have hf₀_fits : fits f₀ (ball (SFin L) r) := by
    intro e he
    rcases Finset.mem_insert.mp (hf₀_supp_sub he) with rfl | he'
    · exact ⟨h1_ball, hs_ball⟩
    · rw [Finset.mem_singleton.mp he']
      exact ⟨hs_ball, h1_ball⟩
  have hf₀_energy : energy f₀ = 1 := by
    unfold energy
    rw [Finsupp.sum_of_support_subset f₀ hf₀_supp_sub _ (fun _ _ => by simp)]
    rw [Finset.sum_pair hpair_ne, hf₀_apply, hf₀_apply]
    simp only [↓reduceIte, hpair_ne, hpair_ne.symm]
    norm_num
  have hmem_one : (1 : ℝ) ∈ energies (SFin L) 1 s (fun f => fits f (ball (SFin L) r)) :=
    ⟨f₀, hf₀_unit, hf₀_fits, hf₀_energy⟩
  rcases (mem_SFin_iff L s).mp hs with ⟨c₀, rfl⟩
  let A : Finset (GSub L) := (ball (SFin L) r).filter fun g => (wordOf L g).head? ≠ some c₀
  have h1_A : (1 : GSub L) ∈ A := by
    refine Finset.mem_filter.mpr ⟨h1_ball, ?_⟩
    change ([] : List Letter).head? ≠ some c₀
    simp
  have hs_not_A : genG L c₀ ∉ A := by
    intro hmem
    have hne := (Finset.mem_filter.mp hmem).2
    apply hne
    have hword_s : wordOf L (genG L c₀) = [c₀] := by
      unfold wordOf
      exact genPerm_apply_of_le L c₀ (nilWord L) (by simpa [nilWord, stepL] using hL_ge)
    rw [hword_s]
    rfl
  have hcut_unique : ∀ u v : GSub L, u ∈ A → v ∈ ball (SFin L) r → v ∉ A →
      u⁻¹ * v ∈ SFin L → u = 1 ∧ v = genG L c₀ := by
    intro u v hu hv hv_notA huv
    rcases (mem_SFin_iff L _).mp huv with ⟨c, hc⟩
    have hv_eq : v = u * genG L c := by rw [hc, mul_inv_cancel_left]
    have hu_ball : u ∈ ball (SFin L) r := (Finset.mem_filter.mp hu).1
    have hu_head : (wordOf L u).head? ≠ some c₀ := (Finset.mem_filter.mp hu).2
    have hv_head : (wordOf L v).head? = some c₀ := by
      by_contra hne
      exact hv_notA (Finset.mem_filter.mpr ⟨hv, hne⟩)
    obtain ⟨hu_len, hu_eval⟩ := ball_word_eq L r hr_le_L u hu_ball
    have hu_red : isReduced (wordOf L u) := (u.1.1 (nilWord L)).2.2
    have hstep_red : isReduced (stepR (wordOf L u) c) := stepR_isReduced c hu_red
    have hstep_len : (stepR (wordOf L u) c).length ≤ L :=
      ((stepR_length_le (wordOf L u) c).trans (Nat.succ_le_succ hu_len)).trans hr1_le_L
    have hv_word : wordOf L v = stepR (wordOf L u) c := by
      rw [hv_eq]
      unfold wordOf
      have h1 : (u * genG L c).1 = evalAmb L (stepR (wordOf L u) c) := by
        change u.1 * genAmb L c = evalAmb L (stepR (wordOf L u) c)
        rw [hu_eval, ← evalAmb_stepR]
      rw [h1]
      exact evalPerm_nil L hstep_len hstep_red
    rw [hv_word] at hv_head
    obtain ⟨hwu_nil, hc_eq⟩ := stepR_head_change (wordOf L u) c c₀ hu_head hv_head
    subst hc_eq
    have hu_one : u = 1 := by
      apply Subtype.ext
      rw [hu_eval, hwu_nil]
      rfl
    exact ⟨hu_one, by rw [hv_eq, hu_one, one_mul]⟩
  refine le_antisymm (csInf_le (bounded _ _ _ _) hmem_one) (le_csInf ⟨1, hmem_one⟩ ?_)
  rintro t ⟨f, ⟨hf_anti, hf_supp, hf_net⟩, hf_fits, rfl⟩
  have hsum_A : ∑ u ∈ A, net f u = 1 := by
    have hterm : ∀ u ∈ A, net f u = if u = 1 then (1 : ℝ) else 0 := by
      intro u hu
      rw [hf_net u]
      have hne : u ≠ genG L c₀ := fun h => hs_not_A (h ▸ hu)
      simp [hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos h1_A]
  have hsum_cut : ∑ u ∈ A, net f u = f (1, genG L c₀) := by
    have hnet_eq : ∀ u ∈ A, net f u = ∑ e ∈ f.support, if e.1 = u then f e else 0 := by
      intro u _
      unfold net Finsupp.sum
      refine Finset.sum_congr rfl fun e _ => by split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl hnet_eq, Finset.sum_comm]
    have hinner : ∀ e ∈ f.support, (∑ u ∈ A, if e.1 = u then f e else 0) = if e.1 ∈ A then f e else 0 := by
      intro e _
      rw [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl hinner]
    let E_in : Finset (GSub L × GSub L) := f.support.filter fun e => e.1 ∈ A ∧ e.2 ∈ A
    let E_out : Finset (GSub L × GSub L) := f.support.filter fun e => e.1 ∈ A ∧ e.2 ∉ A
    have hsplit : (∑ e ∈ f.support, if e.1 ∈ A then f e else 0) =
        (∑ e ∈ E_in, f e) + (∑ e ∈ E_out, f e) := by
      rw [← Finset.sum_filter]
      have hunion : f.support.filter (fun e => e.1 ∈ A) = E_in ∪ E_out := by
        ext e; simp only [E_in, E_out, Finset.mem_filter, Finset.mem_union]; tauto
      have hdisj : Disjoint E_in E_out := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit]
    have hEin_zero : ∑ e ∈ E_in, f e = 0 := by
      have hneg : ∑ e ∈ E_in, f e = -∑ e ∈ E_in, f e := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨he_supp, h1, h2⟩
          refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, h2, h1⟩
          rw [hf_anti e.2 e.1]
          exact neg_ne_zero.mpr (Finsupp.mem_support_iff.mp he_supp)
        · intro e₁ _ e₂ _ h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext h2 h1
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨he_supp, h1, h2⟩
          refine ⟨(e.2, e.1), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, h2, h1⟩, rfl⟩
          rw [hf_anti e.2 e.1]
          exact neg_ne_zero.mpr (Finsupp.mem_support_iff.mp he_supp)
        · intro e _
          exact hf_anti e.1 e.2
      linarith
    have hEout_sub : E_out ⊆ {(1, genG L c₀)} := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_supp, h1, h2⟩
      have hfits := hf_fits e he_supp
      have hstep := hf_supp e he_supp
      obtain ⟨hu1, hv1⟩ := hcut_unique e.1 e.2 h1 hfits.2 h2 hstep
      exact Finset.mem_singleton.mpr (Prod.ext hu1 hv1)
    rw [hEin_zero, zero_add]
    by_cases hmem : ((1 : GSub L), genG L c₀) ∈ E_out
    · have hEq : E_out = {(1, genG L c₀)} :=
        Finset.Subset.antisymm hEout_sub (Finset.singleton_subset_iff.mpr hmem)
      rw [hEq, Finset.sum_singleton]
    · have hEq : E_out = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have he1 : e = (1, genG L c₀) := Finset.mem_singleton.mp (hEout_sub he)
        exact hmem (he1 ▸ he)
      have hf1s_zero : f (1, genG L c₀) = 0 := by
        by_contra hne
        exact hmem (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, h1_A, hs_not_A⟩)
      rw [hEq, Finset.sum_empty, hf1s_zero]
  have hf1s : f (1, genG L c₀) = 1 := hsum_cut.symm.trans hsum_A
  have hfs1 : f (genG L c₀, 1) = -1 := by rw [hf_anti, hf1s]
  have h1s_supp : ((1 : GSub L), genG L c₀) ∈ f.support :=
    Finsupp.mem_support_iff.mpr (by rw [hf1s]; norm_num)
  have hs1_supp : (genG L c₀, (1 : GSub L)) ∈ f.support :=
    Finsupp.mem_support_iff.mpr (by rw [hfs1]; norm_num)
  have hpair_sub : ({((1 : GSub L), genG L c₀), (genG L c₀, 1)} : Finset (GSub L × GSub L)) ⊆ f.support := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact h1s_supp
    · rw [Finset.mem_singleton.mp he']; exact hs1_supp
  unfold energy Finsupp.sum
  have hle_sum : (f (1, genG L c₀)) ^ 2 + (f (genG L c₀, 1)) ^ 2 ≤ ∑ e ∈ f.support, (f e) ^ 2 := by
    rw [← Finset.sum_pair hpair_ne (f := fun e => (f e) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ => sq_nonneg _
  rw [hf1s, hfs1] at hle_sum
  linarith

private lemma main_H1 : OMA.Root_mo_195557_R1.H1 := by
  intro r hr
  let L : ℕ := 2 * r + 2
  refine ⟨GSub L, inferInstance, SFin L,
    ⟨one_not_mem_SFin L, SFin_symm L, mem_ball_of_mem_SFin L⟩,
    SFin_card L (by omega), finiteByZ_GSub L, finiteR_eq_one r hr⟩

end OMA.Proof_mo_195557_R1_H1

namespace OMA.Proof_mo_195557_R1_H2

open OMA.S_mo_195557 OMA.Root_mo_195557_R1

private lemma freeR_nonneg_of_mem {G : Type} [Group G] (S : Finset G) (hm : marking S)
    (u v : G) (huv : u⁻¹ * v ∈ S) : 0 ≤ freeR S u v := by
  classical
  have huv_ne : u ≠ v := by
    intro h; subst h; rw [inv_mul_cancel] at huv; exact hm.1 huv
  let f₀ : Current G := Finsupp.single (u, v) (1 : ℝ) - Finsupp.single (v, u) (1 : ℝ)
  have hf₀_apply : ∀ a b : G, f₀ (a, b) = (if (a, b) = (u, v) then 1 else 0) -
      (if (a, b) = (v, u) then 1 else 0) := by
    intro a b; simp [f₀, Finsupp.single_apply, eq_comm]
  have hf₀_supp : f₀.support ⊆ {(u, v), (v, u)} := by
    intro e he
    have hne : f₀ e ≠ 0 := Finsupp.mem_support_iff.mp he
    rcases e with ⟨a, b⟩
    rw [hf₀_apply] at hne
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2] at hne
  have hpair_ne : (u, v) ≠ (v, u) := fun h => huv_ne (Prod.mk.inj h).1
  have hne : (energies S u v fun _ => True).Nonempty := by
    refine ⟨energy f₀, f₀, ⟨?_, ?_, ?_⟩, trivial, rfl⟩
    · intro a b
      rw [hf₀_apply, hf₀_apply]
      have h1 : ((a, b) = (u, v)) ↔ ((b, a) = (v, u)) := by simp [Prod.ext_iff, and_comm]
      have h2 : ((a, b) = (v, u)) ↔ ((b, a) = (u, v)) := by simp [Prod.ext_iff, and_comm]
      simp only [h1, h2]; ring
    · intro e he
      rcases Finset.mem_insert.mp (hf₀_supp he) with rfl | he'
      · exact huv
      · rw [Finset.mem_singleton.mp he']
        have hinv : (u⁻¹ * v)⁻¹ ∈ S := hm.2.1 _ huv
        simpa [mul_inv_rev] using hinv
    · intro w
      unfold net
      rw [Finsupp.sum_of_support_subset f₀ hf₀_supp _ (fun _ _ => by simp)]
      rw [Finset.sum_pair hpair_ne, hf₀_apply, hf₀_apply]
      simp only [↓reduceIte, hpair_ne, hpair_ne.symm, sub_zero, zero_sub]
      by_cases hwu : w = u
      · subst hwu; simp [huv_ne, huv_ne.symm]
      · by_cases hwv : w = v
        · subst hwv; simp [huv_ne, huv_ne.symm]
        · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
  refine le_csInf hne ?_
  rintro _ ⟨f, -, -, rfl⟩
  unfold energy Finsupp.sum
  positivity

private lemma freeR_mul_left {G : Type} [Group G] (S : Finset G) (g x y : G) :
    freeR S (g * x) (g * y) = freeR S x y := by
  classical
  let eL : (G × G) ≃ (G × G) :=
    { toFun := fun p => (g * p.1, g * p.2)
      invFun := fun p => (g⁻¹ * p.1, g⁻¹ * p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  have hshift : ∀ (h : G) (a b : G) (f : Current G),
      unitFlow S a b f →
        ∃ f' : Current G, unitFlow S (h * a) (h * b) f' ∧ energy f' = energy f := by
    intro h a b f ⟨hf_anti, hf_supp, hf_net⟩
    let eH : (G × G) ≃ (G × G) :=
      { toFun := fun p => (h * p.1, h * p.2)
        invFun := fun p => (h⁻¹ * p.1, h⁻¹ * p.2)
        left_inv := fun ⟨u, v⟩ => by simp
        right_inv := fun ⟨u, v⟩ => by simp }
    let f' : Current G := f.equivMapDomain eH
    have hf'_apply : ∀ u v : G, f' (u, v) = f (h⁻¹ * u, h⁻¹ * v) := fun u v =>
      Finsupp.equivMapDomain_apply eH f (u, v)
    refine ⟨f', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u v
      rw [hf'_apply, hf'_apply, hf_anti]
    · intro p hp
      have hne : f' p ≠ 0 := Finsupp.mem_support_iff.mp hp
      rcases p with ⟨u, v⟩
      rw [hf'_apply] at hne
      have hmem : (h⁻¹ * u, h⁻¹ * v) ∈ f.support := Finsupp.mem_support_iff.mpr hne
      have hs := hf_supp _ hmem
      simpa [mul_inv_rev, mul_assoc] using hs
    · intro w
      have hnet1 : net f' w = net f (h⁻¹ * w) := by
        unfold net
        rw [Finsupp.sum_equivMapDomain]
        refine Finsupp.sum_congr fun p _ => ?_
        have heq : (h * p.1 = w) ↔ (p.1 = h⁻¹ * w) := by
          constructor
          · intro hp; rw [← hp, inv_mul_cancel_left]
          · intro hp; rw [hp, mul_inv_cancel_left]
        by_cases hcond : p.1 = h⁻¹ * w
        · simp [eH, hcond]
        · simp [eH, hcond, mt heq.mp hcond]
      rw [hnet1, hf_net (h⁻¹ * w)]
      have h1 : (h⁻¹ * w = a) ↔ (w = h * a) := by
        constructor
        · intro hw; rw [← hw, mul_inv_cancel_left]
        · intro hw; rw [hw, inv_mul_cancel_left]
      have h2 : (h⁻¹ * w = b) ↔ (w = h * b) := by
        constructor
        · intro hw; rw [← hw, mul_inv_cancel_left]
        · intro hw; rw [hw, inv_mul_cancel_left]
      simp only [h1, h2]
    · unfold energy
      congr 1
      rw [Finsupp.sum_equivMapDomain]
  have hsets : energies S (g * x) (g * y) (fun _ => True) = energies S x y (fun _ => True) := by
    ext t
    constructor
    · rintro ⟨f, hf, -, rfl⟩
      obtain ⟨f', hf', he⟩ := hshift g⁻¹ (g * x) (g * y) f hf
      rw [inv_mul_cancel_left, inv_mul_cancel_left] at hf'
      exact ⟨f', hf', trivial, he⟩
    · rintro ⟨f, hf, -, rfl⟩
      obtain ⟨f', hf', he⟩ := hshift g x y f hf
      exact ⟨f', hf', trivial, he⟩
  unfold freeR
  rw [hsets]

open Classical in
private lemma foster_finite_bound {G : Type} [Group G] (S : Finset G) (hm : marking S)
    (V : Finset G) :
    (∑ u ∈ V, ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0) ≤ 2 * (V.card : ℝ) := by
  let E := EuclideanSpace ℝ V
  let adj : V → V → Prop := fun u v => u.1⁻¹ * v.1 ∈ S
  have hadj_symm : ∀ u v : V, adj u v ↔ adj v u := by
    intro u v
    constructor
    · intro h
      have hinv := hm.2.1 _ h
      simpa [adj, mul_inv_rev] using hinv
    · intro h
      have hinv := hm.2.1 _ h
      simpa [adj, mul_inv_rev] using hinv
  let L : E →ₗ[ℝ] E :=
    { toFun := fun φ => (WithLp.equiv 2 (V → ℝ)).symm fun u =>
        ∑ v : V, if adj u v then φ u - φ v else 0
      map_add' := fun φ ψ => by
        ext u
        change (∑ v : V, if adj u v then (φ u + ψ u) - (φ v + ψ v) else 0) =
          (∑ v : V, if adj u v then φ u - φ v else 0) + (∑ v : V, if adj u v then ψ u - ψ v else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      map_smul' := fun r φ => by
        ext u
        change (∑ v : V, if adj u v then r * φ u - r * φ v else 0) =
          r * (∑ v : V, if adj u v then φ u - φ v else 0)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring }
  have hL_apply : ∀ (φ : E) (u : V), (L φ) u = ∑ v : V, if adj u v then φ u - φ v else 0 :=
    fun _ _ => rfl
  have hquad : ∀ φ ψ : E,
      inner ℝ φ (L ψ) = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if adj u v then (φ u - φ v) * (ψ u - ψ v) else 0 := by
    intro φ ψ
    have hinner : inner ℝ φ (L ψ) = ∑ u : V, (L ψ u) * (φ u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    have hsum1 : ∑ u : V, (L ψ u) * (φ u) =
        ∑ u : V, ∑ v : V, if adj u v then φ u * (ψ u - ψ v) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hL_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hsum2 : ∑ u : V, ∑ v : V, (if adj u v then φ u * (ψ u - ψ v) else 0) =
        ∑ u : V, ∑ v : V, if adj u v then (-φ v) * (ψ u - ψ v) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : adj u v
      · rw [if_pos ((hadj_symm u v).mp h), if_pos h]; ring
      · rw [if_neg (mt (hadj_symm v u).mp h), if_neg h]
    have hadd : (∑ u : V, ∑ v : V, if adj u v then (φ u - φ v) * (ψ u - ψ v) else 0) =
        2 * inner ℝ φ (L ψ) := by
      rw [hinner, hsum1, two_mul]
      nth_rw 2 [hsum2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    linarith
  have hL_symm : L.IsSymmetric := by
    intro φ ψ
    rw [real_inner_comm, hquad ψ φ, hquad φ ψ]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hker_edge : ∀ φ : E, L φ = 0 → ∀ u v : V, adj u v → φ u = φ v := by
    intro φ hφ0 u v huv
    have hq : ∑ a : V, ∑ b : V, (if adj a b then (φ a - φ b) ^ 2 else 0) = 0 := by
      have h1 := hquad φ φ
      rw [hφ0, inner_zero_right] at h1
      have h2 : ∑ a : V, ∑ b : V, (if adj a b then (φ a - φ b) * (φ a - φ b) else 0) = 0 := by
        linarith
      simpa [sq] using h2
    have hnn_outer : ∀ a ∈ (Finset.univ : Finset V),
        0 ≤ ∑ b : V, if adj a b then (φ a - φ b) ^ 2 else 0 := fun a _ =>
      Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_outer).mp hq u (Finset.mem_univ u)
    have hnn_inner : ∀ b ∈ (Finset.univ : Finset V),
        0 ≤ if adj u b then (φ u - φ b) ^ 2 else 0 := fun b _ => by split_ifs <;> positivity
    have hab0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_inner).mp ha0 v (Finset.mem_univ v)
    rw [if_pos huv] at hab0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hab0)
  have hdim : Module.finrank ℝ E = Fintype.card V := finrank_euclideanSpace
  let e : OrthonormalBasis (Fin (Fintype.card V)) ℝ E := hL_symm.eigenvectorBasis hdim
  let lam : Fin (Fintype.card V) → ℝ := hL_symm.eigenvalues hdim
  have he_eig : ∀ k, L (e k) = lam k • e k := hL_symm.apply_eigenvectorBasis hdim
  have he_norm : ∀ k, inner ℝ (e k) (e k) = 1 := fun k => by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]
  have hfreeR_le : ∀ u v : V, adj u v →
      freeR S u.1 v.1 ≤ ∑ k : Fin (Fintype.card V),
        if lam k = 0 then 0 else (lam k)⁻¹ * (e k u - e k v) ^ 2 := by
    intro u v huv
    let b : E := EuclideanSpace.single u (1 : ℝ) - EuclideanSpace.single v (1 : ℝ)
    have hb_inner : ∀ x : E, inner ℝ x b = x u - x v := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [b, dotProduct, sub_mul, Finset.sum_sub_distrib]
    let φ : E := ∑ k : Fin (Fintype.card V),
      (if lam k = 0 then 0 else (lam k)⁻¹ * inner ℝ (e k) b) • e k
    have hLφ : L φ = b := by
      have h1 : L φ = ∑ k : Fin (Fintype.card V), (inner ℝ (e k) b) • e k := by
        simp only [φ, map_sum, map_smul, he_eig, smul_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : lam k = 0
        · have hLe0 : L (e k) = 0 := by rw [he_eig k, hk, zero_smul]
          have hconst := hker_edge (e k) hLe0 u v huv
          have hzero : inner ℝ (e k) b = 0 := by rw [hb_inner, hconst, sub_self]
          simp [hk, hzero]
        · rw [if_neg hk]
          congr 1
          field_simp [hk]
      rw [h1]
      exact e.sum_repr' b
    -- Build finite current f on V × V from potential φ
    let valFn : G × G → ℝ := fun p =>
      if h1 : p.1 ∈ V then
        if h2 : p.2 ∈ V then
          if adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ then φ ⟨p.1, h1⟩ - φ ⟨p.2, h2⟩ else 0
        else 0
      else 0
    let f : Current G := Finsupp.onFinset (V ×ˢ V) valFn (by
      intro p hp
      refine Finset.mem_product.mpr ?_
      by_contra hnot
      apply hp
      dsimp only [valFn]
      by_cases h1 : p.1 ∈ V
      · have h2 : p.2 ∉ V := fun h2 => hnot ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1])
    have hf_apply : ∀ a b' : G, f (a, b') = valFn (a, b') := fun _ _ => rfl
    have hf_supp_sub : f.support ⊆ V ×ˢ V := Finsupp.support_onFinset_subset
    have hf_unit : unitFlow S u.1 v.1 f := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b'
        rw [hf_apply, hf_apply]
        dsimp only [valFn]
        by_cases ha : a ∈ V
        · by_cases hb' : b' ∈ V
          · simp only [dif_pos ha, dif_pos hb', hadj_symm ⟨b', hb'⟩ ⟨a, ha⟩]
            split_ifs <;> ring
          · simp [ha, hb']
        · simp [ha]
      · intro p hp
        have hne : f p ≠ 0 := Finsupp.mem_support_iff.mp hp
        rcases p with ⟨a, b'⟩
        rw [hf_apply] at hne
        dsimp only [valFn] at hne
        by_cases ha : a ∈ V
        · by_cases hb' : b' ∈ V
          · simp only [dif_pos ha, dif_pos hb'] at hne
            by_cases hstep : adj ⟨a, ha⟩ ⟨b', hb'⟩
            · exact hstep
            · simp [hstep] at hne
          · simp [ha, hb'] at hne
        · simp [ha] at hne
      · intro w
        unfold net
        rw [Finsupp.sum_of_support_subset f hf_supp_sub _ (fun _ _ => by simp)]
        rw [Finset.sum_product]
        have houter : ∀ a ∈ V, (∑ b' ∈ V, if a = w then f (a, b') else 0) =
            if a = w then ∑ b' ∈ V, f (a, b') else 0 := by
          intro a _; split_ifs <;> simp
        rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq']
        by_cases hw : w ∈ V
        · rw [if_pos hw]
          have hsum_L : ∑ b' ∈ V, f (w, b') = (L φ) ⟨w, hw⟩ := by
            rw [hL_apply, ← Finset.sum_attach V (fun b' => f (w, b'))]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [hf_apply]
            simp [valFn, hw, b'.2]
          rw [hsum_L, hLφ]
          have hb_val : b ⟨w, hw⟩ = (if w = u.1 then (1 : ℝ) else 0) - (if w = v.1 then 1 else 0) := by
            simp only [b, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, Subtype.ext_iff, eq_comm]
          exact hb_val
        · rw [if_neg hw]
          have hne_u : w ≠ u.1 := fun h => hw (h ▸ u.2)
          have hne_v : w ≠ v.1 := fun h => hw (h ▸ v.2)
          simp [hne_u, hne_v]
    have hf_energy : energy f = ∑ k : Fin (Fintype.card V),
        if lam k = 0 then 0 else (lam k)⁻¹ * (e k u - e k v) ^ 2 := by
      have hE1 : energy f = inner ℝ φ (L φ) := by
        unfold energy
        rw [Finsupp.sum_of_support_subset f hf_supp_sub _ (fun _ _ => by simp)]
        rw [Finset.sum_product, hquad φ φ]
        have hsq : ∑ a ∈ V, ∑ b' ∈ V, (f (a, b')) ^ 2 =
            ∑ a : V, ∑ b' : V, if adj a b' then (φ a - φ b') * (φ a - φ b') else 0 := by
          rw [← Finset.sum_attach V]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_attach V]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [hf_apply]
          simp only [valFn, dif_pos a.2, dif_pos b'.2]
          split_ifs <;> ring
        rw [hsq]
        ring
      rw [hE1, hLφ]
      dsimp only [φ]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, hb_inner (e k)]
      split_ifs <;> ring
    exact (csInf_le (bounded S u.1 v.1 _) ⟨f, hf_unit, trivial, hf_energy⟩)
  -- Sum the Foster bound over all directed edges in V
  calc (∑ u ∈ V, ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0)
      = ∑ u : V, ∑ v : V, if adj u v then freeR S u.1 v.1 else 0 := by
        rw [← Finset.sum_attach V]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_attach V]
        rfl
    _ ≤ ∑ u : V, ∑ v : V, if adj u v then
          (∑ k : Fin (Fintype.card V), if lam k = 0 then 0 else (lam k)⁻¹ * (e k u - e k v) ^ 2)
        else 0 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        split_ifs with h
        · exact hfreeR_le u v h
        · exact le_rfl
    _ = ∑ k : Fin (Fintype.card V),
          if lam k = 0 then 0 else
            (lam k)⁻¹ * (∑ u : V, ∑ v : V, if adj u v then (e k u - e k v) ^ 2 else 0) := by
        have hmove : ∀ u v : V,
            (if adj u v then
              (∑ k : Fin (Fintype.card V), if lam k = 0 then 0 else (lam k)⁻¹ * (e k u - e k v) ^ 2)
            else 0) =
            ∑ k : Fin (Fintype.card V),
              if lam k = 0 then 0 else if adj u v then (lam k)⁻¹ * (e k u - e k v) ^ 2 else 0 := by
          intro u v
          split_ifs with h
          · rfl
          · simp
        simp_rw [hmove]
        rw [Finset.sum_comm]
        trans (∑ u : V, ∑ k : Fin (Fintype.card V), ∑ v : V,
            if lam k = 0 then 0 else if adj u v then (lam k)⁻¹ * (e k u - e k v) ^ 2 else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : lam k = 0
          · simp [hk]
          · simp only [hk, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> ring
    _ = ∑ k : Fin (Fintype.card V), if lam k = 0 then 0 else (2 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : lam k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          have hq := hquad (e k) (e k)
          rw [he_eig k, real_inner_smul_right, he_norm k, mul_one] at hq
          have hsum_eq : (∑ u : V, ∑ v : V, if adj u v then (e k u - e k v) ^ 2 else 0) =
              2 * lam k := by
            have h1 : (∑ u : V, ∑ v : V, if adj u v then (e k u - e k v) * (e k u - e k v) else 0) =
                2 * lam k := by linarith
            simpa [sq] using h1
          rw [hsum_eq]
          field_simp [hk]
    _ ≤ ∑ _k : Fin (Fintype.card V), (2 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs <;> norm_num
    _ = 2 * (V.card : ℝ) := by
        simp [Fintype.card_coe, mul_comm]

private lemma main_H2 : OMA.Root_mo_195557_R1.H2 := by
  classical
  intro G _ S hm hZ
  rcases hZ with ⟨π, hπ_surj, hker_fin⟩
  let h : G → ℤ := fun g => Multiplicative.toAdd (π g)
  have hh_mul : ∀ a b : G, h (a * b) = h a + h b := fun a b => by
    simp only [h, map_mul, toAdd_mul]
  obtain ⟨t, ht⟩ := hπ_surj (Multiplicative.ofAdd (1 : ℤ))
  have hht : h t = 1 := by simp [h, ht]
  have hht_zpow : ∀ m : ℤ, h (t ^ m) = m := fun m => by
    simp [h, map_zpow, ht, toAdd_ofAdd]
  let K : Finset G := hker_fin.toFinset
  have hK_mem : ∀ g : G, g ∈ K ↔ h g = 0 := by
    intro g
    simp only [K, Set.Finite.mem_toFinset, SetLike.mem_coe, MonoidHom.mem_ker, h]
    constructor
    · intro hg; rw [hg, toAdd_one]
    · intro hg
      have := congrArg Multiplicative.ofAdd hg
      simpa using this
  have hK_pos : 0 < K.card := Finset.card_pos.mpr ⟨1, (hK_mem 1).mpr (by simp [h])⟩
  let fiber : ℤ → Finset G := fun m => K.image (· * t ^ m)
  have hfiber_mem : ∀ (m : ℤ) (g : G), g ∈ fiber m ↔ h g = m := by
    intro m g
    simp only [fiber, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [hh_mul, (hK_mem k).mp hk, hht_zpow, zero_add]
    · intro hg
      refine ⟨g * (t ^ m)⁻¹, (hK_mem _).mpr ?_, inv_mul_cancel_right g (t ^ m)⟩
      rw [hh_mul, show h (t ^ m)⁻¹ = -m by
        have h1 := hh_mul (t ^ m) (t ^ m)⁻¹
        rw [mul_inv_cancel, show h 1 = 0 by simp [h], hht_zpow] at h1
        linarith, hg, add_neg_cancel]
  have hfiber_card : ∀ m : ℤ, (fiber m).card = K.card := fun m =>
    Finset.card_image_of_injective K (mul_left_injective (t ^ m))
  let D : ℕ := S.sup fun s => (h s).natAbs
  have hD_bound : ∀ s ∈ S, |(h s)| ≤ (D : ℤ) := by
    intro s hs
    have hle : (h s).natAbs ≤ D := Finset.le_sup (f := fun s => (h s).natAbs) hs
    have habs : |(h s)| = ((h s).natAbs : ℤ) := Int.abs_eq_natAbs (h s)
    rw [habs]
    exact Int.ofNat_le.mpr hle
  let Rsum : ℝ := ∑ s ∈ S, freeR S 1 s
  have hstrip_ineq : ∀ N : ℕ, 2 * D ≤ N →
      ((N + 1 - 2 * D : ℕ) : ℝ) * Rsum ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
    intro N hN
    let V : Finset G := (Finset.Icc (0 : ℤ) (N : ℤ)).biUnion fiber
    let I : Finset G := (Finset.Icc (D : ℤ) ((N : ℤ) - (D : ℤ))).biUnion fiber
    have hdisj : ∀ A : Finset ℤ, (A : Set ℤ).PairwiseDisjoint fiber := by
      intro A m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun g hg₁ hg₂ => hne ?_
      exact ((hfiber_mem m₁ g).mp hg₁).symm.trans ((hfiber_mem m₂ g).mp hg₂)
    have hV_card : V.card = (N + 1) * K.card := by
      rw [Finset.card_biUnion (hdisj _)]
      simp only [hfiber_card, Finset.sum_const, Int.card_Icc, sub_zero, smul_eq_mul]
      congr 1
    have hI_card : I.card = (N + 1 - 2 * D) * K.card := by
      rw [Finset.card_biUnion (hdisj _)]
      simp only [hfiber_card, Finset.sum_const, Int.card_Icc, smul_eq_mul]
      congr 1
      omega
    have hI_sub_V : I ⊆ V := by
      intro g hg
      rcases Finset.mem_biUnion.mp hg with ⟨m, hm, hgf⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgf⟩
    have hI_step : ∀ u ∈ I, ∀ s ∈ S, u * s ∈ V := by
      intro u hu s hs
      rcases Finset.mem_biUnion.mp hu with ⟨m, hm, huf⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      have hhu : h u = m := (hfiber_mem m u).mp huf
      have hhs := abs_le.mp (hD_bound s hs)
      refine Finset.mem_biUnion.mpr ⟨m + h s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact (hfiber_mem (m + h s) (u * s)).mpr (by rw [hh_mul, hhu])
    have hinner_le : ∀ u ∈ I, Rsum ≤ ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0 := by
      intro u hu
      have hR_eq : Rsum = ∑ s ∈ S, freeR S u (u * s) :=
        Finset.sum_congr rfl fun s _ => by rw [← freeR_mul_left S u 1 s, mul_one]
      rw [hR_eq]
      let T : Finset G := S.image (u * ·)
      have hT_sub : T ⊆ V := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨s, hs, rfl⟩
        exact hI_step u hu s hs
      have hT_sum : ∑ s ∈ S, freeR S u (u * s) = ∑ v ∈ T, if u⁻¹ * v ∈ S then freeR S u v else 0 := by
        rw [Finset.sum_image (fun s₁ _ s₂ _ h => mul_left_cancel h)]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp [hs]
      rw [hT_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun v _ _ => ?_
      split_ifs with hstep
      · exact freeR_nonneg_of_mem S hm u v hstep
      · exact le_rfl
    have hsum_I_le : (I.card : ℝ) * Rsum ≤ 2 * (V.card : ℝ) := by
      calc (I.card : ℝ) * Rsum
          = ∑ _u ∈ I, Rsum := by simp
        _ ≤ ∑ u ∈ I, ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0 :=
            Finset.sum_le_sum hinner_le
        _ ≤ ∑ u ∈ V, ∑ v ∈ V, if u⁻¹ * v ∈ S then freeR S u v else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hI_sub_V fun u _ _ =>
              Finset.sum_nonneg fun v _ => ?_
            split_ifs with hstep
            · exact freeR_nonneg_of_mem S hm u v hstep
            · exact le_rfl
        _ ≤ 2 * (V.card : ℝ) := foster_finite_bound S hm V
    rw [hI_card, hV_card, Nat.cast_mul, Nat.cast_mul] at hsum_I_le
    have hK_rpos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hK_pos
    nlinarith
  by_contra hgt
  push Not at hgt
  let δ : ℝ := Rsum - 2
  have hδ_pos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (D : ℝ) * Rsum) / δ)
  let N : ℕ := max (2 * D) N₀
  have h1 := hstrip_ineq N (le_max_left _ _)
  have hN_ge : (2 * (D : ℝ) * Rsum) / δ < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right _ _))
  have h2 : 2 * (D : ℝ) * Rsum < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN_ge
  have hsub_cast : ((N + 1 - 2 * D : ℕ) : ℝ) = (N : ℝ) + 1 - 2 * (D : ℝ) := by
    have hle : 2 * D ≤ N + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hsub_cast] at h1
  push_cast at h1
  have hR_eq : Rsum = 2 + δ := by simp [δ]
  nlinarith

end OMA.Proof_mo_195557_R1_H2

theorem OMA.solution : type_of% @OMA.S_mo_195557.main :=
  OMA.Root_mo_195557_R1.main OMA.Proof_mo_195557_R1_H1.main_H1 OMA.Proof_mo_195557_R1_H2.main_H2
