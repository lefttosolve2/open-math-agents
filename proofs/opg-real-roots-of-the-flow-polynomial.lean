import OMAStatements.S_opg_real_roots_of_the_flow_polynomial

/-!
Disproof of Welsh's conjecture on real roots of the flow polynomial
(opg-real-roots-of-the-flow-polynomial): we construct an explicit 56-vertex,
80-edge bridgeless multigraph G (an open generalized Petersen strip of jump 5
with an initial 6-vertex path and 25 uniform 6-slot slices), prove Tutte's
spanning-subgraph flow formula for arbitrary finite multigraphs, compute the
flow polynomial F_G via an exact 203-state (B_6) frontier dynamic program over
Polynomial Real, verify via kernel-checked integer arithmetic that
8^25 * F_G(33/8) < 0 while F_G(5) = nzFlowCount G 5 >= 0, and conclude by the
Intermediate Value Theorem that F_G has a real root x in [33/8, 5], hence x > 4.
-/

namespace FlowPolyDisproof

open Finset

-- ============================================================================
-- Section 1: Finite Multigraphs and Tutte's Spanning-Subgraph Flow Formula
-- ============================================================================

structure FinGraph where
  nV : ℕ
  nE : ℕ
  src : Fin nE → Fin nV
  tgt : Fin nE → Fin nV

def EdgeRel (G : FinGraph) (A : Finset (Fin G.nE)) (u v : Fin G.nV) : Prop :=
  ∃ e ∈ A, (G.src e = u ∧ G.tgt e = v) ∨ (G.src e = v ∧ G.tgt e = u)

def CompRel (G : FinGraph) (A : Finset (Fin G.nE)) : Fin G.nV → Fin G.nV → Prop :=
  Relation.EqvGen (EdgeRel G A)

def CompSetoid (G : FinGraph) (A : Finset (Fin G.nE)) : Setoid (Fin G.nV) where
  r := CompRel G A
  iseqv := Relation.EqvGen.is_equivalence _

noncomputable def compCount (G : FinGraph) (A : Finset (Fin G.nE)) : ℕ :=
  Nat.card (Quotient (CompSetoid G A))

lemma compRel_mono {G : FinGraph} {A B : Finset (Fin G.nE)} (hAB : A ⊆ B)
    {u v : Fin G.nV} (h : CompRel G A u v) : CompRel G B u v := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨e, he, h⟩
    exact Relation.EqvGen.rel x y ⟨e, hAB he, h⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma compRel_insert_iff {G : FinGraph} {A : Finset (Fin G.nE)} {e : Fin G.nE}
    {x y : Fin G.nV} :
    CompRel G (insert e A) x y ↔
      CompRel G A x y ∨
      (CompRel G A x (G.src e) ∧ CompRel G A y (G.tgt e)) ∨
      (CompRel G A x (G.tgt e) ∧ CompRel G A y (G.src e)) := by
  let R := CompRel G A
  let u := G.src e
  let w := G.tgt e
  have hRefl : ∀ a, R a a := fun a => Relation.EqvGen.refl a
  have hSymm : ∀ {a b}, R a b → R b a := fun h => Relation.EqvGen.symm _ _ h
  have hTrans : ∀ {a b c}, R a b → R b c → R a c := fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with ⟨e', he', h⟩
      rcases Finset.mem_insert.mp he' with rfl | heA
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hRefl _, hRefl _⟩)
        · exact Or.inr (Or.inr ⟨hRefl _, hRefl _⟩)
      · exact Or.inl (Relation.EqvGen.rel a b ⟨e', heA, h⟩)
    | refl a => exact Or.inl (hRefl a)
    | symm a b _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hSymm h)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
      · rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact Or.inl (hTrans h1 h2)
        · exact Or.inr (Or.inl ⟨hTrans h1 h2a, h2b⟩)
        · exact Or.inr (Or.inr ⟨hTrans h1 h2a, h2b⟩)
      · rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact Or.inr (Or.inl ⟨h1a, hTrans (hSymm h2) h1b⟩)
        · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
        · exact Or.inl (hTrans h1a (hSymm h2b))
      · rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact Or.inr (Or.inr ⟨h1a, hTrans (hSymm h2) h1b⟩)
        · exact Or.inl (hTrans h1a (hSymm h2b))
        · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact compRel_mono (Finset.subset_insert e A) h
    · have huw : CompRel G (insert e A) u w :=
        Relation.EqvGen.rel u w ⟨e, Finset.mem_insert_self e A, Or.inl ⟨rfl, rfl⟩⟩
      exact Relation.EqvGen.trans _ _ _
        (compRel_mono (Finset.subset_insert e A) h1)
        (Relation.EqvGen.trans _ _ _ huw
          (Relation.EqvGen.symm _ _ (compRel_mono (Finset.subset_insert e A) h2)))
    · have hwu : CompRel G (insert e A) w u :=
        Relation.EqvGen.rel w u ⟨e, Finset.mem_insert_self e A, Or.inr ⟨rfl, rfl⟩⟩
      exact Relation.EqvGen.trans _ _ _
        (compRel_mono (Finset.subset_insert e A) h1)
        (Relation.EqvGen.trans _ _ _ hwu
          (Relation.EqvGen.symm _ _ (compRel_mono (Finset.subset_insert e A) h2)))

lemma compCount_empty (G : FinGraph) : compCount G ∅ = G.nV := by
  classical
  have hrel : ∀ x y : Fin G.nV, CompRel G ∅ x y ↔ x = y := by
    intro x y
    constructor
    · intro h
      induction h with
      | rel _ _ hab => rcases hab with ⟨e, he, _⟩; simp at he
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl; exact Relation.EqvGen.refl _
  let e : Quotient (CompSetoid G ∅) ≃ Fin G.nV :=
    { toFun := Quotient.lift id (fun a b hab => (hrel a b).mp hab)
      invFun := Quotient.mk (CompSetoid G ∅)
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun _ => rfl }
  rw [compCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma compCount_insert_same {G : FinGraph} {A : Finset (Fin G.nE)} {e : Fin G.nE}
    (hsame : CompRel G A (G.src e) (G.tgt e)) :
    compCount G (insert e A) = compCount G A := by
  have heq : ∀ x y, CompRel G (insert e A) x y ↔ CompRel G A x y := by
    intro x y
    rw [compRel_insert_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact Relation.EqvGen.trans _ _ _ h1
          (Relation.EqvGen.trans _ _ _ hsame (Relation.EqvGen.symm _ _ h2))
      · exact Relation.EqvGen.trans _ _ _ h1
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsame) (Relation.EqvGen.symm _ _ h2))
    · exact Or.inl
  let eqv : Quotient (CompSetoid G (insert e A)) ≃ Quotient (CompSetoid G A) :=
    { toFun := Quotient.lift (Quotient.mk (CompSetoid G A))
        (fun a b hab => Quotient.sound ((heq a b).mp hab))
      invFun := Quotient.lift (Quotient.mk (CompSetoid G (insert e A)))
        (fun a b hab => Quotient.sound ((heq a b).mpr hab))
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }
  exact Nat.card_congr eqv

lemma compCount_insert_diff {G : FinGraph} {A : Finset (Fin G.nE)} {e : Fin G.nE}
    (hdiff : ¬ CompRel G A (G.src e) (G.tgt e)) :
    compCount G (insert e A) + 1 = compCount G A := by
  classical
  let QA := Quotient (CompSetoid G A)
  let QB := Quotient (CompSetoid G (insert e A))
  let f : QA → QB := Quotient.lift (Quotient.mk (CompSetoid G (insert e A)))
    (fun a b hab => Quotient.sound (compRel_mono (Finset.subset_insert e A) hab))
  let qu : QA := Quotient.mk (CompSetoid G A) (G.src e)
  let qw : QA := Quotient.mk (CompSetoid G A) (G.tgt e)
  have hquw : qu ≠ qw := fun h => hdiff (Quotient.exact h)
  have hsurj : ∀ y : QB, ∃ x ∈ (Finset.univ : Finset QA).erase qw, f x = y := by
    intro y
    refine Quotient.inductionOn y fun v => ?_
    by_cases hv : Quotient.mk (CompSetoid G A) v = qw
    · refine ⟨qu, Finset.mem_erase.mpr ⟨hquw, Finset.mem_univ _⟩, ?_⟩
      change Quotient.mk (CompSetoid G (insert e A)) (G.src e) =
        Quotient.mk (CompSetoid G (insert e A)) v
      apply Quotient.sound
      change CompRel G (insert e A) (G.src e) v
      rw [compRel_insert_iff]
      exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Quotient.exact hv⟩)
    · refine ⟨Quotient.mk (CompSetoid G A) v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩
  have hinj : Set.InjOn f ↑((Finset.univ : Finset QA).erase qw) := by
    intro x hx y hy hxy
    refine Quotient.inductionOn₂ x y (fun a b hax hby hfab => ?_) hx hy hxy
    have ha : ¬ CompRel G A a (G.tgt e) := fun h =>
      (Finset.mem_erase.mp hax).1 (Quotient.sound h)
    have hb : ¬ CompRel G A b (G.tgt e) := fun h =>
      (Finset.mem_erase.mp hby).1 (Quotient.sound h)
    have hab : CompRel G (insert e A) a b := Quotient.exact hfab
    rw [compRel_insert_iff] at hab
    rcases hab with h | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Quotient.sound h
    · exact (hb h2).elim
    · exact (ha h1).elim
  have hcard : ((Finset.univ : Finset QA).erase qw).card = Fintype.card QB := by
    rw [← Finset.card_image_of_injOn hinj]
    have himg : ((Finset.univ : Finset QA).erase qw).image f = Finset.univ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact hsurj y
    rw [himg, Finset.card_univ]
  have herase : ((Finset.univ : Finset QA).erase qw).card + 1 = Fintype.card QA := by
    have hmem : qw ∈ (Finset.univ : Finset QA) := Finset.mem_univ qw
    have := Finset.card_erase_add_one hmem
    simpa [Finset.card_univ] using this
  simp only [compCount, Nat.card_eq_fintype_card]
  dsimp only [QA, QB] at hcard herase
  omega

lemma card_le_add_compCount (G : FinGraph) (A : Finset (Fin G.nE)) :
    G.nV ≤ A.card + compCount G A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [compCount_empty]
  | insert e s hes ih =>
    rw [Finset.card_insert_of_notMem hes]
    by_cases h : CompRel G s (G.src e) (G.tgt e)
    · rw [compCount_insert_same h]; omega
    · have hd := compCount_insert_diff h; omega

def IsBalanced (G : FinGraph) {k : ℕ} (f : Fin G.nE → ZMod k) : Prop :=
  ∀ v : Fin G.nV,
    (∑ e ∈ Finset.univ.filter (fun e => G.tgt e = v), f e) =
      ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e

abbrev FlowSpace (G : FinGraph) (k : ℕ) (A : Finset (Fin G.nE)) :=
  { f : Fin G.nE → ZMod k // (∀ e, e ∉ A → f e = 0) ∧ IsBalanced G f }

private lemma netFlow_single {G : FinGraph} {k : ℕ} (e : Fin G.nE) (c : ZMod k) (v : Fin G.nV) :
    (∑ e' ∈ Finset.univ.filter (fun e' => G.tgt e' = v), Pi.single e c e') -
      (∑ e' ∈ Finset.univ.filter (fun e' => G.src e' = v), Pi.single e c e') =
      (if G.tgt e = v then c else 0) - (if G.src e = v then c else 0) := by
  classical
  have h1 : (∑ e' ∈ Finset.univ.filter (fun e' => G.tgt e' = v), Pi.single e c e') =
      if G.tgt e = v then c else 0 := by
    by_cases h : G.tgt e = v
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single e]
      · simp [Pi.single_apply]
      · intro b _ hbe; simp [Pi.single_apply, hbe]
      · intro hne; exact (hne (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)).elim
    · simp only [h, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b hb
      have hbe : b ≠ e := fun h' => h (h' ▸ (Finset.mem_filter.mp hb).2)
      simp [Pi.single_apply, hbe]
  have h2 : (∑ e' ∈ Finset.univ.filter (fun e' => G.src e' = v), Pi.single e c e') =
      if G.src e = v then c else 0 := by
    by_cases h : G.src e = v
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single e]
      · simp [Pi.single_apply]
      · intro b _ hbe; simp [Pi.single_apply, hbe]
      · intro hne; exact (hne (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)).elim
    · simp only [h, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b hb
      have hbe : b ≠ e := fun h' => h (h' ▸ (Finset.mem_filter.mp hb).2)
      simp [Pi.single_apply, hbe]
  rw [h1, h2]

private lemma exists_path_flow {G : FinGraph} {k : ℕ} {A : Finset (Fin G.nE)}
    {x y : Fin G.nV} (hxy : CompRel G A x y) :
    ∃ h : Fin G.nE → ZMod k, (∀ e, e ∉ A → h e = 0) ∧
      ∀ v : Fin G.nV,
        (∑ e ∈ Finset.univ.filter (fun e => G.tgt e = v), h e) -
          (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), h e) =
          (if y = v then (1 : ZMod k) else 0) - (if x = v then 1 else 0) := by
  classical
  induction hxy with
  | refl a =>
    refine ⟨0, fun _ _ => rfl, fun v => by simp⟩
  | rel a b hab =>
    rcases hab with ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨Pi.single e (1 : ZMod k),
        fun e' he' => by simp [Pi.single_apply, show e' ≠ e from fun h => he' (h ▸ heA)],
        fun v => netFlow_single e 1 v⟩
    · refine ⟨Pi.single e (-1 : ZMod k),
        fun e' he' => by simp [Pi.single_apply, show e' ≠ e from fun h => he' (h ▸ heA)],
        fun v => ?_⟩
      rw [netFlow_single]
      split_ifs <;> ring
  | symm a b _ ih =>
    obtain ⟨h, hsupp, hbal⟩ := ih
    refine ⟨-h, fun e he => by simp [hsupp e he], fun v => ?_⟩
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    have hv := hbal v
    linear_combination -hv
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨h1, hs1, hb1⟩ := ih1
    obtain ⟨h2, hs2, hb2⟩ := ih2
    refine ⟨h1 + h2, fun e he => by simp [hs1 e he, hs2 e he], fun v => ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hv1 := hb1 v
    have hv2 := hb2 v
    linear_combination hv1 + hv2

private lemma flow_zero_on_bridge {G : FinGraph} {k : ℕ} {A : Finset (Fin G.nE)}
    {e : Fin G.nE} (heA : e ∉ A) (hdiff : ¬ CompRel G A (G.src e) (G.tgt e))
    (f : FlowSpace G k (insert e A)) : f.1 e = 0 := by
  classical
  let C : Finset (Fin G.nV) := Finset.univ.filter (fun v => CompRel G A (G.src e) v)
  have hsum0 : ∑ v ∈ C,
      ((∑ e' ∈ Finset.univ.filter (fun e' => G.tgt e' = v), f.1 e') -
       (∑ e' ∈ Finset.univ.filter (fun e' => G.src e' = v), f.1 e')) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [f.2.2 v, sub_self]
  have hswap : ∀ (endpt : Fin G.nE → Fin G.nV),
      ∑ v ∈ C, ∑ e' ∈ Finset.univ.filter (fun e' => endpt e' = v), f.1 e' =
      ∑ e' ∈ Finset.univ, if endpt e' ∈ C then f.1 e' else 0 := by
    intro endpt
    trans ∑ v ∈ C, ∑ e' ∈ Finset.univ, if endpt e' = v then f.1 e' else 0
    · refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [Finset.sum_ite_eq]
  rw [Finset.sum_sub_distrib, hswap G.tgt, hswap G.src, ← Finset.sum_sub_distrib] at hsum0
  have hterm : ∑ e' ∈ Finset.univ,
      ((if G.tgt e' ∈ C then f.1 e' else 0) - (if G.src e' ∈ C then f.1 e' else 0)) = -f.1 e := by
    rw [Finset.sum_eq_single e]
    · have hsrc : G.src e ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩
      have htgt : G.tgt e ∉ C := fun h => hdiff (Finset.mem_filter.mp h).2
      simp [hsrc, htgt]
    · intro e' _ he'
      by_cases hm : e' ∈ A
      · have hiff : G.tgt e' ∈ C ↔ G.src e' ∈ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          have hst : CompRel G A (G.src e') (G.tgt e') :=
            Relation.EqvGen.rel _ _ ⟨e', hm, Or.inl ⟨rfl, rfl⟩⟩
          exact ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hst),
                 fun h => Relation.EqvGen.trans _ _ _ h hst⟩
        by_cases h : G.src e' ∈ C
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
      · have hnot : e' ∉ insert e A := by simp [he', hm]
        simp [f.2.1 e' hnot]
    · intro h; exact (h (Finset.mem_univ e)).elim
  rw [hterm] at hsum0
  exact neg_eq_zero.mp hsum0

lemma flowSpace_card (G : FinGraph) {k : ℕ} (hk : 1 ≤ k) (A : Finset (Fin G.nE)) :
    Nat.card (FlowSpace G k A) = k ^ (A.card + compCount G A - G.nV) := by
  classical
  have : NeZero k := ⟨by omega⟩
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, zero_add, compCount_empty, Nat.sub_self, pow_zero]
    have huniq : Unique (FlowSpace G k ∅) :=
      { default := ⟨0, fun _ _ => rfl, fun _ => by simp⟩
        uniq := fun f => Subtype.ext (funext fun e => f.2.1 e (by simp)) }
    exact Nat.card_unique
  | insert e s hes ih =>
    have hle := card_le_add_compCount G s
    rw [Finset.card_insert_of_notMem hes]
    by_cases hsame : CompRel G s (G.src e) (G.tgt e)
    · rw [compCount_insert_same hsame]
      have hexp : s.card + 1 + compCount G s - G.nV = (s.card + compCount G s - G.nV) + 1 := by omega
      rw [hexp, pow_succ', ← ih]
      obtain ⟨h, hsupp, hbal⟩ := exists_path_flow (k := k) (Relation.EqvGen.symm _ _ hsame)
      let g0 : Fin G.nE → ZMod k := Pi.single e (1 : ZMod k) + h
      have hg0_e : g0 e = 1 := by simp [g0, hsupp e hes]
      have hg0_supp : ∀ e', e' ∉ insert e s → g0 e' = 0 := fun e' he' => by
        have h1 : e' ≠ e := fun h => he' (h ▸ Finset.mem_insert_self e s)
        have h2 : e' ∉ s := fun h => he' (Finset.mem_insert_of_mem h)
        simp [g0, Pi.single_eq_of_ne h1, hsupp e' h2]
      have hg0_bal : IsBalanced G g0 := fun v => by
        apply sub_eq_zero.mp
        simp only [g0, Pi.add_apply, Finset.sum_add_distrib]
        have h1 := netFlow_single (k := k) e 1 v
        have h2 := hbal v
        linear_combination h1 + h2
      let eqv : FlowSpace G k (insert e s) ≃ ZMod k × FlowSpace G k s :=
        { toFun := fun f =>
            (f.1 e, ⟨fun e' => f.1 e' - f.1 e * g0 e',
              fun e' he' => by
                by_cases h' : e' = e
                · subst h'; simp [hg0_e]
                · have hnot : e' ∉ insert e s := by simp [h', he']
                  simp [f.2.1 e' hnot, hg0_supp e' hnot],
              fun v => by
                simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, f.2.2 v, hg0_bal v]⟩)
          invFun := fun p =>
            ⟨fun e' => p.2.1 e' + p.1 * g0 e',
              fun e' he' => by
                have h2 : e' ∉ s := fun h => he' (Finset.mem_insert_of_mem h)
                simp [p.2.2.1 e' h2, hg0_supp e' he'],
              fun v => by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, p.2.2.2 v, hg0_bal v]⟩
          left_inv := fun f => Subtype.ext (funext fun e' => by ring)
          right_inv := fun ⟨c, f0⟩ => by
            ext
            · simp [f0.2.1 e hes, hg0_e]
            · simp [f0.2.1 e hes, hg0_e] }
      rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
    · have hdiff := compCount_insert_diff hsame
      have hexp : s.card + 1 + compCount G (insert e s) - G.nV = s.card + compCount G s - G.nV := by
        omega
      rw [hexp, ← ih]
      let eqv : FlowSpace G k (insert e s) ≃ FlowSpace G k s :=
        { toFun := fun f =>
            ⟨f.1, fun e' he' => by
              by_cases h' : e' = e
              · subst h'; exact flow_zero_on_bridge hes hsame f
              · exact f.2.1 e' (by simp [h', he']),
              f.2.2⟩
          invFun := fun f =>
            ⟨f.1, fun e' he' => f.2.1 e' (fun h => he' (Finset.mem_insert_of_mem h)), f.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr eqv

lemma tutte_flow_formula (G : FinGraph) {k : ℕ} (hk : 1 ≤ k) :
    (OMA.S_opg_real_roots_of_the_flow_polynomial.nzFlowCount G.src G.tgt k : ℤ) =
      ∑ A : Finset (Fin G.nE),
        (-1 : ℤ) ^ (G.nE - A.card) * (k : ℤ) ^ (A.card + compCount G A - G.nV) := by
  classical
  have : NeZero k := ⟨by omega⟩
  let AllBal := { f : Fin G.nE → ZMod k // IsBalanced G f }
  have hcardA : ∀ A : Finset (Fin G.nE),
      (k : ℤ) ^ (A.card + compCount G A - G.nV) =
        ∑ f : AllBal, if ∀ e, e ∉ A → f.1 e = 0 then (1 : ℤ) else 0 := by
    intro A
    have h1 := flowSpace_card G hk A
    have h2 : Nat.card (FlowSpace G k A) =
        (Finset.univ.filter (fun f : AllBal => ∀ e, e ∉ A → f.1 e = 0)).card := by
      let eqv : FlowSpace G k A ≃ { f : AllBal // ∀ e, e ∉ A → f.1 e = 0 } :=
        { toFun := fun f => ⟨⟨f.1, f.2.2⟩, f.2.1⟩
          invFun := fun f => ⟨f.1.1, f.2, f.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Nat.cast_pow, ← h1, h2, Finset.card_filter]
    push_cast
    rfl
  calc (OMA.S_opg_real_roots_of_the_flow_polynomial.nzFlowCount G.src G.tgt k : ℤ)
      = ∑ f : AllBal, if ∀ e, f.1 e ≠ 0 then (1 : ℤ) else 0 := by
        have hcard_eq : OMA.S_opg_real_roots_of_the_flow_polynomial.nzFlowCount G.src G.tgt k =
            (Finset.univ.filter (fun f : AllBal => ∀ e, f.1 e ≠ 0)).card := by
          unfold OMA.S_opg_real_roots_of_the_flow_polynomial.nzFlowCount
          have hgoal : Nat.card { f : AllBal // ∀ e, f.1 e ≠ 0 } =
              (Finset.univ.filter (fun f : AllBal => ∀ e, f.1 e ≠ 0)).card := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [← hgoal]
          refine Nat.card_congr
            { toFun := fun f => ⟨⟨f.1, fun v => by convert f.2.2 v⟩, f.2.1⟩
              invFun := fun f => ⟨f.1.1, f.2, fun v => by convert f.1.2 v⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcard_eq, Finset.card_filter]
        push_cast
        rfl
    _ = ∑ f : AllBal, ∑ A : Finset (Fin G.nE),
          if ∀ e, e ∉ A → f.1 e = 0 then (-1 : ℤ) ^ (G.nE - A.card) else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        let Z : Finset (Fin G.nE) := Finset.univ.filter (fun e => f.1 e = 0)
        have hbij : ∑ A : Finset (Fin G.nE),
              (if ∀ e, e ∉ A → f.1 e = 0 then (-1 : ℤ) ^ (G.nE - A.card) else 0) =
            ∑ B ∈ Z.powerset, (-1 : ℤ) ^ B.card := by
          rw [← Finset.sum_filter]
          refine Finset.sum_nbij (fun A => Finset.univ \ A) ?_ ?_ ?_ ?_
          · intro A hA
            rw [Finset.mem_filter] at hA
            rw [Finset.mem_powerset]
            intro e he
            rw [Finset.mem_sdiff] at he
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.2 e he.2⟩
          · intro A1 _ A2 _ h
            ext e
            have := Finset.ext_iff.mp h e
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
            tauto
          · intro B hB
            rw [Finset.mem_coe, Finset.mem_powerset] at hB
            refine ⟨Finset.univ \ B, ?_, ?_⟩
            · rw [Finset.mem_coe, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun e he => ?_⟩
              have heB : e ∈ B := by
                by_contra h
                exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
              exact (Finset.mem_filter.mp (hB heB)).2
            · ext e; simp
          · intro A _
            have hcard : (Finset.univ \ A).card = G.nE - A.card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            rw [hcard]
        rw [hbij]
        have hpow : ∑ B ∈ Z.powerset, (-1 : ℤ) ^ B.card = if Z = ∅ then 1 else 0 := by
          by_cases hZ : Z = ∅
          · rw [hZ]; simp
          · simp only [hZ, ↓reduceIte]
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hZ
            have hsplit := Finset.sum_powerset_insert (Finset.notMem_erase x Z)
              (f := fun B : Finset (Fin G.nE) => (-1 : ℤ) ^ B.card)
            rw [Finset.insert_erase hx] at hsplit
            rw [hsplit]
            have hneg : ∑ B ∈ (Z.erase x).powerset, (-1 : ℤ) ^ (insert x B).card =
                - ∑ B ∈ (Z.erase x).powerset, (-1 : ℤ) ^ B.card := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun B hB => ?_
              have hxB : x ∉ B := fun h =>
                (Finset.notMem_erase x Z) (Finset.mem_powerset.mp hB h)
              rw [Finset.card_insert_of_notMem hxB, pow_succ]
              ring
            linarith
        rw [hpow]
        have hZiff : Z = ∅ ↔ ∀ e, f.1 e ≠ 0 := by
          rw [Finset.eq_empty_iff_forall_notMem]
          simp [Z]
        by_cases h : ∀ e, f.1 e ≠ 0
        · simp [h, hZiff.mpr h]
        · simp [h, mt hZiff.mp h]
    _ = ∑ A : Finset (Fin G.nE),
          (-1 : ℤ) ^ (G.nE - A.card) * (k : ℤ) ^ (A.card + compCount G A - G.nV) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [hcardA A, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring

-- ============================================================================
-- Section 2: Canonical 6-Slot Partitions (B_6 = 203) and Verified Tables
-- ============================================================================

private def discIdx : Fin 203 := ⟨202, by decide⟩
private def partCodes : List Nat := [0, 38880, 5184, 36288, 44064, 648, 23976, 39528, 4536, 27864, 43416, 5832, 29160, 36936, 44712, 72, 15624, 38952, 2664, 18216, 41544, 5256, 20808, 36360, 44136, 504, 16056, 39384, 3096, 18648, 41976, 5688, 21240, 36792, 44568, 720, 16272, 24048, 39600, 3312, 18864, 26640, 42192, 4608, 20160, 27936, 43488, 5904, 21456, 29232, 37008, 44784, 6, 7782, 38886, 1302, 9078, 40182, 5190, 12966, 36294, 44070, 222, 7998, 39102, 1518, 9294, 40398, 5406, 13182, 36510, 44286, 654, 8430, 23982, 39534, 1950, 9726, 25278, 40830, 4542, 12318, 27870, 43422, 5838, 13614, 29166, 36942, 44718, 42, 7818, 38922, 1338, 9114, 40218, 5226, 13002, 36330, 44106, 258, 8034, 39138, 1554, 9330, 40434, 5442, 13218, 36546, 44322, 690, 8466, 24018, 39570, 1986, 9762, 25314, 40866, 4578, 12354, 27906, 43458, 5874, 13650, 29202, 36978, 44754, 78, 7854, 15630, 38958, 1374, 9150, 16926, 40254, 2670, 10446, 18222, 41550, 5262, 13038, 20814, 36366, 44142, 294, 8070, 15846, 39174, 1590, 9366, 17142, 40470, 2886, 10662, 18438, 41766, 5478, 13254, 21030, 36582, 44358, 510, 8286, 16062, 39390, 1806, 9582, 17358, 40686, 3102, 10878, 18654, 41982, 5694, 13470, 21246, 36798, 44574, 726, 8502, 16278, 24054, 39606, 2022, 9798, 17574, 25350, 40902, 3318, 11094, 18870, 26646, 42198, 4614, 12390, 20166, 27942, 43494, 5910, 13686, 21462, 29238, 37014, 44790]
private def iso0Data : List Nat := [103, 104, 106, 107, 108, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 148, 149, 150, 152, 153, 154, 156, 157, 158, 159, 165, 166, 167, 169, 170, 171, 173, 174, 175, 176, 183, 184, 185, 186, 188, 189, 190, 191, 193, 194, 195, 196, 198, 199, 200, 201, 202, 170, 169, 171, 166, 165, 167, 174, 173, 175, 176, 153, 152, 154, 149, 148, 150, 157, 156, 158, 159, 189, 188, 190, 191, 184, 183, 185, 186, 194, 193, 195, 196, 199, 198, 200, 201, 202, 119, 118, 120, 115, 114, 116, 123, 122, 124, 125, 107, 106, 108, 104, 103, 104, 108, 106, 107, 108, 124, 122, 123, 125, 116, 114, 115, 116, 120, 118, 119, 120, 125, 122, 123, 124, 125, 195, 193, 194, 196, 185, 183, 184, 186, 190, 188, 189, 191, 200, 198, 199, 201, 202, 158, 156, 157, 159, 150, 148, 149, 150, 154, 152, 153, 154, 159, 156, 157, 158, 159, 175, 173, 174, 176, 167, 165, 166, 167, 171, 169, 170, 171, 176, 173, 174, 175, 176, 201, 198, 199, 200, 202, 186, 183, 184, 185, 186, 191, 188, 189, 190, 191, 196, 193, 194, 195, 196, 202, 198, 199, 200, 201, 202]
private def sfData : List Nat := [1, 4, 7, 10, 14, 17, 20, 24, 27, 30, 34, 38, 42, 46, 51, 54, 57, 61, 64, 67, 71, 75, 79, 83, 88, 91, 94, 98, 101, 104, 108, 112, 116, 120, 125, 129, 133, 137, 142, 146, 150, 154, 159, 163, 167, 171, 176, 181, 186, 191, 196, 202, 1, 4, 4, 7, 10, 14, 7, 14, 10, 14, 17, 20, 24, 27, 30, 34, 38, 42, 46, 51, 17, 24, 20, 24, 38, 46, 42, 51, 27, 34, 30, 34, 38, 51, 42, 46, 51, 54, 57, 61, 64, 67, 71, 75, 79, 83, 88, 91, 94, 98, 101, 104, 108, 112, 116, 120, 125, 129, 133, 137, 142, 146, 150, 154, 159, 163, 167, 171, 176, 181, 186, 191, 196, 202, 54, 61, 57, 61, 75, 83, 79, 88, 64, 71, 67, 71, 75, 88, 79, 83, 88, 129, 137, 133, 142, 163, 171, 167, 176, 146, 154, 150, 159, 181, 191, 186, 196, 202, 91, 98, 94, 98, 112, 120, 116, 125, 101, 108, 104, 108, 112, 125, 116, 120, 125, 129, 142, 133, 137, 142, 181, 196, 186, 191, 202, 146, 159, 150, 154, 159, 163, 176, 167, 171, 176, 181, 202, 186, 191, 196, 202]
private def sc0Data : List Nat := [0, 2, 5, 8, 11, 15, 18, 21, 25, 28, 31, 35, 39, 43, 47, 52, 55, 58, 62, 65, 68, 72, 76, 80, 84, 89, 92, 95, 99, 102, 105, 109, 113, 117, 121, 126, 130, 134, 138, 143, 147, 151, 155, 160, 164, 168, 172, 177, 182, 187, 192, 197, 0, 2, 2, 5, 8, 11, 5, 11, 8, 11, 15, 18, 21, 25, 28, 31, 35, 39, 43, 47, 15, 21, 18, 21, 35, 43, 39, 47, 25, 31, 28, 31, 35, 47, 39, 43, 47, 52, 55, 58, 62, 65, 68, 72, 76, 80, 84, 89, 92, 95, 99, 102, 105, 109, 113, 117, 121, 126, 130, 134, 138, 143, 147, 151, 155, 160, 164, 168, 172, 177, 182, 187, 192, 197, 52, 58, 55, 58, 72, 80, 76, 84, 62, 68, 65, 68, 72, 84, 76, 80, 84, 126, 134, 130, 138, 160, 168, 164, 172, 143, 151, 147, 155, 177, 187, 182, 192, 197, 89, 95, 92, 95, 109, 117, 113, 121, 99, 105, 102, 105, 109, 121, 113, 117, 121, 126, 138, 130, 134, 138, 177, 192, 182, 187, 197, 143, 155, 147, 151, 155, 160, 172, 164, 168, 172, 177, 197, 182, 187, 192, 197]
private def sc1Data : List Nat := [0, 2, 5, 8, 11, 15, 18, 21, 25, 28, 31, 35, 39, 43, 47, 52, 55, 58, 62, 65, 68, 72, 76, 80, 84, 89, 92, 95, 99, 102, 105, 109, 113, 117, 121, 126, 130, 134, 138, 143, 147, 151, 155, 160, 164, 168, 172, 177, 182, 187, 192, 197, 1, 3, 4, 6, 9, 12, 7, 13, 10, 14, 16, 19, 22, 26, 29, 32, 36, 40, 44, 48, 17, 23, 20, 24, 37, 45, 41, 49, 27, 33, 30, 34, 38, 50, 42, 46, 51, 53, 56, 59, 63, 66, 69, 73, 77, 81, 85, 90, 93, 96, 100, 103, 106, 110, 114, 118, 122, 127, 131, 135, 139, 144, 148, 152, 156, 161, 165, 169, 173, 178, 183, 188, 193, 198, 54, 60, 57, 61, 74, 82, 78, 86, 64, 70, 67, 71, 75, 87, 79, 83, 88, 128, 136, 132, 140, 162, 170, 166, 174, 145, 153, 149, 157, 179, 189, 184, 194, 199, 91, 97, 94, 98, 111, 119, 115, 123, 101, 107, 104, 108, 112, 124, 116, 120, 125, 129, 141, 133, 137, 142, 180, 195, 185, 190, 200, 146, 158, 150, 154, 159, 163, 175, 167, 171, 176, 181, 201, 186, 191, 196, 202]
private def same01Data : List Bool := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
private def sm01Data : List Nat := [0, 2, 5, 8, 11, 15, 18, 21, 25, 28, 31, 35, 39, 43, 47, 52, 55, 58, 62, 65, 68, 72, 76, 80, 84, 89, 92, 95, 99, 102, 105, 109, 113, 117, 121, 126, 130, 134, 138, 143, 147, 151, 155, 160, 164, 168, 172, 177, 182, 187, 192, 197, 0, 0, 2, 0, 0, 2, 5, 5, 8, 11, 0, 0, 2, 0, 0, 2, 5, 5, 8, 11, 15, 15, 18, 21, 15, 15, 18, 21, 25, 25, 28, 31, 35, 35, 39, 43, 47, 0, 0, 2, 0, 0, 2, 5, 5, 8, 11, 0, 0, 2, 0, 0, 2, 5, 5, 8, 11, 15, 15, 18, 21, 15, 15, 18, 21, 25, 25, 28, 31, 35, 35, 39, 43, 47, 52, 52, 55, 58, 52, 52, 55, 58, 62, 62, 65, 68, 72, 72, 76, 80, 84, 52, 52, 55, 58, 52, 52, 55, 58, 62, 62, 65, 68, 72, 72, 76, 80, 84, 89, 89, 92, 95, 89, 89, 92, 95, 99, 99, 102, 105, 109, 109, 113, 117, 121, 126, 126, 130, 134, 138, 126, 126, 130, 134, 138, 143, 143, 147, 151, 155, 160, 160, 164, 168, 172, 177, 177, 182, 187, 192, 197]
private def merge12Data : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 0, 1, 0, 0, 1, 2, 2, 3, 4, 0, 0, 1, 0, 0, 1, 2, 2, 3, 4, 5, 5, 6, 7, 5, 5, 6, 7, 8, 8, 9, 10, 11, 11, 12, 13, 14, 0, 0, 1, 0, 0, 1, 2, 2, 3, 4, 0, 0, 1, 0, 0, 1, 2, 2, 3, 4, 5, 5, 6, 7, 5, 5, 6, 7, 8, 8, 9, 10, 11, 11, 12, 13, 14, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 89, 90, 90, 91, 92, 93, 93, 94, 92, 93, 93, 94, 95, 96, 96, 97, 98, 99, 100, 100, 101, 102, 103, 103, 104, 102, 103, 103, 104, 105, 106, 106, 107, 108, 99, 100, 100, 101, 102, 103, 103, 104, 102, 103, 103, 104, 105, 106, 106, 107, 108, 109, 110, 110, 111, 112, 113, 114, 114, 115, 116, 113, 114, 114, 115, 116, 117, 118, 118, 119, 120, 121, 122, 122, 123, 124, 125]
private def merge23Data : List Nat := [0, 1, 2, 3, 4, 0, 0, 1, 0, 0, 1, 2, 2, 3, 4, 0, 0, 1, 0, 0, 1, 2, 2, 3, 4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 25, 26, 26, 27, 28, 29, 29, 30, 28, 29, 29, 30, 31, 32, 32, 33, 34, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 0, 0, 1, 0, 0, 1, 2, 2, 3, 4, 52, 53, 52, 54, 55, 56, 55, 57, 52, 53, 52, 54, 58, 59, 58, 60, 61, 0, 0, 1, 0, 0, 1, 2, 2, 3, 4, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 99, 100, 100, 101, 102, 103, 103, 104, 102, 103, 103, 104, 105, 106, 106, 107, 108, 52, 53, 52, 54, 55, 56, 55, 57, 52, 53, 52, 54, 58, 59, 58, 60, 61, 99, 100, 100, 101, 102, 103, 103, 104, 102, 103, 103, 104, 105, 106, 106, 107, 108, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 160, 161, 162, 162, 163, 164, 165, 166, 166, 167, 168, 169, 170, 170, 171, 168, 169, 170, 170, 171, 172, 173, 174, 174, 175, 176]
private def merge34Data : List Nat := [0, 1, 0, 0, 1, 0, 0, 1, 8, 9, 10, 8, 9, 9, 10, 15, 16, 17, 0, 0, 1, 15, 16, 15, 17, 0, 0, 1, 28, 29, 30, 28, 29, 29, 30, 15, 16, 15, 17, 28, 29, 29, 30, 43, 44, 45, 46, 43, 44, 45, 45, 46, 52, 53, 54, 0, 0, 1, 52, 53, 52, 54, 0, 0, 1, 65, 66, 67, 65, 66, 66, 67, 52, 53, 52, 54, 65, 66, 66, 67, 80, 81, 82, 83, 80, 81, 82, 82, 83, 89, 90, 91, 0, 0, 1, 89, 90, 89, 91, 0, 0, 1, 102, 103, 104, 102, 103, 103, 104, 89, 90, 89, 91, 102, 103, 103, 104, 117, 118, 119, 120, 117, 118, 119, 119, 120, 126, 127, 128, 129, 15, 15, 16, 17, 52, 53, 52, 54, 126, 127, 128, 126, 129, 15, 15, 16, 17, 147, 148, 149, 150, 102, 103, 103, 104, 147, 148, 149, 148, 150, 52, 53, 52, 54, 102, 103, 103, 104, 168, 169, 170, 171, 168, 169, 170, 170, 171, 126, 127, 128, 126, 129, 147, 148, 149, 148, 150, 168, 169, 170, 170, 171, 192, 193, 194, 195, 196, 192, 193, 194, 195, 195, 196]
private def merge45Data : List Nat := [0, 0, 0, 3, 3, 5, 0, 5, 0, 9, 9, 5, 9, 13, 13, 15, 0, 15, 0, 19, 19, 15, 19, 23, 23, 25, 0, 25, 0, 29, 29, 25, 29, 33, 33, 35, 5, 15, 35, 5, 40, 29, 40, 15, 29, 45, 45, 35, 40, 45, 50, 50, 52, 0, 52, 0, 56, 56, 52, 56, 60, 60, 62, 0, 62, 0, 66, 66, 62, 66, 70, 70, 72, 5, 52, 72, 5, 77, 66, 77, 52, 66, 82, 82, 72, 77, 82, 87, 87, 89, 0, 89, 0, 93, 93, 89, 93, 97, 97, 99, 0, 99, 0, 103, 103, 99, 103, 107, 107, 109, 5, 89, 109, 5, 114, 103, 114, 89, 103, 119, 119, 109, 114, 119, 124, 124, 126, 15, 52, 126, 15, 131, 93, 131, 52, 93, 136, 136, 126, 131, 136, 141, 141, 143, 15, 62, 143, 15, 148, 103, 148, 62, 103, 153, 153, 143, 148, 153, 158, 158, 160, 25, 52, 160, 25, 165, 103, 165, 52, 103, 170, 170, 160, 165, 170, 175, 175, 177, 35, 72, 126, 177, 35, 183, 114, 148, 183, 72, 114, 189, 170, 189, 126, 148, 170, 195, 195, 177, 183, 189, 195, 201, 201]
private def merge50Data : List Nat := [0, 0, 2, 0, 2, 5, 0, 5, 8, 0, 8, 11, 2, 5, 11, 15, 0, 15, 18, 0, 18, 21, 2, 15, 21, 25, 0, 25, 28, 0, 28, 31, 2, 25, 31, 35, 5, 15, 35, 39, 5, 18, 39, 43, 8, 15, 43, 47, 11, 21, 35, 47, 52, 0, 52, 55, 0, 55, 58, 2, 52, 58, 62, 0, 62, 65, 0, 65, 68, 2, 62, 68, 72, 5, 52, 72, 76, 5, 55, 76, 80, 8, 52, 80, 84, 11, 58, 72, 84, 89, 0, 89, 92, 0, 92, 95, 2, 89, 95, 99, 0, 99, 102, 0, 102, 105, 2, 99, 105, 109, 5, 89, 109, 113, 5, 92, 113, 117, 8, 89, 117, 121, 11, 95, 109, 121, 126, 15, 52, 126, 130, 15, 55, 130, 134, 18, 52, 134, 138, 21, 58, 126, 138, 143, 15, 62, 143, 147, 15, 65, 147, 151, 18, 62, 151, 155, 21, 68, 143, 155, 160, 25, 52, 160, 164, 25, 55, 164, 168, 28, 52, 168, 172, 31, 58, 160, 172, 177, 35, 72, 126, 177, 182, 35, 76, 130, 182, 187, 39, 72, 134, 187, 192, 43, 80, 126, 192, 197, 47, 84, 138, 177, 197]
private def merge12Pairs : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 0), (16, 0), (17, 1), (18, 0), (19, 0), (20, 1), (21, 2), (22, 2), (23, 3), (24, 4), (25, 0), (26, 0), (27, 1), (28, 0), (29, 0), (30, 1), (31, 2), (32, 2), (33, 3), (34, 4), (35, 5), (36, 5), (37, 6), (38, 7), (39, 5), (40, 5), (41, 6), (42, 7), (43, 8), (44, 8), (45, 9), (46, 10), (47, 11), (48, 11), (49, 12), (50, 13), (51, 14), (52, 0), (53, 0), (54, 1), (55, 0), (56, 0), (57, 1), (58, 2), (59, 2), (60, 3), (61, 4), (62, 0), (63, 0), (64, 1), (65, 0), (66, 0), (67, 1), (68, 2), (69, 2), (70, 3), (71, 4), (72, 5), (73, 5), (74, 6), (75, 7), (76, 5), (77, 5), (78, 6), (79, 7), (80, 8), (81, 8), (82, 9), (83, 10), (84, 11), (85, 11), (86, 12), (87, 13), (88, 14), (89, 89), (90, 90), (91, 91), (92, 92), (93, 93), (94, 94), (95, 95), (96, 96), (97, 97), (98, 98), (99, 99), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (116, 116), (117, 117), (118, 118), (119, 119), (120, 120), (121, 121), (122, 122), (123, 123), (124, 124), (125, 125), (126, 89), (127, 90), (128, 90), (129, 91), (130, 92), (131, 93), (132, 93), (133, 94), (134, 92), (135, 93), (136, 93), (137, 94), (138, 95), (139, 96), (140, 96), (141, 97), (142, 98), (143, 99), (144, 100), (145, 100), (146, 101), (147, 102), (148, 103), (149, 103), (150, 104), (151, 102), (152, 103), (153, 103), (154, 104), (155, 105), (156, 106), (157, 106), (158, 107), (159, 108), (160, 99), (161, 100), (162, 100), (163, 101), (164, 102), (165, 103), (166, 103), (167, 104), (168, 102), (169, 103), (170, 103), (171, 104), (172, 105), (173, 106), (174, 106), (175, 107), (176, 108), (177, 109), (178, 110), (179, 110), (180, 111), (181, 112), (182, 113), (183, 114), (184, 114), (185, 115), (186, 116), (187, 113), (188, 114), (189, 114), (190, 115), (191, 116), (192, 117), (193, 118), (194, 118), (195, 119), (196, 120), (197, 121), (198, 122), (199, 122), (200, 123), (201, 124), (202, 125)]
private def merge23Pairs : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 0), (6, 0), (7, 1), (8, 0), (9, 0), (10, 1), (11, 2), (12, 2), (13, 3), (14, 4), (15, 0), (16, 0), (17, 1), (18, 0), (19, 0), (20, 1), (21, 2), (22, 2), (23, 3), (24, 4), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 25), (36, 26), (37, 26), (38, 27), (39, 28), (40, 29), (41, 29), (42, 30), (43, 28), (44, 29), (45, 29), (46, 30), (47, 31), (48, 32), (49, 32), (50, 33), (51, 34), (52, 52), (53, 53), (54, 54), (55, 55), (56, 56), (57, 57), (58, 58), (59, 59), (60, 60), (61, 61), (62, 0), (63, 0), (64, 1), (65, 0), (66, 0), (67, 1), (68, 2), (69, 2), (70, 3), (71, 4), (72, 52), (73, 53), (74, 52), (75, 54), (76, 55), (77, 56), (78, 55), (79, 57), (80, 52), (81, 53), (82, 52), (83, 54), (84, 58), (85, 59), (86, 58), (87, 60), (88, 61), (89, 0), (90, 0), (91, 1), (92, 0), (93, 0), (94, 1), (95, 2), (96, 2), (97, 3), (98, 4), (99, 99), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 99), (110, 100), (111, 100), (112, 101), (113, 102), (114, 103), (115, 103), (116, 104), (117, 102), (118, 103), (119, 103), (120, 104), (121, 105), (122, 106), (123, 106), (124, 107), (125, 108), (126, 52), (127, 53), (128, 52), (129, 54), (130, 55), (131, 56), (132, 55), (133, 57), (134, 52), (135, 53), (136, 52), (137, 54), (138, 58), (139, 59), (140, 58), (141, 60), (142, 61), (143, 99), (144, 100), (145, 100), (146, 101), (147, 102), (148, 103), (149, 103), (150, 104), (151, 102), (152, 103), (153, 103), (154, 104), (155, 105), (156, 106), (157, 106), (158, 107), (159, 108), (160, 160), (161, 161), (162, 162), (163, 163), (164, 164), (165, 165), (166, 166), (167, 167), (168, 168), (169, 169), (170, 170), (171, 171), (172, 172), (173, 173), (174, 174), (175, 175), (176, 176), (177, 160), (178, 161), (179, 162), (180, 162), (181, 163), (182, 164), (183, 165), (184, 166), (185, 166), (186, 167), (187, 168), (188, 169), (189, 170), (190, 170), (191, 171), (192, 168), (193, 169), (194, 170), (195, 170), (196, 171), (197, 172), (198, 173), (199, 174), (200, 174), (201, 175), (202, 176)]
private def merge34Pairs : List (Nat × Nat) := [(0, 0), (1, 1), (2, 0), (3, 0), (4, 1), (5, 0), (6, 0), (7, 1), (8, 8), (9, 9), (10, 10), (11, 8), (12, 9), (13, 9), (14, 10), (15, 15), (16, 16), (17, 17), (18, 0), (19, 0), (20, 1), (21, 15), (22, 16), (23, 15), (24, 17), (25, 0), (26, 0), (27, 1), (28, 28), (29, 29), (30, 30), (31, 28), (32, 29), (33, 29), (34, 30), (35, 15), (36, 16), (37, 15), (38, 17), (39, 28), (40, 29), (41, 29), (42, 30), (43, 43), (44, 44), (45, 45), (46, 46), (47, 43), (48, 44), (49, 45), (50, 45), (51, 46), (52, 52), (53, 53), (54, 54), (55, 0), (56, 0), (57, 1), (58, 52), (59, 53), (60, 52), (61, 54), (62, 0), (63, 0), (64, 1), (65, 65), (66, 66), (67, 67), (68, 65), (69, 66), (70, 66), (71, 67), (72, 52), (73, 53), (74, 52), (75, 54), (76, 65), (77, 66), (78, 66), (79, 67), (80, 80), (81, 81), (82, 82), (83, 83), (84, 80), (85, 81), (86, 82), (87, 82), (88, 83), (89, 89), (90, 90), (91, 91), (92, 0), (93, 0), (94, 1), (95, 89), (96, 90), (97, 89), (98, 91), (99, 0), (100, 0), (101, 1), (102, 102), (103, 103), (104, 104), (105, 102), (106, 103), (107, 103), (108, 104), (109, 89), (110, 90), (111, 89), (112, 91), (113, 102), (114, 103), (115, 103), (116, 104), (117, 117), (118, 118), (119, 119), (120, 120), (121, 117), (122, 118), (123, 119), (124, 119), (125, 120), (126, 126), (127, 127), (128, 128), (129, 129), (130, 15), (131, 15), (132, 16), (133, 17), (134, 52), (135, 53), (136, 52), (137, 54), (138, 126), (139, 127), (140, 128), (141, 126), (142, 129), (143, 15), (144, 15), (145, 16), (146, 17), (147, 147), (148, 148), (149, 149), (150, 150), (151, 102), (152, 103), (153, 103), (154, 104), (155, 147), (156, 148), (157, 149), (158, 148), (159, 150), (160, 52), (161, 53), (162, 52), (163, 54), (164, 102), (165, 103), (166, 103), (167, 104), (168, 168), (169, 169), (170, 170), (171, 171), (172, 168), (173, 169), (174, 170), (175, 170), (176, 171), (177, 126), (178, 127), (179, 128), (180, 126), (181, 129), (182, 147), (183, 148), (184, 149), (185, 148), (186, 150), (187, 168), (188, 169), (189, 170), (190, 170), (191, 171), (192, 192), (193, 193), (194, 194), (195, 195), (196, 196), (197, 192), (198, 193), (199, 194), (200, 195), (201, 195), (202, 196)]
private def merge45Pairs : List (Nat × Nat) := [(0, 0), (1, 0), (2, 0), (3, 3), (4, 3), (5, 5), (6, 0), (7, 5), (8, 0), (9, 9), (10, 9), (11, 5), (12, 9), (13, 13), (14, 13), (15, 15), (16, 0), (17, 15), (18, 0), (19, 19), (20, 19), (21, 15), (22, 19), (23, 23), (24, 23), (25, 25), (26, 0), (27, 25), (28, 0), (29, 29), (30, 29), (31, 25), (32, 29), (33, 33), (34, 33), (35, 35), (36, 5), (37, 15), (38, 35), (39, 5), (40, 40), (41, 29), (42, 40), (43, 15), (44, 29), (45, 45), (46, 45), (47, 35), (48, 40), (49, 45), (50, 50), (51, 50), (52, 52), (53, 0), (54, 52), (55, 0), (56, 56), (57, 56), (58, 52), (59, 56), (60, 60), (61, 60), (62, 62), (63, 0), (64, 62), (65, 0), (66, 66), (67, 66), (68, 62), (69, 66), (70, 70), (71, 70), (72, 72), (73, 5), (74, 52), (75, 72), (76, 5), (77, 77), (78, 66), (79, 77), (80, 52), (81, 66), (82, 82), (83, 82), (84, 72), (85, 77), (86, 82), (87, 87), (88, 87), (89, 89), (90, 0), (91, 89), (92, 0), (93, 93), (94, 93), (95, 89), (96, 93), (97, 97), (98, 97), (99, 99), (100, 0), (101, 99), (102, 0), (103, 103), (104, 103), (105, 99), (106, 103), (107, 107), (108, 107), (109, 109), (110, 5), (111, 89), (112, 109), (113, 5), (114, 114), (115, 103), (116, 114), (117, 89), (118, 103), (119, 119), (120, 119), (121, 109), (122, 114), (123, 119), (124, 124), (125, 124), (126, 126), (127, 15), (128, 52), (129, 126), (130, 15), (131, 131), (132, 93), (133, 131), (134, 52), (135, 93), (136, 136), (137, 136), (138, 126), (139, 131), (140, 136), (141, 141), (142, 141), (143, 143), (144, 15), (145, 62), (146, 143), (147, 15), (148, 148), (149, 103), (150, 148), (151, 62), (152, 103), (153, 153), (154, 153), (155, 143), (156, 148), (157, 153), (158, 158), (159, 158), (160, 160), (161, 25), (162, 52), (163, 160), (164, 25), (165, 165), (166, 103), (167, 165), (168, 52), (169, 103), (170, 170), (171, 170), (172, 160), (173, 165), (174, 170), (175, 175), (176, 175), (177, 177), (178, 35), (179, 72), (180, 126), (181, 177), (182, 35), (183, 183), (184, 114), (185, 148), (186, 183), (187, 72), (188, 114), (189, 189), (190, 170), (191, 189), (192, 126), (193, 148), (194, 170), (195, 195), (196, 195), (197, 177), (198, 183), (199, 189), (200, 195), (201, 201), (202, 201)]
private def merge50Pairs : List (Nat × Nat) := [(0, 0), (1, 0), (2, 2), (3, 0), (4, 2), (5, 5), (6, 0), (7, 5), (8, 8), (9, 0), (10, 8), (11, 11), (12, 2), (13, 5), (14, 11), (15, 15), (16, 0), (17, 15), (18, 18), (19, 0), (20, 18), (21, 21), (22, 2), (23, 15), (24, 21), (25, 25), (26, 0), (27, 25), (28, 28), (29, 0), (30, 28), (31, 31), (32, 2), (33, 25), (34, 31), (35, 35), (36, 5), (37, 15), (38, 35), (39, 39), (40, 5), (41, 18), (42, 39), (43, 43), (44, 8), (45, 15), (46, 43), (47, 47), (48, 11), (49, 21), (50, 35), (51, 47), (52, 52), (53, 0), (54, 52), (55, 55), (56, 0), (57, 55), (58, 58), (59, 2), (60, 52), (61, 58), (62, 62), (63, 0), (64, 62), (65, 65), (66, 0), (67, 65), (68, 68), (69, 2), (70, 62), (71, 68), (72, 72), (73, 5), (74, 52), (75, 72), (76, 76), (77, 5), (78, 55), (79, 76), (80, 80), (81, 8), (82, 52), (83, 80), (84, 84), (85, 11), (86, 58), (87, 72), (88, 84), (89, 89), (90, 0), (91, 89), (92, 92), (93, 0), (94, 92), (95, 95), (96, 2), (97, 89), (98, 95), (99, 99), (100, 0), (101, 99), (102, 102), (103, 0), (104, 102), (105, 105), (106, 2), (107, 99), (108, 105), (109, 109), (110, 5), (111, 89), (112, 109), (113, 113), (114, 5), (115, 92), (116, 113), (117, 117), (118, 8), (119, 89), (120, 117), (121, 121), (122, 11), (123, 95), (124, 109), (125, 121), (126, 126), (127, 15), (128, 52), (129, 126), (130, 130), (131, 15), (132, 55), (133, 130), (134, 134), (135, 18), (136, 52), (137, 134), (138, 138), (139, 21), (140, 58), (141, 126), (142, 138), (143, 143), (144, 15), (145, 62), (146, 143), (147, 147), (148, 15), (149, 65), (150, 147), (151, 151), (152, 18), (153, 62), (154, 151), (155, 155), (156, 21), (157, 68), (158, 143), (159, 155), (160, 160), (161, 25), (162, 52), (163, 160), (164, 164), (165, 25), (166, 55), (167, 164), (168, 168), (169, 28), (170, 52), (171, 168), (172, 172), (173, 31), (174, 58), (175, 160), (176, 172), (177, 177), (178, 35), (179, 72), (180, 126), (181, 177), (182, 182), (183, 35), (184, 76), (185, 130), (186, 182), (187, 187), (188, 39), (189, 72), (190, 134), (191, 187), (192, 192), (193, 43), (194, 80), (195, 126), (196, 192), (197, 197), (198, 47), (199, 84), (200, 138), (201, 177), (202, 197)]
private def iso0Pairs : List (Nat × Nat) := [(0, 103), (1, 104), (2, 106), (3, 107), (4, 108), (5, 114), (6, 115), (7, 116), (8, 118), (9, 119), (10, 120), (11, 122), (12, 123), (13, 124), (14, 125), (15, 148), (16, 149), (17, 150), (18, 152), (19, 153), (20, 154), (21, 156), (22, 157), (23, 158), (24, 159), (25, 165), (26, 166), (27, 167), (28, 169), (29, 170), (30, 171), (31, 173), (32, 174), (33, 175), (34, 176), (35, 183), (36, 184), (37, 185), (38, 186), (39, 188), (40, 189), (41, 190), (42, 191), (43, 193), (44, 194), (45, 195), (46, 196), (47, 198), (48, 199), (49, 200), (50, 201), (51, 202), (52, 170), (53, 169), (54, 171), (55, 166), (56, 165), (57, 167), (58, 174), (59, 173), (60, 175), (61, 176), (62, 153), (63, 152), (64, 154), (65, 149), (66, 148), (67, 150), (68, 157), (69, 156), (70, 158), (71, 159), (72, 189), (73, 188), (74, 190), (75, 191), (76, 184), (77, 183), (78, 185), (79, 186), (80, 194), (81, 193), (82, 195), (83, 196), (84, 199), (85, 198), (86, 200), (87, 201), (88, 202), (89, 119), (90, 118), (91, 120), (92, 115), (93, 114), (94, 116), (95, 123), (96, 122), (97, 124), (98, 125), (99, 107), (100, 106), (101, 108), (102, 104), (103, 103), (104, 104), (105, 108), (106, 106), (107, 107), (108, 108), (109, 124), (110, 122), (111, 123), (112, 125), (113, 116), (114, 114), (115, 115), (116, 116), (117, 120), (118, 118), (119, 119), (120, 120), (121, 125), (122, 122), (123, 123), (124, 124), (125, 125), (126, 195), (127, 193), (128, 194), (129, 196), (130, 185), (131, 183), (132, 184), (133, 186), (134, 190), (135, 188), (136, 189), (137, 191), (138, 200), (139, 198), (140, 199), (141, 201), (142, 202), (143, 158), (144, 156), (145, 157), (146, 159), (147, 150), (148, 148), (149, 149), (150, 150), (151, 154), (152, 152), (153, 153), (154, 154), (155, 159), (156, 156), (157, 157), (158, 158), (159, 159), (160, 175), (161, 173), (162, 174), (163, 176), (164, 167), (165, 165), (166, 166), (167, 167), (168, 171), (169, 169), (170, 170), (171, 171), (172, 176), (173, 173), (174, 174), (175, 175), (176, 176), (177, 201), (178, 198), (179, 199), (180, 200), (181, 202), (182, 186), (183, 183), (184, 184), (185, 185), (186, 186), (187, 191), (188, 188), (189, 189), (190, 190), (191, 191), (192, 196), (193, 193), (194, 194), (195, 195), (196, 196), (197, 202), (198, 198), (199, 199), (200, 200), (201, 201), (202, 202)]
private def stepBTuples : List (Nat × Nat × Nat × Nat × Bool × Nat) := [(0, 1, 0, 0, true, 0), (1, 4, 2, 2, true, 2), (2, 7, 5, 5, true, 5), (3, 10, 8, 8, true, 8), (4, 14, 11, 11, true, 11), (5, 17, 15, 15, true, 15), (6, 20, 18, 18, true, 18), (7, 24, 21, 21, true, 21), (8, 27, 25, 25, true, 25), (9, 30, 28, 28, true, 28), (10, 34, 31, 31, true, 31), (11, 38, 35, 35, true, 35), (12, 42, 39, 39, true, 39), (13, 46, 43, 43, true, 43), (14, 51, 47, 47, true, 47), (15, 54, 52, 52, true, 52), (16, 57, 55, 55, true, 55), (17, 61, 58, 58, true, 58), (18, 64, 62, 62, true, 62), (19, 67, 65, 65, true, 65), (20, 71, 68, 68, true, 68), (21, 75, 72, 72, true, 72), (22, 79, 76, 76, true, 76), (23, 83, 80, 80, true, 80), (24, 88, 84, 84, true, 84), (25, 91, 89, 89, true, 89), (26, 94, 92, 92, true, 92), (27, 98, 95, 95, true, 95), (28, 101, 99, 99, true, 99), (29, 104, 102, 102, true, 102), (30, 108, 105, 105, true, 105), (31, 112, 109, 109, true, 109), (32, 116, 113, 113, true, 113), (33, 120, 117, 117, true, 117), (34, 125, 121, 121, true, 121), (35, 129, 126, 126, true, 126), (36, 133, 130, 130, true, 130), (37, 137, 134, 134, true, 134), (38, 142, 138, 138, true, 138), (39, 146, 143, 143, true, 143), (40, 150, 147, 147, true, 147), (41, 154, 151, 151, true, 151), (42, 159, 155, 155, true, 155), (43, 163, 160, 160, true, 160), (44, 167, 164, 164, true, 164), (45, 171, 168, 168, true, 168), (46, 176, 172, 172, true, 172), (47, 181, 177, 177, true, 177), (48, 186, 182, 182, true, 182), (49, 191, 187, 187, true, 187), (50, 196, 192, 192, true, 192), (51, 202, 197, 197, true, 197), (52, 1, 0, 1, false, 0), (53, 4, 2, 3, false, 0), (54, 4, 2, 4, false, 2), (55, 7, 5, 6, false, 0), (56, 10, 8, 9, false, 0), (57, 14, 11, 12, false, 2), (58, 7, 5, 7, false, 5), (59, 14, 11, 13, false, 5), (60, 10, 8, 10, false, 8), (61, 14, 11, 14, false, 11), (62, 17, 15, 16, false, 0), (63, 20, 18, 19, false, 0), (64, 24, 21, 22, false, 2), (65, 27, 25, 26, false, 0), (66, 30, 28, 29, false, 0), (67, 34, 31, 32, false, 2), (68, 38, 35, 36, false, 5), (69, 42, 39, 40, false, 5), (70, 46, 43, 44, false, 8), (71, 51, 47, 48, false, 11), (72, 17, 15, 17, false, 15), (73, 24, 21, 23, false, 15), (74, 20, 18, 20, false, 18), (75, 24, 21, 24, false, 21), (76, 38, 35, 37, false, 15), (77, 46, 43, 45, false, 15), (78, 42, 39, 41, false, 18), (79, 51, 47, 49, false, 21), (80, 27, 25, 27, false, 25), (81, 34, 31, 33, false, 25), (82, 30, 28, 30, false, 28), (83, 34, 31, 34, false, 31), (84, 38, 35, 38, false, 35), (85, 51, 47, 50, false, 35), (86, 42, 39, 42, false, 39), (87, 46, 43, 46, false, 43), (88, 51, 47, 51, false, 47), (89, 54, 52, 53, false, 0), (90, 57, 55, 56, false, 0), (91, 61, 58, 59, false, 2), (92, 64, 62, 63, false, 0), (93, 67, 65, 66, false, 0), (94, 71, 68, 69, false, 2), (95, 75, 72, 73, false, 5), (96, 79, 76, 77, false, 5), (97, 83, 80, 81, false, 8), (98, 88, 84, 85, false, 11), (99, 91, 89, 90, false, 0), (100, 94, 92, 93, false, 0), (101, 98, 95, 96, false, 2), (102, 101, 99, 100, false, 0), (103, 104, 102, 103, false, 0), (104, 108, 105, 106, false, 2), (105, 112, 109, 110, false, 5), (106, 116, 113, 114, false, 5), (107, 120, 117, 118, false, 8), (108, 125, 121, 122, false, 11), (109, 129, 126, 127, false, 15), (110, 133, 130, 131, false, 15), (111, 137, 134, 135, false, 18), (112, 142, 138, 139, false, 21), (113, 146, 143, 144, false, 15), (114, 150, 147, 148, false, 15), (115, 154, 151, 152, false, 18), (116, 159, 155, 156, false, 21), (117, 163, 160, 161, false, 25), (118, 167, 164, 165, false, 25), (119, 171, 168, 169, false, 28), (120, 176, 172, 173, false, 31), (121, 181, 177, 178, false, 35), (122, 186, 182, 183, false, 35), (123, 191, 187, 188, false, 39), (124, 196, 192, 193, false, 43), (125, 202, 197, 198, false, 47), (126, 54, 52, 54, false, 52), (127, 61, 58, 60, false, 52), (128, 57, 55, 57, false, 55), (129, 61, 58, 61, false, 58), (130, 75, 72, 74, false, 52), (131, 83, 80, 82, false, 52), (132, 79, 76, 78, false, 55), (133, 88, 84, 86, false, 58), (134, 64, 62, 64, false, 62), (135, 71, 68, 70, false, 62), (136, 67, 65, 67, false, 65), (137, 71, 68, 71, false, 68), (138, 75, 72, 75, false, 72), (139, 88, 84, 87, false, 72), (140, 79, 76, 79, false, 76), (141, 83, 80, 83, false, 80), (142, 88, 84, 88, false, 84), (143, 129, 126, 128, false, 52), (144, 137, 134, 136, false, 52), (145, 133, 130, 132, false, 55), (146, 142, 138, 140, false, 58), (147, 163, 160, 162, false, 52), (148, 171, 168, 170, false, 52), (149, 167, 164, 166, false, 55), (150, 176, 172, 174, false, 58), (151, 146, 143, 145, false, 62), (152, 154, 151, 153, false, 62), (153, 150, 147, 149, false, 65), (154, 159, 155, 157, false, 68), (155, 181, 177, 179, false, 72), (156, 191, 187, 189, false, 72), (157, 186, 182, 184, false, 76), (158, 196, 192, 194, false, 80), (159, 202, 197, 199, false, 84), (160, 91, 89, 91, false, 89), (161, 98, 95, 97, false, 89), (162, 94, 92, 94, false, 92), (163, 98, 95, 98, false, 95), (164, 112, 109, 111, false, 89), (165, 120, 117, 119, false, 89), (166, 116, 113, 115, false, 92), (167, 125, 121, 123, false, 95), (168, 101, 99, 101, false, 99), (169, 108, 105, 107, false, 99), (170, 104, 102, 104, false, 102), (171, 108, 105, 108, false, 105), (172, 112, 109, 112, false, 109), (173, 125, 121, 124, false, 109), (174, 116, 113, 116, false, 113), (175, 120, 117, 120, false, 117), (176, 125, 121, 125, false, 121), (177, 129, 126, 129, false, 126), (178, 142, 138, 141, false, 126), (179, 133, 130, 133, false, 130), (180, 137, 134, 137, false, 134), (181, 142, 138, 142, false, 138), (182, 181, 177, 180, false, 126), (183, 196, 192, 195, false, 126), (184, 186, 182, 185, false, 130), (185, 191, 187, 190, false, 134), (186, 202, 197, 200, false, 138), (187, 146, 143, 146, false, 143), (188, 159, 155, 158, false, 143), (189, 150, 147, 150, false, 147), (190, 154, 151, 154, false, 151), (191, 159, 155, 159, false, 155), (192, 163, 160, 163, false, 160), (193, 176, 172, 175, false, 160), (194, 167, 164, 167, false, 164), (195, 171, 168, 171, false, 168), (196, 176, 172, 176, false, 172), (197, 181, 177, 181, false, 177), (198, 202, 197, 201, false, 177), (199, 186, 182, 186, false, 182), (200, 191, 187, 191, false, 187), (201, 196, 192, 196, false, 192), (202, 202, 197, 202, false, 197)]

private def partAt (i : Fin 203) (a : Fin 6) : Nat :=
  (partCodes.getD i.val 0 / 6 ^ a.val) % 6

private lemma iso0_lt : ∀ i : Fin 203, iso0Data.getD i.val 0 < 203 := by decide +kernel
private lemma sf_lt : ∀ i : Fin 203, sfData.getD i.val 0 < 203 := by decide +kernel
private lemma sc0_lt : ∀ i : Fin 203, sc0Data.getD i.val 0 < 203 := by decide +kernel
private lemma sc1_lt : ∀ i : Fin 203, sc1Data.getD i.val 0 < 203 := by decide +kernel
private lemma sm01_lt : ∀ i : Fin 203, sm01Data.getD i.val 0 < 203 := by decide +kernel
private lemma merge12_lt : ∀ i : Fin 203, merge12Data.getD i.val 0 < 203 := by decide +kernel
private lemma merge23_lt : ∀ i : Fin 203, merge23Data.getD i.val 0 < 203 := by decide +kernel
private lemma merge34_lt : ∀ i : Fin 203, merge34Data.getD i.val 0 < 203 := by decide +kernel
private lemma merge45_lt : ∀ i : Fin 203, merge45Data.getD i.val 0 < 203 := by decide +kernel
private lemma merge50_lt : ∀ i : Fin 203, merge50Data.getD i.val 0 < 203 := by decide +kernel

private def iso0Fn (i : Fin 203) : Fin 203 := ⟨iso0Data.getD i.val 0, iso0_lt i⟩
private def sfFn (i : Fin 203) : Fin 203 := ⟨sfData.getD i.val 0, sf_lt i⟩
private def sc0Fn (i : Fin 203) : Fin 203 := ⟨sc0Data.getD i.val 0, sc0_lt i⟩
private def sc1Fn (i : Fin 203) : Fin 203 := ⟨sc1Data.getD i.val 0, sc1_lt i⟩
private def same01Fn (i : Fin 203) : Bool := same01Data.getD i.val false
private def sm01Fn (i : Fin 203) : Fin 203 := ⟨sm01Data.getD i.val 0, sm01_lt i⟩
private def merge12Fn (i : Fin 203) : Fin 203 := ⟨merge12Data.getD i.val 0, merge12_lt i⟩
private def merge23Fn (i : Fin 203) : Fin 203 := ⟨merge23Data.getD i.val 0, merge23_lt i⟩
private def merge34Fn (i : Fin 203) : Fin 203 := ⟨merge34Data.getD i.val 0, merge34_lt i⟩
private def merge45Fn (i : Fin 203) : Fin 203 := ⟨merge45Data.getD i.val 0, merge45_lt i⟩
private def merge50Fn (i : Fin 203) : Fin 203 := ⟨merge50Data.getD i.val 0, merge50_lt i⟩

private lemma partAt_inj :
    ∀ i j : Fin 203, (∀ a b : Fin 6, partAt i a = partAt i b ↔ partAt j a = partAt j b) → i = j := by
  decide +kernel

private lemma minrep_exists :
    ∀ (a1 : Fin 2) (a2 : Fin 3) (a3 : Fin 4) (a4 : Fin 5) (a5 : Fin 6),
      let f : Fin 6 → Nat := ![0, a1.val, a2.val, a3.val, a4.val, a5.val]
      (∀ k : Fin 6, f ⟨f k, by dsimp only [f]; fin_cases k <;> simp <;> omega⟩ = f k) →
      ∃ i : Fin 203, ∀ k : Fin 6, partAt i k = f k := by
  decide +kernel

private lemma exists_unique_part (R : Fin 6 → Fin 6 → Prop) (hR : Equivalence R) :
    ∃! i : Fin 203, ∀ a b : Fin 6, R a b ↔ partAt i a = partAt i b := by
  classical
  let fFin : Fin 6 → Fin 6 := fun a =>
    (Finset.univ.filter (fun b : Fin 6 => R a b)).min'
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hR.refl a⟩⟩
  have hf_rel : ∀ a, R a (fFin a) := fun a =>
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hf_le : ∀ a b, R a b → fFin a ≤ b := fun a b hab =>
    Finset.min'_le _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
  have hf_self : ∀ a, fFin a ≤ a := fun a => hf_le a a (hR.refl a)
  have hf_iff : ∀ a b, R a b ↔ (fFin a).val = (fFin b).val := fun a b => by
    constructor
    · intro hab
      have h1 : fFin a ≤ fFin b := hf_le a (fFin b) (hR.trans hab (hf_rel b))
      have h2 : fFin b ≤ fFin a := hf_le b (fFin a) (hR.trans (hR.symm hab) (hf_rel a))
      exact congrArg Fin.val (le_antisymm h1 h2)
    · intro heq
      have hfeq : fFin a = fFin b := Fin.ext heq
      exact hR.trans (hf_rel a) (hR.symm (hfeq ▸ hf_rel b))
  have hf_idem : ∀ a, (fFin (fFin a)).val = (fFin a).val := fun a =>
    ((hf_iff (fFin a) a).mp (hR.symm (hf_rel a)))
  have h0 : (fFin 0).val = 0 := by have := hf_self 0; omega
  have h1 : (fFin 1).val < 2 := by have := hf_self 1; omega
  have h2 : (fFin 2).val < 3 := by have := hf_self 2; omega
  have h3 : (fFin 3).val < 4 := by have := hf_self 3; omega
  have h4 : (fFin 4).val < 5 := by have := hf_self 4; omega
  have h5 : (fFin 5).val < 6 := by have := hf_self 5; omega
  let a1 : Fin 2 := ⟨(fFin 1).val, h1⟩
  let a2 : Fin 3 := ⟨(fFin 2).val, h2⟩
  let a3 : Fin 4 := ⟨(fFin 3).val, h3⟩
  let a4 : Fin 5 := ⟨(fFin 4).val, h4⟩
  let a5 : Fin 6 := ⟨(fFin 5).val, h5⟩
  have hfeq : ∀ k : Fin 6, (![0, a1.val, a2.val, a3.val, a4.val, a5.val] : Fin 6 → Nat) k = (fFin k).val := by
    intro k; fin_cases k <;> simp [a1, a2, a3, a4, a5, h0]
  obtain ⟨i, hi⟩ := minrep_exists a1 a2 a3 a4 a5 (fun k => by
    have hk := hfeq k
    have hfk : (⟨(![0, a1.val, a2.val, a3.val, a4.val, a5.val] : Fin 6 → Nat) k, by fin_cases k <;> omega⟩ : Fin 6) = fFin k :=
      Fin.ext hk
    rw [hfeq, hfk, hf_idem, hk])
  refine ⟨i, fun a b => ?_, fun j hj => partAt_inj j i (fun a b => (hj a b).symm.trans ?_)⟩
  · rw [hi a, hi b, hfeq a, hfeq b]; exact hf_iff a b
  · rw [hi a, hi b, hfeq a, hfeq b]; exact hf_iff a b

private lemma discIdx_spec : ∀ a b : Fin 6, partAt discIdx a = partAt discIdx b ↔ a = b := by
  decide +kernel

private lemma same01Fn_spec : ∀ i : Fin 203, same01Fn i = decide (partAt i 0 = partAt i 1) := by
  decide +kernel

private lemma iso0Fn_spec : ∀ i : Fin 203, ∀ a b : Fin 6,
    partAt (iso0Fn i) a = partAt (iso0Fn i) b ↔
      (a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ partAt i a = partAt i b) := by
  decide +kernel

private def shiftSlot : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 5

private def shiftSlot0 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 0

private def shiftSlot1 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 1

private lemma sfFn_spec : ∀ i : Fin 203, ∀ a b : Fin 6,
    partAt (sfFn i) a = partAt (sfFn i) b ↔
      (a = 5 ∧ b = 5) ∨ (a ≠ 5 ∧ b ≠ 5 ∧ partAt i (shiftSlot a) = partAt i (shiftSlot b)) := by
  decide +kernel

private lemma sc0Fn_spec : ∀ i : Fin 203, ∀ a b : Fin 6,
    partAt (sc0Fn i) a = partAt (sc0Fn i) b ↔ partAt i (shiftSlot0 a) = partAt i (shiftSlot0 b) := by
  decide +kernel

private lemma sc1Fn_spec : ∀ i : Fin 203, ∀ a b : Fin 6,
    partAt (sc1Fn i) a = partAt (sc1Fn i) b ↔ partAt i (shiftSlot1 a) = partAt i (shiftSlot1 b) := by
  decide +kernel

private lemma sm01Fn_spec : ∀ i : Fin 203, ∀ a b : Fin 6,
    partAt (sm01Fn i) a = partAt (sm01Fn i) b ↔
      partAt i (shiftSlot0 a) = partAt i (shiftSlot0 b) ∨
      (partAt i (shiftSlot0 a) = partAt i 0 ∧ partAt i (shiftSlot0 b) = partAt i 1) ∨
      (partAt i (shiftSlot0 a) = partAt i 1 ∧ partAt i (shiftSlot0 b) = partAt i 0) := by
  decide +kernel

private lemma merge12Fn_spec : ∀ i : Fin 203, ∀ a b : Fin 6,
    partAt (merge12Fn i) a = partAt (merge12Fn i) b ↔
      partAt i a = partAt i b ∨
      (partAt i a = partAt i 1 ∧ partAt i b = partAt i 2) ∨
      (partAt i a = partAt i 2 ∧ partAt i b = partAt i 1) := by decide +kernel

private lemma merge23Fn_spec : ∀ i : Fin 203, ∀ a b : Fin 6,
    partAt (merge23Fn i) a = partAt (merge23Fn i) b ↔
      partAt i a = partAt i b ∨
      (partAt i a = partAt i 2 ∧ partAt i b = partAt i 3) ∨
      (partAt i a = partAt i 3 ∧ partAt i b = partAt i 2) := by decide +kernel

private lemma merge34Fn_spec : ∀ i : Fin 203, ∀ a b : Fin 6,
    partAt (merge34Fn i) a = partAt (merge34Fn i) b ↔
      partAt i a = partAt i b ∨
      (partAt i a = partAt i 3 ∧ partAt i b = partAt i 4) ∨
      (partAt i a = partAt i 4 ∧ partAt i b = partAt i 3) := by decide +kernel

private lemma merge45Fn_spec : ∀ i : Fin 203, ∀ a b : Fin 6,
    partAt (merge45Fn i) a = partAt (merge45Fn i) b ↔
      partAt i a = partAt i b ∨
      (partAt i a = partAt i 4 ∧ partAt i b = partAt i 5) ∨
      (partAt i a = partAt i 5 ∧ partAt i b = partAt i 4) := by decide +kernel

private lemma merge50Fn_spec : ∀ i : Fin 203, ∀ a b : Fin 6,
    partAt (merge50Fn i) a = partAt (merge50Fn i) b ↔
      partAt i a = partAt i b ∨
      (partAt i a = partAt i 5 ∧ partAt i b = partAt i 0) ∨
      (partAt i a = partAt i 0 ∧ partAt i b = partAt i 5) := by decide +kernel

-- ============================================================================
-- Section 3: 6-Slot Graph Constructors and Frontier DP Invariant
-- ============================================================================

private lemma compRel_slots_equiv (G : FinGraph) (slots : Fin 6 → Fin G.nV)
    (A : Finset (Fin G.nE)) :
    Equivalence (fun a b : Fin 6 => CompRel G A (slots a) (slots b)) :=
  ⟨fun _ => Relation.EqvGen.refl _,
   fun h => Relation.EqvGen.symm _ _ h,
   fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩

noncomputable def frontierPart (G : FinGraph) (slots : Fin 6 → Fin G.nV)
    (A : Finset (Fin G.nE)) : Fin 203 :=
  (exists_unique_part (fun a b => CompRel G A (slots a) (slots b))
    (compRel_slots_equiv G slots A)).choose

lemma frontierPart_spec (G : FinGraph) (slots : Fin 6 → Fin G.nV) (A : Finset (Fin G.nE)) :
    ∀ a b : Fin 6, CompRel G A (slots a) (slots b) ↔
      partAt (frontierPart G slots A) a = partAt (frontierPart G slots A) b :=
  (exists_unique_part (fun a b => CompRel G A (slots a) (slots b))
    (compRel_slots_equiv G slots A)).choose_spec.1

lemma frontierPart_eq_iff (G : FinGraph) (slots : Fin 6 → Fin G.nV) (A : Finset (Fin G.nE))
    (i : Fin 203) :
    frontierPart G slots A = i ↔
      ∀ a b : Fin 6, CompRel G A (slots a) (slots b) ↔ partAt i a = partAt i b := by
  constructor
  · rintro rfl; exact frontierPart_spec G slots A
  · intro h
    exact partAt_inj _ _ (fun a b => (frontierPart_spec G slots A a b).symm.trans (h a b))

def Matches {R : Type*} [CommRing R] (q : R)
    (G : FinGraph) (slots : Fin 6 → Fin G.nV) (vec : Fin 203 → R) : Prop :=
  ∀ i : Fin 203,
    vec i = ∑ A : Finset (Fin G.nE),
      if frontierPart G slots A = i then
        (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV)
      else 0

lemma matches_sum {R : Type*} [CommRing R] {q : R}
    {G : FinGraph} {slots : Fin 6 → Fin G.nV} {vec : Fin 203 → R}
    (h : Matches q G slots vec) :
    ∑ i : Fin 203, vec i =
      ∑ A : Finset (Fin G.nE), (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) := by
  calc ∑ i : Fin 203, vec i
      = ∑ i : Fin 203, ∑ A : Finset (Fin G.nE),
          if frontierPart G slots A = i then
            (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0 := by
        refine Finset.sum_congr rfl fun i _ => h i
    _ = ∑ A : Finset (Fin G.nE), ∑ i : Fin 203,
          if frontierPart G slots A = i then
            (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0 := Finset.sum_comm
    _ = ∑ A : Finset (Fin G.nE), (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) := by
        refine Finset.sum_congr rfl fun A _ => by simp

abbrev addVertG (G : FinGraph) : FinGraph where
  nV := G.nV + 1
  nE := G.nE
  src := fun e => (G.src e).castSucc
  tgt := fun e => (G.tgt e).castSucc

abbrev addEdgeRaw (G : FinGraph) (u v : Fin G.nV) : FinGraph where
  nV := G.nV
  nE := G.nE + 1
  src := Fin.snoc G.src u
  tgt := Fin.snoc G.tgt v

lemma compRel_addVert_cast {G : FinGraph} {A : Finset (Fin G.nE)} {x y : Fin G.nV} :
    CompRel (addVertG G) A x.castSucc y.castSucc ↔ CompRel G A x y := by
  constructor
  · intro h
    suffices ∀ a b : Fin (G.nV + 1), CompRel (addVertG G) A a b →
        ∀ (x' y' : Fin G.nV), a = x'.castSucc → b = y'.castSucc → CompRel G A x' y' from
      this _ _ h x y rfl rfl
    intro a b hab
    induction hab with
    | rel a b hrel =>
      intro x' y' hx hy
      rcases hrel with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have h1' : G.src e = x' := Fin.castSucc_injective _ (h1.trans hx)
        have h2' : G.tgt e = y' := Fin.castSucc_injective _ (h2.trans hy)
        exact Relation.EqvGen.rel _ _ ⟨e, he, Or.inl ⟨h1', h2'⟩⟩
      · have h1' : G.src e = y' := Fin.castSucc_injective _ (h1.trans hy)
        have h2' : G.tgt e = x' := Fin.castSucc_injective _ (h2.trans hx)
        exact Relation.EqvGen.rel _ _ ⟨e, he, Or.inr ⟨h1', h2'⟩⟩
    | refl a =>
      intro x' y' hx hy
      have : x' = y' := Fin.castSucc_injective _ (hx.symm.trans hy)
      subst this; exact Relation.EqvGen.refl _
    | symm a b _ ih =>
      intro x' y' hx hy
      exact Relation.EqvGen.symm _ _ (ih y' x' hy hx)
    | trans a b c h1 h2 ih1 ih2 =>
      intro x' y' hx hy
      have hb_ne : b ≠ Fin.last G.nV := by
        intro hb
        have hlast : ∀ u v : Fin (G.nV + 1), CompRel (addVertG G) A u v →
            (u = Fin.last G.nV ↔ v = Fin.last G.nV) := by
          intro u v huv
          induction huv with
          | rel u v hr =>
            rcases hr with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              simp [addVertG, Fin.castSucc_ne_last]
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact Fin.castSucc_ne_last x' (hx ▸ (hlast a b h1).mpr hb)
      obtain ⟨z', rfl⟩ := Fin.exists_castSucc_eq.mpr hb_ne
      exact Relation.EqvGen.trans _ _ _ (ih1 x' z' hx rfl) (ih2 z' y' rfl hy)
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Relation.EqvGen.rel _ _ ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.EqvGen.rel _ _ ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma compRel_addVert_last_iff {G : FinGraph} {A : Finset (Fin G.nE)} {v : Fin (G.nV + 1)} :
    CompRel (addVertG G) A (Fin.last G.nV) v ↔ v = Fin.last G.nV := by
  constructor
  · intro h
    suffices ∀ a b : Fin (G.nV + 1), CompRel (addVertG G) A a b →
        (a = Fin.last G.nV ↔ b = Fin.last G.nV) from (this _ _ h).mp rfl
    intro a b hab
    induction hab with
    | rel a b hr =>
      rcases hr with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        simp [addVertG, Fin.castSucc_ne_last]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl; exact Relation.EqvGen.refl _

lemma compCount_addVert (G : FinGraph) (A : Finset (Fin G.nE)) :
    compCount (addVertG G) A = compCount G A + 1 := by
  classical
  let eqv : Quotient (CompSetoid (addVertG G) A) ≃ Option (Quotient (CompSetoid G A)) :=
    { toFun := Quotient.lift
        (fun v : Fin (G.nV + 1) =>
          Fin.lastCases none (fun x => some (Quotient.mk (CompSetoid G A) x)) v)
        (fun a b hab => by
          have hab' : CompRel (addVertG G) A a b := hab
          revert hab'
          refine Fin.lastCases ?_ (fun x => ?_) a <;> refine Fin.lastCases ?_ (fun y => ?_) b <;> intro hab'
          · simp
          · exfalso
            exact Fin.castSucc_ne_last y (compRel_addVert_last_iff.mp hab')
          · exfalso
            exact Fin.castSucc_ne_last x (compRel_addVert_last_iff.mp (Relation.EqvGen.symm _ _ hab'))
          · simp only [Fin.lastCases_castSucc, Option.some.injEq]
            exact Quotient.sound (compRel_addVert_cast.mp hab'))
      invFun := fun o =>
        match o with
        | none => Quotient.mk (CompSetoid (addVertG G) A) (Fin.last G.nV)
        | some q => Quotient.lift (fun x => Quotient.mk (CompSetoid (addVertG G) A) x.castSucc)
            (fun x y hxy => Quotient.sound (compRel_addVert_cast.mpr hxy)) q
      left_inv := fun q => Quotient.inductionOn q (fun v => by
        refine Fin.lastCases ?_ (fun x => ?_) v
        · simp only [Quotient.lift_mk, Fin.lastCases_last]
        · simp only [Quotient.lift_mk, Fin.lastCases_castSucc])
      right_inv := fun o => by
        cases o with
        | none => simp only [Quotient.lift_mk, Fin.lastCases_last]
        | some q =>
          refine Quotient.inductionOn q (fun x => by
            simp only [Quotient.lift_mk, Fin.lastCases_castSucc]) }
  simp only [compCount, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_option]

def embedEdge (G : FinGraph) (A : Finset (Fin G.nE)) : Finset (Fin (G.nE + 1)) :=
  A.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩

lemma last_notMem_embedEdge (G : FinGraph) (A : Finset (Fin G.nE)) :
    Fin.last G.nE ∉ embedEdge G A := by
  simp [embedEdge, Fin.castSucc_ne_last]

lemma compRel_addEdgeRaw_embed {G : FinGraph} {u v : Fin G.nV}
    {A : Finset (Fin G.nE)} {x y : Fin G.nV} :
    CompRel (addEdgeRaw G u v) (embedEdge G A) x y ↔ CompRel G A x y := by
  have heq : EdgeRel (addEdgeRaw G u v) (embedEdge G A) = EdgeRel G A := by
    ext a b
    constructor
    · rintro ⟨e', he', h⟩
      rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
      exact ⟨e, he, by simpa [addEdgeRaw, Fin.snoc_castSucc] using h⟩
    · rintro ⟨e, he, h⟩
      exact ⟨e.castSucc, Finset.mem_map.mpr ⟨e, he, rfl⟩, by simpa [addEdgeRaw, Fin.snoc_castSucc] using h⟩
  rw [CompRel, CompRel, heq]

lemma compCount_addEdgeRaw_embed (G : FinGraph) (u v : Fin G.nV) (A : Finset (Fin G.nE)) :
    compCount (addEdgeRaw G u v) (embedEdge G A) = compCount G A := by
  let eqv : Quotient (CompSetoid (addEdgeRaw G u v) (embedEdge G A)) ≃ Quotient (CompSetoid G A) :=
    { toFun := Quotient.lift (Quotient.mk (CompSetoid G A))
        (fun a b hab => Quotient.sound (compRel_addEdgeRaw_embed.mp hab))
      invFun := Quotient.lift (Quotient.mk (CompSetoid (addEdgeRaw G u v) (embedEdge G A)))
        (fun a b hab => Quotient.sound (compRel_addEdgeRaw_embed.mpr hab))
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }
  exact Nat.card_congr eqv

lemma sum_finset_succ_split {R : Type*} [AddCommMonoid R] {n : ℕ}
    (f : Finset (Fin (n + 1)) → R) :
    ∑ B : Finset (Fin (n + 1)), f B =
      (∑ A : Finset (Fin n), f (A.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩)) +
      (∑ A : Finset (Fin n), f (insert (Fin.last n) (A.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩))) := by
  classical
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (n + 1))))
    (fun B => Fin.last n ∉ B) f).symm
  rw [hpart]
  congr 1
  · refine Finset.sum_nbij (fun B => B.preimage Fin.castSucc (Fin.castSucc_injective _).injOn) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro B1 hB1 B2 hB2 h
      rw [Finset.mem_coe, Finset.mem_filter] at hB1 hB2
      ext x
      refine Fin.lastCases ?_ (fun y => ?_) x
      · simp [hB1.2, hB2.2]
      · have := Finset.ext_iff.mp h y
        simpa [Finset.mem_preimage] using this
    · intro A _
      refine ⟨A.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [Fin.castSucc_ne_last]⟩
      · ext y; simp [Finset.mem_preimage]
    · intro B hB
      rw [Finset.mem_filter] at hB
      congr 1
      ext x
      refine Fin.lastCases ?_ (fun y => ?_) x
      · simp [hB.2, Fin.castSucc_ne_last]
      · simp [Finset.mem_preimage]
  · refine Finset.sum_nbij (fun B => B.preimage Fin.castSucc (Fin.castSucc_injective _).injOn) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro B1 hB1 B2 hB2 h
      rw [Finset.mem_coe, Finset.mem_filter] at hB1 hB2
      push Not at hB1 hB2
      ext x
      refine Fin.lastCases ?_ (fun y => ?_) x
      · simp [hB1.2, hB2.2]
      · have := Finset.ext_iff.mp h y
        simpa [Finset.mem_preimage] using this
    · intro A _
      refine ⟨insert (Fin.last n) (A.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp⟩
      · ext y; simp [Finset.mem_preimage]
    · intro B hB
      rw [Finset.mem_filter] at hB
      push Not at hB
      congr 1
      ext x
      refine Fin.lastCases ?_ (fun y => ?_) x
      · simp [hB.2]
      · simp [Finset.mem_preimage]

abbrev G0 : FinGraph where
  nV := 6
  nE := 0
  src := Fin.elim0
  tgt := Fin.elim0

def initVec0 (R : Type*) [CommRing R] : Fin 203 → R :=
  fun i => if i = discIdx then 1 else 0

lemma matches_G0 {R : Type*} [CommRing R] (q : R) :
    Matches q G0 id (initVec0 R) := by
  intro i
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext A
    exact iff_of_true (Finset.mem_univ A) (Finset.mem_singleton.mpr (Finset.eq_empty_of_isEmpty A))
  rw [huniv, Finset.sum_singleton]
  have hfp : frontierPart G0 id ∅ = discIdx := by
    rw [frontierPart_eq_iff]
    intro a b
    rw [discIdx_spec]
    constructor
    · intro h
      dsimp only [id] at h
      induction h with
      | rel _ _ hab => rcases hab with ⟨e, _, _⟩; exact Fin.elim0 e
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl; exact Relation.EqvGen.refl _
  rw [hfp, Finset.card_empty, zero_add, compCount_empty]
  simp [initVec0, eq_comm]

def addEdgeDP {R : Type*} [CommRing R] (q : R) (u v : Fin 6) (fn : Fin 203 → Fin 203)
    (vec : Fin 203 → R) : Fin 203 → R :=
  fun j => ∑ i : Fin 203,
    ((if i = j then (if partAt i u = partAt i v then (1 - q) * vec i else vec i) else 0) +
     (if partAt i u ≠ partAt i v ∧ fn i = j then -vec i else 0))

lemma matches_addEdge {R : Type*} [CommRing R] {q : R}
    {G : FinGraph} {slots : Fin 6 → Fin G.nV} {vec : Fin 203 → R}
    (u v : Fin 6) (fn : Fin 203 → Fin 203)
    (hfn : ∀ i : Fin 203, ∀ a b : Fin 6,
      partAt (fn i) a = partAt (fn i) b ↔
        partAt i a = partAt i b ∨
        (partAt i a = partAt i u ∧ partAt i b = partAt i v) ∨
        (partAt i a = partAt i v ∧ partAt i b = partAt i u))
    (hM : Matches q G slots vec) :
    Matches q (addEdgeRaw G (slots u) (slots v)) slots (addEdgeDP q u v fn vec) := by
  classical
  let G' := addEdgeRaw G (slots u) (slots v)
  intro j
  rw [sum_finset_succ_split]
  have h1 : ∀ A : Finset (Fin G.nE),
      frontierPart G' slots (embedEdge G A) = frontierPart G slots A := fun A => by
    rw [frontierPart_eq_iff]
    intro a b
    rw [compRel_addEdgeRaw_embed]
    exact frontierPart_spec G slots A a b
  have h2 : ∀ A : Finset (Fin G.nE),
      frontierPart G' slots (insert (Fin.last G.nE) (embedEdge G A)) =
        if partAt (frontierPart G slots A) u = partAt (frontierPart G slots A) v
        then frontierPart G slots A else fn (frontierPart G slots A) := fun A => by
    rw [frontierPart_eq_iff]
    intro a b
    rw [compRel_insert_iff]
    simp only [G', addEdgeRaw, Fin.snoc_last, compRel_addEdgeRaw_embed]
    simp only [frontierPart_spec G slots A]
    by_cases huv : partAt (frontierPart G slots A) u = partAt (frontierPart G slots A) v
    · simp only [huv, ↓reduceIte]
      constructor
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h
        · exact h1.trans h2.symm
        · exact h1.trans h2.symm
      · exact Or.inl
    · simp only [huv, ↓reduceIte]
      exact (hfn (frontierPart G slots A) a b).symm
  unfold addEdgeDP
  unfold Matches at hM
  simp_rw [hM]
  have hsplit : ∀ i : Fin 203,
      (if i = j then (if partAt i u = partAt i v then (1 - q) *
          ∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
            (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0
        else ∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
            (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0) else 0) +
      (if partAt i u ≠ partAt i v ∧ fn i = j then
        -(∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
            (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0) else 0) =
      ∑ A : Finset (Fin G.nE),
        if frontierPart G slots A = i then
          ((if i = j then (if partAt i u = partAt i v then (1 - q) else 1) else 0) +
           (if partAt i u ≠ partAt i v ∧ fn i = j then (-1 : R) else 0)) *
          ((-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV))
        else 0 := by
    intro i
    have hpull : ∀ (c : R),
        c * (∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0) =
        ∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          c * ((-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV)) else 0 := fun c => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
    rw [← hpull]
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hcardE : (embedEdge G A).card = A.card := Finset.card_map _
  have hcardIns : (insert (Fin.last G.nE) (embedEdge G A)).card = A.card + 1 := by
    rw [Finset.card_insert_of_notMem (last_notMem_embedEdge G A), hcardE]
  have hccE : compCount G' (embedEdge G A) = compCount G A :=
    compCount_addEdgeRaw_embed G (slots u) (slots v) A
  have hle := card_le_add_compCount G A
  rw [show (A.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩) = embedEdge G A from rfl]
  rw [h1 A, h2 A, hcardE, hcardIns, hccE]
  by_cases huv : partAt (frontierPart G slots A) u = partAt (frontierPart G slots A) v
  · have hsame : CompRel G' (embedEdge G A) (G'.src (Fin.last G.nE)) (G'.tgt (Fin.last G.nE)) := by
      dsimp only [G']
      rw [Fin.snoc_last, Fin.snoc_last, compRel_addEdgeRaw_embed]
      exact (frontierPart_spec G slots A u v).mpr huv
    have hccIns : compCount G' (insert (Fin.last G.nE) (embedEdge G A)) = compCount G A := by
      rw [compCount_insert_same hsame, hccE]
    have hexp : A.card + 1 + compCount G A - G'.nV = (A.card + compCount G A - G.nV) + 1 := by
      dsimp only [G']; omega
    simp only [huv, ↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
    rw [hccIns, hexp]
    by_cases hij : frontierPart G slots A = j <;> simp [hij, pow_succ] <;> ring
  · have hdiff : ¬ CompRel G' (embedEdge G A) (G'.src (Fin.last G.nE)) (G'.tgt (Fin.last G.nE)) := by
      dsimp only [G']
      rw [Fin.snoc_last, Fin.snoc_last, compRel_addEdgeRaw_embed]
      exact fun h => huv ((frontierPart_spec G slots A u v).mp h)
    have hccIns : compCount G' (insert (Fin.last G.nE) (embedEdge G A)) + 1 = compCount G A := by
      have := compCount_insert_diff hdiff
      rwa [hccE] at this
    have hexp : A.card + 1 + compCount G' (insert (Fin.last G.nE) (embedEdge G A)) - G'.nV =
        A.card + compCount G A - G.nV := by
      dsimp only [G'] at hccIns ⊢; omega
    simp only [huv, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    rw [hexp]
    split_ifs <;> (try simp only [pow_succ]) <;> ring

abbrev stepAG (G : FinGraph) (slots : Fin 6 → Fin G.nV) : FinGraph :=
  addEdgeRaw (addVertG G) (slots 0).castSucc (Fin.last G.nV)

def stepASlots (G : FinGraph) (slots : Fin 6 → Fin G.nV) : Fin 6 → Fin (G.nV + 1) :=
  fun a => if a = 0 then Fin.last G.nV else (slots a).castSucc

def stepADP {R : Type*} [CommRing R] (vec : Fin 203 → R) : Fin 203 → R :=
  fun j => ∑ i : Fin 203,
    ((if i = j then -vec i else 0) + (if iso0Fn i = j then vec i else 0))

lemma matches_stepA {R : Type*} [CommRing R] {q : R}
    {G : FinGraph} {slots : Fin 6 → Fin G.nV} {vec : Fin 203 → R}
    (hM : Matches q G slots vec) :
    Matches q (stepAG G slots) (stepASlots G slots) (stepADP vec) := by
  classical
  let Gv := addVertG G
  let G' := stepAG G slots
  let s' := stepASlots G slots
  intro j
  rw [sum_finset_succ_split]
  have h1 : ∀ A : Finset (Fin G.nE),
      frontierPart G' s' (embedEdge Gv A) = iso0Fn (frontierPart G slots A) := fun A => by
    rw [frontierPart_eq_iff]
    intro a b
    rw [compRel_addEdgeRaw_embed, iso0Fn_spec]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha hb
      simp only [s', stepASlots, ↓reduceIte, true_and, true_or, iff_true]
      exact Relation.EqvGen.refl _
    · subst ha
      simp only [s', stepASlots, ↓reduceIte, hb, compRel_addVert_last_iff,
        Fin.castSucc_ne_last, false_iff, not_or, not_and]
      simp
    · subst hb
      simp only [s', stepASlots, ha, ↓reduceIte]
      have hne : ¬ CompRel (addVertG G) A (slots a).castSucc (Fin.last G.nV) := fun h =>
        Fin.castSucc_ne_last (slots a) (compRel_addVert_last_iff.mp (Relation.EqvGen.symm _ _ h))
      simp [hne, ha]
    · simp only [s', stepASlots, ha, hb, ↓reduceIte, compRel_addVert_cast,
        frontierPart_spec G slots A, ne_eq, not_false_eq_true, true_and, false_and, false_or]
  have h2 : ∀ A : Finset (Fin G.nE),
      frontierPart G' s' (insert (Fin.last G.nE) (embedEdge Gv A)) = frontierPart G slots A := fun A => by
    rw [frontierPart_eq_iff]
    intro a b
    rw [compRel_insert_iff]
    dsimp only [G', stepAG, Gv]
    simp only [compRel_addEdgeRaw_embed, Fin.snoc_last]
    have hsym : ∀ u, CompRel (addVertG G) A u (Fin.last G.nV) ↔ u = Fin.last G.nV := fun u =>
      ⟨fun h => compRel_addVert_last_iff.mp (Relation.EqvGen.symm _ _ h), fun h => h ▸ Relation.EqvGen.refl _⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha hb
      simp only [s', stepASlots, ↓reduceIte, iff_true]
      exact Or.inl (Relation.EqvGen.refl _)
    · subst ha
      simp only [s', stepASlots, ↓reduceIte, hb, compRel_addVert_last_iff, hsym,
        Fin.castSucc_ne_last, false_or, and_false, false_and, true_and, compRel_addVert_cast,
        frontierPart_spec G slots A]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · subst hb
      simp only [s', stepASlots, ha, ↓reduceIte, hsym, Fin.castSucc_ne_last, false_or,
        and_true, and_false, false_and, or_false, compRel_addVert_cast, frontierPart_spec G slots A]
    · simp only [s', stepASlots, ha, hb, ↓reduceIte, hsym, Fin.castSucc_ne_last,
        and_false, false_and, or_false, compRel_addVert_cast, frontierPart_spec G slots A]
  unfold stepADP
  unfold Matches at hM
  simp_rw [hM]
  have hsplit : ∀ i : Fin 203,
      (if i = j then -(∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0) else 0) +
      (if iso0Fn i = j then (∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0) else 0) =
      ∑ A : Finset (Fin G.nE),
        if frontierPart G slots A = i then
          ((if i = j then (-1 : R) else 0) + (if iso0Fn i = j then 1 else 0)) *
            ((-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV))
        else 0 := by
    intro i
    have hpull : ∀ (c : R),
        c * (∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0) =
        ∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          c * ((-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV)) else 0 := fun c => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
    rw [← hpull]
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  let fi := frontierPart G slots A
  have hcardE : (embedEdge Gv A).card = A.card := Finset.card_map _
  have hcardIns : (insert (Fin.last G.nE) (embedEdge Gv A)).card = A.card + 1 := by
    rw [Finset.card_insert_of_notMem (last_notMem_embedEdge Gv A), hcardE]
  have hccE : compCount G' (embedEdge Gv A) = compCount G A + 1 := by
    rw [compCount_addEdgeRaw_embed, compCount_addVert]
  have hdiff : ¬ CompRel G' (embedEdge Gv A) (G'.src (Fin.last G.nE)) (G'.tgt (Fin.last G.nE)) := by
    dsimp only [G', stepAG, Gv]
    rw [Fin.snoc_last, Fin.snoc_last, compRel_addEdgeRaw_embed]
    intro h
    exact Fin.castSucc_ne_last (slots 0) (compRel_addVert_last_iff.mp (Relation.EqvGen.symm _ _ h))
  have hccIns : compCount G' (insert (Fin.last G.nE) (embedEdge Gv A)) = compCount G A := by
    have := compCount_insert_diff hdiff
    omega
  have hle := card_le_add_compCount G A
  have hexpE : A.card + (compCount G A + 1) - (G.nV + 1) = A.card + compCount G A - G.nV := by omega
  have hexpIns : A.card + 1 + compCount G A - (G.nV + 1) = A.card + compCount G A - G.nV := by omega
  rw [show (A.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩) = embedEdge Gv A from rfl]
  rw [h1 A, h2 A, hcardE, hcardIns, hccE, hccIns]
  change ((if fi = j then (-1 : R) else 0) + (if iso0Fn fi = j then 1 else 0)) *
      ((-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV)) =
    (if iso0Fn fi = j then (-1 : R) ^ A.card * q ^ (A.card + (compCount G A + 1) - (G.nV + 1)) else 0) +
    (if fi = j then (-1 : R) ^ (A.card + 1) * q ^ (A.card + 1 + compCount G A - (G.nV + 1)) else 0)
  rw [hexpE, hexpIns]
  split_ifs <;> (try simp only [pow_succ]) <;> ring

abbrev stepBG (G : FinGraph) (slots : Fin 6 → Fin G.nV) : FinGraph :=
  addEdgeRaw (addEdgeRaw (addVertG G) (slots 0).castSucc (Fin.last G.nV))
    (slots 1).castSucc (Fin.last G.nV)

def stepBSlots (G : FinGraph) (slots : Fin 6 → Fin G.nV) : Fin 6 → Fin (G.nV + 1) :=
  fun a => if a = 5 then Fin.last G.nV else (slots (shiftSlot a)).castSucc

def stepBDP {R : Type*} [CommRing R] (q : R) (vec : Fin 203 → R) : Fin 203 → R :=
  fun j => ∑ i : Fin 203,
    ((if sfFn i = j then vec i else 0) +
     (if sc0Fn i = j then (if same01Fn i then (q - 1) * vec i else -vec i) else 0) +
     (if sc1Fn i = j then -vec i else 0) +
     (if !same01Fn i ∧ sm01Fn i = j then vec i else 0))

lemma stepBSlots_eq_0 (G : FinGraph) (slots : Fin 6 → Fin G.nV) (a : Fin 6) (ha : a ≠ 5) :
    stepBSlots G slots a = (slots (shiftSlot0 a)).castSucc := by
  fin_cases a <;> simp [stepBSlots, shiftSlot, shiftSlot0] at ha ⊢

lemma stepBSlots_eq_1 (G : FinGraph) (slots : Fin 6 → Fin G.nV) (a : Fin 6) (ha : a ≠ 5) :
    stepBSlots G slots a = (slots (shiftSlot1 a)).castSucc := by
  fin_cases a <;> simp [stepBSlots, shiftSlot, shiftSlot1] at ha ⊢

lemma matches_stepB {R : Type*} [CommRing R] {q : R}
    {G : FinGraph} {slots : Fin 6 → Fin G.nV} {vec : Fin 203 → R}
    (hM : Matches q G slots vec) :
    Matches q (stepBG G slots) (stepBSlots G slots) (stepBDP q vec) := by
  classical
  let Gv := addVertG G
  let G1 := addEdgeRaw Gv (slots 0).castSucc (Fin.last G.nV)
  let G' := stepBG G slots
  let s' := stepBSlots G slots
  let e1 : Fin (G.nE + 1) := Fin.last G.nE
  let e2' : Fin (G.nE + 2) := Fin.last (G.nE + 1)
  have hsymV : ∀ A (u : Fin (G.nV + 1)), CompRel (addVertG G) A u (Fin.last G.nV) ↔ u = Fin.last G.nV :=
    fun A u => ⟨fun h => compRel_addVert_last_iff.mp (Relation.EqvGen.symm _ _ h),
      fun h => h ▸ Relation.EqvGen.refl _⟩
  intro j
  rw [sum_finset_succ_split, sum_finset_succ_split, sum_finset_succ_split]
  let emb1 (A : Finset (Fin G.nE)) : Finset (Fin (G.nE + 1)) := embedEdge Gv A
  let embFF (A : Finset (Fin G.nE)) : Finset (Fin (G.nE + 2)) := embedEdge G1 (emb1 A)
  let embTF (A : Finset (Fin G.nE)) : Finset (Fin (G.nE + 2)) := embedEdge G1 (insert e1 (emb1 A))
  let embFT (A : Finset (Fin G.nE)) : Finset (Fin (G.nE + 2)) := insert e2' (embFF A)
  let embTT (A : Finset (Fin G.nE)) : Finset (Fin (G.nE + 2)) := insert e2' (embTF A)
  have hrelG1_TF : ∀ A (x y : Fin (G.nV + 1)),
      CompRel G1 (insert e1 (emb1 A)) x y ↔
        CompRel (addVertG G) A x y ∨
        (CompRel (addVertG G) A x (slots 0).castSucc ∧ y = Fin.last G.nV) ∨
        (x = Fin.last G.nV ∧ CompRel (addVertG G) A y (slots 0).castSucc) := by
    intro A x y
    rw [compRel_insert_iff]
    dsimp only [G1, e1, emb1, Gv]
    simp only [compRel_addEdgeRaw_embed, Fin.snoc_last, hsymV]
  have hfpFF : ∀ A, frontierPart G' s' (embFF A) = sfFn (frontierPart G slots A) := fun A => by
    rw [frontierPart_eq_iff]; intro a b
    dsimp only [embFF, emb1, G', stepBG, G1, Gv]
    rw [compRel_addEdgeRaw_embed, compRel_addEdgeRaw_embed, sfFn_spec]
    by_cases ha : a = 5 <;> by_cases hb : b = 5
    · subst ha hb
      simp only [s', stepBSlots, ↓reduceIte, true_and, true_or, iff_true]
      exact Relation.EqvGen.refl _
    · subst ha
      simp only [s', stepBSlots, ↓reduceIte, hb, compRel_addVert_last_iff,
        Fin.castSucc_ne_last, false_iff, not_or, not_and]
      simp
    · subst hb
      simp only [s', stepBSlots, ha, ↓reduceIte, hsymV, Fin.castSucc_ne_last,
        false_iff, not_or, not_and]
      simp
    · simp only [s', stepBSlots, ha, hb, ↓reduceIte, compRel_addVert_cast,
        frontierPart_spec G slots A, ne_eq, not_false_eq_true, true_and, false_and, false_or]
  have hfpTF : ∀ A, frontierPart G' s' (embTF A) = sc0Fn (frontierPart G slots A) := fun A => by
    rw [frontierPart_eq_iff]; intro a b
    dsimp only [embTF, G', stepBG, s']
    rw [compRel_addEdgeRaw_embed, hrelG1_TF, sc0Fn_spec]
    by_cases ha : a = 5 <;> by_cases hb : b = 5
    · subst ha hb
      simp only [stepBSlots, shiftSlot0, ↓reduceIte, iff_true]
      exact Or.inl (Relation.EqvGen.refl _)
    · subst ha
      rw [stepBSlots_eq_0 G slots b hb]
      simp only [stepBSlots, ↓reduceIte, compRel_addVert_last_iff, Fin.castSucc_ne_last,
        false_or, and_false, true_and, compRel_addVert_cast, shiftSlot0,
        frontierPart_spec G slots A]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · subst hb
      rw [stepBSlots_eq_0 G slots a ha]
      simp only [stepBSlots, ↓reduceIte, hsymV, Fin.castSucc_ne_last, false_or,
        and_true, false_and, or_false, compRel_addVert_cast, shiftSlot0,
        frontierPart_spec G slots A]
    · rw [stepBSlots_eq_0 G slots a ha, stepBSlots_eq_0 G slots b hb]
      simp only [Fin.castSucc_ne_last, and_false, false_and, or_false, compRel_addVert_cast,
        frontierPart_spec G slots A]
  have hfpFT : ∀ A, frontierPart G' s' (embFT A) = sc1Fn (frontierPart G slots A) := fun A => by
    rw [frontierPart_eq_iff]; intro a b
    dsimp only [embFT, embFF, emb1, e2', G', stepBG, G1, Gv, s']
    rw [compRel_insert_iff]
    simp only [Fin.snoc_last, compRel_addEdgeRaw_embed, sc1Fn_spec]
    by_cases ha : a = 5 <;> by_cases hb : b = 5
    · subst ha hb
      simp only [stepBSlots, shiftSlot1, ↓reduceIte, iff_true]
      exact Or.inl (Relation.EqvGen.refl _)
    · subst ha
      rw [stepBSlots_eq_1 G slots b hb]
      simp only [stepBSlots, ↓reduceIte, compRel_addVert_last_iff, hsymV, Fin.castSucc_ne_last,
        false_or, and_false, false_and, true_and, compRel_addVert_cast, shiftSlot1,
        frontierPart_spec G slots A]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · subst hb
      rw [stepBSlots_eq_1 G slots a ha]
      simp only [stepBSlots, ↓reduceIte, hsymV, Fin.castSucc_ne_last, false_or,
        and_true, false_and, and_false, or_false, compRel_addVert_cast, shiftSlot1,
        frontierPart_spec G slots A]
    · rw [stepBSlots_eq_1 G slots a ha, stepBSlots_eq_1 G slots b hb]
      simp only [hsymV, Fin.castSucc_ne_last, and_false, false_and, or_false, compRel_addVert_cast,
        frontierPart_spec G slots A]
  have hfpTT : ∀ A, frontierPart G' s' (embTT A) =
      if same01Fn (frontierPart G slots A) then sc0Fn (frontierPart G slots A)
      else sm01Fn (frontierPart G slots A) := fun A => by
    rw [frontierPart_eq_iff]; intro a b
    rw [same01Fn_spec]
    have hcore : CompRel G' (embTT A) (s' a) (s' b) ↔
        partAt (frontierPart G slots A) (shiftSlot0 a) = partAt (frontierPart G slots A) (shiftSlot0 b) ∨
        (partAt (frontierPart G slots A) (shiftSlot0 a) = partAt (frontierPart G slots A) 0 ∧
         partAt (frontierPart G slots A) (shiftSlot0 b) = partAt (frontierPart G slots A) 1) ∨
        (partAt (frontierPart G slots A) (shiftSlot0 a) = partAt (frontierPart G slots A) 1 ∧
         partAt (frontierPart G slots A) (shiftSlot0 b) = partAt (frontierPart G slots A) 0) := by
      dsimp only [embTT, embTF, e2', G', stepBG, G1, emb1, Gv, s']
      rw [compRel_insert_iff]
      simp only [Fin.snoc_last]
      dsimp only [G1, emb1, Gv] at hrelG1_TF
      simp_rw [compRel_addEdgeRaw_embed, hrelG1_TF]
      by_cases ha : a = 5 <;> by_cases hb : b = 5
      · subst ha hb
        simp only [stepBSlots, shiftSlot0, ↓reduceIte, true_or, iff_true]
        exact Or.inl (Or.inl (Relation.EqvGen.refl _))
      · subst ha
        rw [stepBSlots_eq_0 G slots b hb]
        simp only [stepBSlots, ↓reduceIte, compRel_addVert_last_iff, hsymV,
          Fin.castSucc_ne_last, false_or, true_and, and_true, and_false, false_and, or_false,
          compRel_addVert_cast, shiftSlot0, frontierPart_spec G slots A]
        have hrefl : CompRel (addVertG G) A (Fin.last G.nV) (Fin.last G.nV) := Relation.EqvGen.refl _
        simp only [hrefl, true_and, and_true, eq_comm]
        tauto
      · subst hb
        rw [stepBSlots_eq_0 G slots a ha]
        simp only [stepBSlots, ↓reduceIte, compRel_addVert_last_iff, hsymV,
          Fin.castSucc_ne_last, false_or, true_and, and_true, and_false, false_and, or_false,
          compRel_addVert_cast, shiftSlot0, frontierPart_spec G slots A]
        have hrefl : CompRel (addVertG G) A (Fin.last G.nV) (Fin.last G.nV) := Relation.EqvGen.refl _
        simp only [hrefl, true_and, and_true, eq_comm]
        tauto
      · rw [stepBSlots_eq_0 G slots a ha, stepBSlots_eq_0 G slots b hb]
        simp only [hsymV, Fin.castSucc_ne_last, and_false, false_and, or_false, compRel_addVert_cast,
          frontierPart_spec G slots A]
        tauto
    rw [hcore]
    by_cases h01 : partAt (frontierPart G slots A) 0 = partAt (frontierPart G slots A) 1
    · simp only [h01, decide_true, ↓reduceIte, sc0Fn_spec]
      constructor
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h
        · exact h1.trans h2.symm
        · exact h1.trans h2.symm
      · exact Or.inl
    · simp only [h01, decide_false, Bool.false_eq_true, ↓reduceIte, sm01Fn_spec]
  unfold stepBDP
  unfold Matches at hM
  simp_rw [hM]
  have hsplit : ∀ i : Fin 203,
      (if sfFn i = j then (∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0) else 0) +
      (if sc0Fn i = j then (if same01Fn i then (q - 1) *
          (∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
            (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0)
        else -(∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
            (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0)) else 0) +
      (if sc1Fn i = j then -(∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0) else 0) +
      (if !same01Fn i ∧ sm01Fn i = j then (∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0) else 0) =
      ∑ A : Finset (Fin G.nE),
        if frontierPart G slots A = i then
          ((if sfFn i = j then (1 : R) else 0) +
           (if sc0Fn i = j then (if same01Fn i then q - 1 else -1) else 0) +
           (if sc1Fn i = j then -1 else 0) +
           (if !same01Fn i ∧ sm01Fn i = j then 1 else 0)) *
          ((-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV))
        else 0 := by
    intro i
    have hpull : ∀ (c : R),
        c * (∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          (-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV) else 0) =
        ∑ A : Finset (Fin G.nE), if frontierPart G slots A = i then
          c * ((-1 : R) ^ A.card * q ^ (A.card + compCount G A - G.nV)) else 0 := fun c => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
    rw [← hpull]
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  let fi := frontierPart G slots A
  have hc1 : (emb1 A).card = A.card := Finset.card_map _
  have hcFF : (embFF A).card = A.card := by simp [embFF, embedEdge, hc1]
  have hcTF : (embTF A).card = A.card + 1 := by
    dsimp only [embTF]
    rw [embedEdge, Finset.card_map, Finset.card_insert_of_notMem (last_notMem_embedEdge Gv A), hc1]
  have hcFT : (embFT A).card = A.card + 1 := by
    rw [Finset.card_insert_of_notMem (last_notMem_embedEdge G1 _), hcFF]
  have hcTT : (embTT A).card = A.card + 2 := by
    rw [Finset.card_insert_of_notMem (last_notMem_embedEdge G1 _), hcTF]
  have hccFF : compCount G' (embFF A) = compCount G A + 1 := by
    dsimp only [embFF, emb1, G', stepBG, G1, Gv]
    rw [compCount_addEdgeRaw_embed, compCount_addEdgeRaw_embed, compCount_addVert]
  have hdiff1 : ¬ CompRel G1 (emb1 A) (G1.src e1) (G1.tgt e1) := by
    dsimp only [G1, e1, emb1, Gv]
    rw [Fin.snoc_last, Fin.snoc_last, compRel_addEdgeRaw_embed, hsymV]
    exact Fin.castSucc_ne_last (slots 0)
  have hccTF : compCount G' (embTF A) = compCount G A := by
    have h1 := compCount_insert_diff hdiff1
    have h2 : compCount G1 (emb1 A) = compCount G A + 1 := by
      dsimp only [G1, emb1, Gv]
      rw [compCount_addEdgeRaw_embed, compCount_addVert]
    have h3 : compCount G' (embTF A) = compCount G1 (insert e1 (emb1 A)) :=
      compCount_addEdgeRaw_embed G1 _ _ _
    omega
  have hdiff2 : ¬ CompRel G' (embFF A) (G'.src e2') (G'.tgt e2') := by
    dsimp only [G', stepBG, e2', embFF, emb1, G1, Gv]
    rw [Fin.snoc_last, Fin.snoc_last, compRel_addEdgeRaw_embed, compRel_addEdgeRaw_embed, hsymV]
    exact Fin.castSucc_ne_last (slots 1)
  have hccFT : compCount G' (embFT A) = compCount G A := by
    have h1 := compCount_insert_diff hdiff2
    dsimp only [embFT]
    omega
  have hle := card_le_add_compCount G A
  have heFF : A.card + (compCount G A + 1) - (G.nV + 1) = A.card + compCount G A - G.nV := by omega
  have heTF : A.card + 1 + compCount G A - (G.nV + 1) = A.card + compCount G A - G.nV := by omega
  change _ =
    ((if frontierPart G' s' (embFF A) = j then
        (-1 : R) ^ (embFF A).card * q ^ ((embFF A).card + compCount G' (embFF A) - (G.nV + 1)) else 0) +
     (if frontierPart G' s' (embTF A) = j then
        (-1 : R) ^ (embTF A).card * q ^ ((embTF A).card + compCount G' (embTF A) - (G.nV + 1)) else 0)) +
    ((if frontierPart G' s' (embFT A) = j then
        (-1 : R) ^ (embFT A).card * q ^ ((embFT A).card + compCount G' (embFT A) - (G.nV + 1)) else 0) +
     (if frontierPart G' s' (embTT A) = j then
        (-1 : R) ^ (embTT A).card * q ^ ((embTT A).card + compCount G' (embTT A) - (G.nV + 1)) else 0))
  rw [hfpFF A, hfpTF A, hfpFT A, hfpTT A, hcFF, hcTF, hcFT, hcTT, hccFF, hccTF, hccFT, heFF, heTF]
  have hs01_iff : same01Fn fi = true ↔
      CompRel G' (embTF A) (G'.src e2') (G'.tgt e2') := by
    rw [same01Fn_spec, decide_eq_true_iff]
    dsimp only [G', stepBG, e2', embTF, fi]
    rw [Fin.snoc_last, Fin.snoc_last, compRel_addEdgeRaw_embed, hrelG1_TF]
    simp only [hsymV, Fin.castSucc_ne_last, and_true, false_and, or_false, false_or,
      compRel_addVert_cast, frontierPart_spec G slots A]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  cases h01 : same01Fn fi
  · have hdiffTT : ¬ CompRel G' (embTF A) (G'.src e2') (G'.tgt e2') := by
      intro h; exact absurd (hs01_iff.mpr h) (by simp [h01])
    have hccTT : compCount G' (embTT A) + 1 = compCount G A := by
      have := compCount_insert_diff hdiffTT
      rwa [hccTF] at this
    have heTT : A.card + 2 + compCount G' (embTT A) - (G.nV + 1) = A.card + compCount G A - G.nV := by
      omega
    rw [heTT]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and]
    split_ifs <;> (try simp only [pow_succ]) <;> ring
  · have hsameTT : CompRel G' (embTF A) (G'.src e2') (G'.tgt e2') := hs01_iff.mp h01
    have hccTT : compCount G' (embTT A) = compCount G A := by
      rw [compCount_insert_same hsameTT, hccTF]
    have heTT : A.card + 2 + compCount G' (embTT A) - (G.nV + 1) = (A.card + compCount G A - G.nV) + 1 := by
      omega
    rw [heTT]
    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, false_and]
    split_ifs <;> (try simp only [pow_succ]) <;> ring

-- ============================================================================
-- Section 4: The Explicit 56-Vertex, 80-Edge Counterexample Graph G_final
-- ============================================================================

private def iterN {α : Type*} (f : α → α) : ℕ → α → α
  | 0, a => a
  | n + 1, a => f (iterN f n a)

abbrev G_init : FinGraph :=
  addEdgeRaw
    (addEdgeRaw
      (addEdgeRaw
        (addEdgeRaw
          (addEdgeRaw G0 1 2)
          2 3)
        3 4)
      4 5)
    5 0

def slicePair (P : Σ G : FinGraph, Fin 6 → Fin G.nV) : Σ G : FinGraph, Fin 6 → Fin G.nV :=
  let Ga := stepAG P.1 P.2
  let sa := stepASlots P.1 P.2
  ⟨stepBG Ga sa, stepBSlots Ga sa⟩

def finalState : Σ G : FinGraph, Fin 6 → Fin G.nV :=
  iterN slicePair 25 ⟨G_init, id⟩

def G_final : FinGraph := finalState.1

lemma G_final_nE : G_final.nE = 80 := by
  have hstep : ∀ n (P : Σ G : FinGraph, Fin 6 → Fin G.nV),
      (iterN slicePair n P).1.nE = P.1.nE + 3 * n := by
    intro n
    induction n with
    | zero => intro P; simp [iterN]
    | succ n ih =>
      intro P
      change (slicePair (iterN slicePair n P)).1.nE = P.1.nE + 3 * (n + 1)
      have h1 : (slicePair (iterN slicePair n P)).1.nE = (iterN slicePair n P).1.nE + 3 := by
        simp [slicePair, stepBG, stepAG, addEdgeRaw, addVertG]
      rw [h1, ih P]; omega
  simpa [G_final, finalState, G_init, G0, addEdgeRaw] using hstep 25 ⟨G_init, id⟩

def initDP (R : Type*) [CommRing R] (q : R) : Fin 203 → R :=
  addEdgeDP q 5 0 merge50Fn
    (addEdgeDP q 4 5 merge45Fn
      (addEdgeDP q 3 4 merge34Fn
        (addEdgeDP q 2 3 merge23Fn
          (addEdgeDP q 1 2 merge12Fn (initVec0 R)))))

def runDP (R : Type*) [CommRing R] (q : R) (n : ℕ) : Fin 203 → R :=
  iterN (fun v => stepBDP q (stepADP v)) n (initDP R q)

lemma matches_initDP {R : Type*} [CommRing R] (q : R) :
    Matches q G_init id (initDP R q) := by
  have h0 := matches_G0 q
  have h1 := matches_addEdge 1 2 merge12Fn merge12Fn_spec h0
  have h2 := matches_addEdge 2 3 merge23Fn merge23Fn_spec h1
  have h3 := matches_addEdge 3 4 merge34Fn merge34Fn_spec h2
  have h4 := matches_addEdge 4 5 merge45Fn merge45Fn_spec h3
  exact matches_addEdge 5 0 merge50Fn merge50Fn_spec h4

lemma matches_runDP {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    Matches q (iterN slicePair n ⟨G_init, id⟩).1
      (iterN slicePair n ⟨G_init, id⟩).2 (runDP R q n) := by
  induction n with
  | zero => exact matches_initDP q
  | succ n ih => exact matches_stepB (matches_stepA ih)

lemma addEdgeDP_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : R)
    (u v : Fin 6) (fn : Fin 203 → Fin 203) (vec : Fin 203 → R) (j : Fin 203) :
    φ (addEdgeDP q u v fn vec j) = addEdgeDP (φ q) u v fn (fun i => φ (vec i)) j := by
  unfold addEdgeDP
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add]
  congr 1
  · split_ifs <;> simp [map_mul, map_sub]
  · split_ifs <;> simp

lemma stepADP_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (vec : Fin 203 → R) (j : Fin 203) :
    φ (stepADP vec j) = stepADP (fun i => φ (vec i)) j := by
  unfold stepADP
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add]
  congr 1 <;> split_ifs <;> simp

lemma stepBDP_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : R)
    (vec : Fin 203 → R) (j : Fin 203) :
    φ (stepBDP q vec j) = stepBDP (φ q) (fun i => φ (vec i)) j := by
  unfold stepBDP
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add]
  congr 1
  · congr 1
    · congr 1
      · split_ifs <;> simp
      · split_ifs <;> simp [map_mul, map_sub]
    · split_ifs <;> simp
  · split_ifs <;> simp

lemma initDP_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : R) (j : Fin 203) :
    φ (initDP R q j) = initDP S (φ q) j := by
  unfold initDP
  simp_rw [addEdgeDP_map]
  have h0 : (fun i => φ (initVec0 R i)) = initVec0 S := by
    funext i; unfold initVec0; split_ifs <;> simp
  rw [h0]

lemma runDP_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : R) (n : ℕ) (j : Fin 203) :
    φ (runDP R q n j) = runDP S (φ q) n j := by
  induction n generalizing j with
  | zero => exact initDP_map φ q j
  | succ n ih =>
    change φ (stepBDP q (stepADP (runDP R q n)) j) = stepBDP (φ q) (stepADP (runDP S (φ q) n)) j
    rw [stepBDP_map]
    simp_rw [stepADP_map]
    have hfun : (fun i => φ (runDP R q n i)) = runDP S (φ q) n := funext ih
    exact congrArg (fun f => stepBDP (φ q) (stepADP f) j) hfun

noncomputable def F_poly : Polynomial ℝ :=
  ∑ i : Fin 203, runDP (Polynomial ℝ) Polynomial.X 25 i

lemma F_poly_eval (x : ℝ) : F_poly.eval x = ∑ i : Fin 203, runDP ℝ x 25 i := by
  unfold F_poly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using runDP_map (Polynomial.evalRingHom x) Polynomial.X 25 i

lemma F_poly_eq_nzFlowCount (k : ℕ) (hk : 1 ≤ k) :
    F_poly.eval (k : ℝ) =
      (OMA.S_opg_real_roots_of_the_flow_polynomial.nzFlowCount G_final.src G_final.tgt k : ℝ) := by
  have hm := matches_sum (matches_runDP (k : ℝ) 25)
  change (∑ i : Fin 203, runDP ℝ (k : ℝ) 25 i) =
    ∑ A : Finset (Fin G_final.nE), (-1 : ℝ) ^ A.card * (k : ℝ) ^ (A.card + compCount G_final A - G_final.nV) at hm
  rw [F_poly_eval, hm]
  have ht := tutte_flow_formula G_final hk
  have hcast : (OMA.S_opg_real_roots_of_the_flow_polynomial.nzFlowCount G_final.src G_final.tgt k : ℝ) =
      ∑ A : Finset (Fin G_final.nE),
        (-1 : ℝ) ^ (G_final.nE - A.card) * (k : ℝ) ^ (A.card + compCount G_final A - G_final.nV) := by
    have h := congrArg (Int.cast : ℤ → ℝ) ht
    push_cast at h
    exact h
  rw [hcast]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hle : A.card ≤ G_final.nE := by simpa using Finset.card_le_univ A
  have heven : G_final.nE = 80 := G_final_nE
  have hsign : (-1 : ℝ) ^ (G_final.nE - A.card) = (-1 : ℝ) ^ A.card := by
    have hsum : (G_final.nE - A.card) + A.card = 2 * 40 := by omega
    have h1 : (-1 : ℝ) ^ (G_final.nE - A.card) * (-1 : ℝ) ^ A.card = 1 := by
      rw [← pow_add, hsum, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ A.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ (G_final.nE - A.card)
        = (-1 : ℝ) ^ (G_final.nE - A.card) * ((-1 : ℝ) ^ A.card * (-1 : ℝ) ^ A.card) := by
            rw [h2, mul_one]
      _ = ((-1 : ℝ) ^ (G_final.nE - A.card) * (-1 : ℝ) ^ A.card) * (-1 : ℝ) ^ A.card := by ring
      _ = (-1 : ℝ) ^ A.card := by rw [h1, one_mul]
  rw [hsign]

-- ============================================================================
-- Section 5: Kernel-Checked Balanced Binary Tree Evaluation at q = 33/8
-- ============================================================================

private inductive Tree (α : Type) : Nat → Type
  | leaf : α → Tree α 0
  | node : ∀ {n}, Tree α n → Tree α n → Tree α (n + 1)

private def Tree.zero : ∀ n, Tree Int n
  | 0 => .leaf 0
  | n + 1 => let z := Tree.zero n; .node z z

private def Tree.get : ∀ {n}, Tree Int n → Nat → Int
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

private def Tree.addAt : ∀ {n}, Tree Int n → Nat → Int → Tree Int n
  | 0, .leaf v, _, d => .leaf (v + d)
  | _ + 1, .node l r, i, d =>
      if i % 2 = 0 then .node (l.addAt (i / 2) d) r
      else .node l (r.addAt (i / 2) d)

private def Tree.sum : ∀ {n}, Tree Int n → Int
  | 0, .leaf v => v
  | _ + 1, .node l r => l.sum + r.sum

private lemma Tree.get_zero (n i : Nat) : (Tree.zero n).get i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [Tree.zero, Tree.get]
    split_ifs <;> exact ih _

private lemma Tree.get_addAt {n : Nat} (t : Tree Int n) (i j : Nat) (d : Int)
    (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    (t.addAt i d).get j = t.get j + (if i = j then d else 0) := by
  induction n generalizing i j with
  | zero =>
    cases t with
    | leaf v =>
      have : i = j := by omega
      simp [Tree.addAt, Tree.get, this]
  | succ n ih =>
    cases t with
    | node l r =>
      have hi2 : i / 2 < 2 ^ n := by rw [pow_succ'] at hi; omega
      have hj2 : j / 2 < 2 ^ n := by rw [pow_succ'] at hj; omega
      simp only [Tree.addAt, Tree.get]
      by_cases hp : i % 2 = 0 <;> by_cases hq : j % 2 = 0
      · simp only [hp, hq, ↓reduceIte, Tree.get, ih l (i / 2) (j / 2) hi2 hj2]
        have hiff : i / 2 = j / 2 ↔ i = j := by omega
        simp [hiff]
      · simp only [hp, hq, ↓reduceIte, Tree.get]
        have hne : i ≠ j := by omega
        simp [hne]
      · simp only [hp, hq, ↓reduceIte, Tree.get]
        have hne : i ≠ j := by omega
        simp [hne]
      · simp only [hp, hq, ↓reduceIte, Tree.get, ih r (i / 2) (j / 2) hi2 hj2]
        have hiff : i / 2 = j / 2 ↔ i = j := by omega
        simp [hiff]

private lemma Tree.sum_eq_sum_range : ∀ {n : Nat} (t : Tree Int n),
    t.sum = ∑ i ∈ Finset.range (2 ^ n), t.get i := by
  intro n
  induction n with
  | zero =>
    intro t; cases t with | leaf v => simp [Tree.sum, Tree.get]
  | succ n ih =>
    intro t; cases t with
    | node l r =>
      rw [Tree.sum, ih l, ih r]
      have hsplit : Finset.range (2 ^ (n + 1)) =
          (Finset.range (2 ^ n)).image (fun k => 2 * k) ∪
          (Finset.range (2 ^ n)).image (fun k => 2 * k + 1) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image, pow_succ']
        constructor
        · intro hx
          by_cases h : x % 2 = 0
          · left; exact ⟨x / 2, by omega, by omega⟩
          · right; exact ⟨x / 2, by omega, by omega⟩
        · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
      have hdisj : Disjoint ((Finset.range (2 ^ n)).image (fun k => 2 * k))
          ((Finset.range (2 ^ n)).image (fun k => 2 * k + 1)) := by
        rw [Finset.disjoint_left]
        rintro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
        omega
      rw [hsplit, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => by omega),
          Finset.sum_image (fun a _ b _ h => by omega)]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp [Tree.get]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp [Tree.get, h2]

private def addEdgeTree (pairs : List (Nat × Nat)) (t : Tree Int 8) : Tree Int 8 :=
  pairs.foldl (fun acc (i, m) =>
    let v := t.get i
    if v == 0 then acc else (acc.addAt i v).addAt m (-v)) (Tree.zero 8)

private def tInit0 : Tree Int 8 := (Tree.zero 8).addAt discIdx.val 1
private def tInit1 : Tree Int 8 := addEdgeTree merge12Pairs tInit0
private def tInit2 : Tree Int 8 := addEdgeTree merge23Pairs tInit1
private def tInit3 : Tree Int 8 := addEdgeTree merge34Pairs tInit2
private def tInit4 : Tree Int 8 := addEdgeTree merge45Pairs tInit3
private def tInit5 : Tree Int 8 := addEdgeTree merge50Pairs tInit4

private def stepATree (t : Tree Int 8) : Tree Int 8 :=
  iso0Pairs.foldl (fun acc (i, j) =>
    let v := t.get i
    if v == 0 then acc else (acc.addAt i (-v)).addAt j v) (Tree.zero 8)

private def stepBTree (t : Tree Int 8) : Tree Int 8 :=
  stepBTuples.foldl (fun acc (i, j1, j2, j3, s01, j4) =>
    let v := t.get i
    if v == 0 then acc else
      let a1 := acc.addAt j1 (8 * v)
      let a2 := a1.addAt j2 (if s01 then 25 * v else (-8) * v)
      let a3 := a2.addAt j3 ((-8) * v)
      if s01 then a3 else a3.addAt j4 (8 * v)) (Tree.zero 8)

private def runTree (n : ℕ) : Tree Int 8 :=
  iterN (fun t => stepBTree (stepATree t)) n tInit5

private lemma merge12Pairs_eq :
    merge12Pairs = (List.finRange 203).map (fun i => (i.val, (merge12Fn i).val)) := by decide +kernel
private lemma merge23Pairs_eq :
    merge23Pairs = (List.finRange 203).map (fun i => (i.val, (merge23Fn i).val)) := by decide +kernel
private lemma merge34Pairs_eq :
    merge34Pairs = (List.finRange 203).map (fun i => (i.val, (merge34Fn i).val)) := by decide +kernel
private lemma merge45Pairs_eq :
    merge45Pairs = (List.finRange 203).map (fun i => (i.val, (merge45Fn i).val)) := by decide +kernel
private lemma merge50Pairs_eq :
    merge50Pairs = (List.finRange 203).map (fun i => (i.val, (merge50Fn i).val)) := by decide +kernel

private lemma iso0Pairs_eq :
    iso0Pairs = (List.finRange 203).map (fun i => (i.val, (iso0Fn i).val)) := by decide +kernel

private lemma stepBTuples_eq :
    stepBTuples = (List.finRange 203).map
      (fun i => (i.val, (sfFn i).val, (sc0Fn i).val, (sc1Fn i).val, same01Fn i, (sm01Fn i).val)) := by
  decide +kernel

private lemma foldl_addAt_get {α : Type} (l : List α) (t0 : Tree Int 8)
    (g : α → Tree Int 8 → Tree Int 8) (h : α → Nat → Int)
    (hg : ∀ x t (k : Nat), k < 256 → (g x t).get k = t.get k + h x k)
    (k : Nat) (hk : k < 256) :
    (l.foldl (fun acc x => g x acc) t0).get k = t0.get k + (l.map (fun x => h x k)).sum := by
  induction l generalizing t0 with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (g a t0), hg a t0 k hk]
    ring

private lemma addEdgeTree_get (pairs : List (Nat × Nat)) (fn : Fin 203 → Fin 203)
    (hpairs : pairs = (List.finRange 203).map (fun i => (i.val, (fn i).val)))
    (t : Tree Int 8) (k : Nat) (hk : k < 256) :
    (addEdgeTree pairs t).get k =
      ∑ i : Fin 203,
        ((if i.val = k then t.get i.val else 0) + (if (fn i).val = k then -(t.get i.val) else 0)) := by
  unfold addEdgeTree
  rw [hpairs, List.foldl_map]
  have hstep := foldl_addAt_get (List.finRange 203) (Tree.zero 8)
    (fun i acc =>
      let v := t.get i.val
      if v == 0 then acc else (acc.addAt i.val v).addAt (fn i).val (-v))
    (fun i k => (if i.val = k then t.get i.val else 0) + (if (fn i).val = k then -(t.get i.val) else 0))
    (fun i acc k hk => by
      dsimp only
      by_cases hv : t.get i.val = 0
      · simp [hv]
      · have hv' : (t.get i.val == 0) = false := beq_false_of_ne hv
        simp only [hv', Bool.false_eq_true, ↓reduceIte]
        rw [Tree.get_addAt _ _ _ _ (by omega) (by omega),
            Tree.get_addAt _ _ _ _ (by omega) (by omega)]
        ring)
    k hk
  rw [hstep, Tree.get_zero, zero_add]
  rw [← Fin.sum_univ_def]

private lemma stepATree_get (t : Tree Int 8) (k : Nat) (hk : k < 256) :
    (stepATree t).get k =
      ∑ i : Fin 203,
        ((if i.val = k then -(t.get i.val) else 0) + (if (iso0Fn i).val = k then t.get i.val else 0)) := by
  unfold stepATree
  rw [iso0Pairs_eq, List.foldl_map]
  have hstep := foldl_addAt_get (List.finRange 203) (Tree.zero 8)
    (fun i acc =>
      let v := t.get i.val
      if v == 0 then acc else (acc.addAt i.val (-v)).addAt (iso0Fn i).val v)
    (fun i k => (if i.val = k then -(t.get i.val) else 0) + (if (iso0Fn i).val = k then t.get i.val else 0))
    (fun i acc k hk => by
      dsimp only
      by_cases hv : t.get i.val = 0
      · simp [hv]
      · have hv' : (t.get i.val == 0) = false := beq_false_of_ne hv
        simp only [hv', Bool.false_eq_true, ↓reduceIte]
        rw [Tree.get_addAt _ _ _ _ (by omega) (by omega),
            Tree.get_addAt _ _ _ _ (by omega) (by omega)]
        ring)
    k hk
  rw [hstep, Tree.get_zero, zero_add]
  rw [← Fin.sum_univ_def]

private lemma stepBTree_get (t : Tree Int 8) (k : Nat) (hk : k < 256) :
    (stepBTree t).get k =
      ∑ i : Fin 203,
        ((if (sfFn i).val = k then 8 * t.get i.val else 0) +
         (if (sc0Fn i).val = k then (if same01Fn i then 25 * t.get i.val else (-8) * t.get i.val) else 0) +
         (if (sc1Fn i).val = k then (-8) * t.get i.val else 0) +
         (if !same01Fn i ∧ (sm01Fn i).val = k then 8 * t.get i.val else 0)) := by
  unfold stepBTree
  rw [stepBTuples_eq, List.foldl_map]
  have hstep := foldl_addAt_get (List.finRange 203) (Tree.zero 8)
    (fun i acc =>
      let v := t.get i.val
      if v == 0 then acc else
        let a1 := acc.addAt (sfFn i).val (8 * v)
        let a2 := a1.addAt (sc0Fn i).val (if same01Fn i then 25 * v else (-8) * v)
        let a3 := a2.addAt (sc1Fn i).val ((-8) * v)
        if same01Fn i then a3 else a3.addAt (sm01Fn i).val (8 * v))
    (fun i k =>
      (if (sfFn i).val = k then 8 * t.get i.val else 0) +
      (if (sc0Fn i).val = k then (if same01Fn i then 25 * t.get i.val else (-8) * t.get i.val) else 0) +
      (if (sc1Fn i).val = k then (-8) * t.get i.val else 0) +
      (if !same01Fn i ∧ (sm01Fn i).val = k then 8 * t.get i.val else 0))
    (fun i acc k hk => by
      dsimp only
      by_cases hv : t.get i.val = 0
      · simp [hv]
      · have hv' : (t.get i.val == 0) = false := beq_false_of_ne hv
        simp only [hv', Bool.false_eq_true, ↓reduceIte]
        cases hs : same01Fn i
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and]
          rw [Tree.get_addAt _ _ _ _ (by omega) (by omega),
              Tree.get_addAt _ _ _ _ (by omega) (by omega),
              Tree.get_addAt _ _ _ _ (by omega) (by omega),
              Tree.get_addAt _ _ _ _ (by omega) (by omega)]
          ring
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, false_and, add_zero]
          rw [Tree.get_addAt _ _ _ _ (by omega) (by omega),
              Tree.get_addAt _ _ _ _ (by omega) (by omega),
              Tree.get_addAt _ _ _ _ (by omega) (by omega)]
          ring)
    k hk
  rw [hstep, Tree.get_zero, zero_add]
  rw [← Fin.sum_univ_def]

private lemma tInit0_noCycle : ∀ i : Fin 203, partAt i 1 = partAt i 2 → tInit0.get i.val = 0 := by
  decide +kernel
private lemma tInit1_noCycle : ∀ i : Fin 203, partAt i 2 = partAt i 3 → tInit1.get i.val = 0 := by
  decide +kernel
private lemma tInit2_noCycle : ∀ i : Fin 203, partAt i 3 = partAt i 4 → tInit2.get i.val = 0 := by
  decide +kernel
private lemma tInit3_noCycle : ∀ i : Fin 203, partAt i 4 = partAt i 5 → tInit3.get i.val = 0 := by
  decide +kernel
private lemma tInit4_noCycle : ∀ i : Fin 203, partAt i 5 = partAt i 0 → tInit4.get i.val = 0 := by
  decide +kernel

private lemma addEdgeTree_matches_real (q : ℝ) (u v : Fin 6)
    (pairs : List (Nat × Nat)) (fn : Fin 203 → Fin 203)
    (hpairs : pairs = (List.finRange 203).map (fun i => (i.val, (fn i).val)))
    (t : Tree Int 8) (vec : Fin 203 → ℝ)
    (hmatch : ∀ i : Fin 203, (t.get i.val : ℝ) = vec i)
    (hnc : ∀ i : Fin 203, partAt i u = partAt i v → t.get i.val = 0)
    (j : Fin 203) :
    ((addEdgeTree pairs t).get j.val : ℝ) = addEdgeDP q u v fn vec j := by
  rw [addEdgeTree_get pairs fn hpairs t j.val (by omega)]
  unfold addEdgeDP
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [← hmatch i]
  have h1 : (i.val = j.val) ↔ (i = j) := Fin.ext_iff.symm
  have h2 : ((fn i).val = j.val) ↔ (fn i = j) := Fin.ext_iff.symm
  by_cases huv : partAt i u = partAt i v
  · have hz := hnc i huv
    simp [huv, hz, h1, h2]
  · simp [huv, h1, h2]

private lemma tInit5_matches_real (q : ℝ) (j : Fin 203) :
    (tInit5.get j.val : ℝ) = initDP ℝ q j := by
  have h0 : ∀ i : Fin 203, (tInit0.get i.val : ℝ) = initVec0 ℝ i := fun i => by
    unfold tInit0 initVec0
    rw [Tree.get_addAt _ _ _ _ (by omega) (by omega), Tree.get_zero, zero_add]
    have : discIdx.val = i.val ↔ i = discIdx := by
      constructor
      · intro h; exact (Fin.ext h).symm
      · intro h; exact congrArg Fin.val h.symm
    by_cases hi : i = discIdx <;> simp [hi, this]
  have h1 := addEdgeTree_matches_real q 1 2 merge12Pairs merge12Fn merge12Pairs_eq tInit0 (initVec0 ℝ) h0 tInit0_noCycle
  have h2 := addEdgeTree_matches_real q 2 3 merge23Pairs merge23Fn merge23Pairs_eq tInit1 _ h1 tInit1_noCycle
  have h3 := addEdgeTree_matches_real q 3 4 merge34Pairs merge34Fn merge34Pairs_eq tInit2 _ h2 tInit2_noCycle
  have h4 := addEdgeTree_matches_real q 4 5 merge45Pairs merge45Fn merge45Pairs_eq tInit3 _ h3 tInit3_noCycle
  exact addEdgeTree_matches_real q 5 0 merge50Pairs merge50Fn merge50Pairs_eq tInit4 _ h4 tInit4_noCycle j

private lemma runTree_matches_real (n : ℕ) :
    ∀ j : Fin 203, ((runTree n).get j.val : ℝ) = (8 : ℝ) ^ n * runDP ℝ (33 / 8 : ℝ) n j := by
  induction n with
  | zero =>
    intro j
    simp only [runTree, runDP, iterN, pow_zero, one_mul]
    exact tInit5_matches_real (33 / 8 : ℝ) j
  | succ n ih =>
    intro j
    change ((stepBTree (stepATree (runTree n))).get j.val : ℝ) =
      (8 : ℝ) ^ (n + 1) * stepBDP (33 / 8 : ℝ) (stepADP (runDP ℝ (33 / 8 : ℝ) n)) j
    rw [stepBTree_get _ j.val (by omega)]
    unfold stepBDP
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    have hA : ((stepATree (runTree n)).get i.val : ℝ) =
        (8 : ℝ) ^ n * stepADP (runDP ℝ (33 / 8 : ℝ) n) i := by
      rw [stepATree_get _ i.val (by omega)]
      unfold stepADP
      rw [Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      rw [ih m]
      have h1 : m.val = i.val ↔ m = i := Fin.ext_iff.symm
      have h2 : (iso0Fn m).val = i.val ↔ iso0Fn m = i := Fin.ext_iff.symm
      simp only [h1, h2]
      split_ifs <;> ring
    rw [hA]
    have hsf : (sfFn i).val = j.val ↔ sfFn i = j := Fin.ext_iff.symm
    have hsc0 : (sc0Fn i).val = j.val ↔ sc0Fn i = j := Fin.ext_iff.symm
    have hsc1 : (sc1Fn i).val = j.val ↔ sc1Fn i = j := Fin.ext_iff.symm
    have hsm01 : (sm01Fn i).val = j.val ↔ sm01Fn i = j := Fin.ext_iff.symm
    simp only [hsf, hsc0, hsc1, hsm01, pow_succ]
    cases hs : same01Fn i <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, true_and, false_and] <;> split_ifs <;> ring

private lemma stepBTree_zero_tail (t : Tree Int 8) (k : Nat) (hk1 : 203 ≤ k) (hk2 : k < 256) :
    (stepBTree t).get k = 0 := by
  rw [stepBTree_get t k hk2]
  apply Finset.sum_eq_zero
  intro i _
  have h1 : (sfFn i).val ≠ k := by omega
  have h2 : (sc0Fn i).val ≠ k := by omega
  have h3 : (sc1Fn i).val ≠ k := by omega
  have h4 : (sm01Fn i).val ≠ k := by omega
  simp [h1, h2, h3, h4]

private lemma runTree25_sum_eq :
    ((runTree 25).sum : ℝ) = (8 : ℝ) ^ 25 * F_poly.eval (33 / 8 : ℝ) := by
  rw [Tree.sum_eq_sum_range]
  have hsplit : Finset.range (2 ^ 8) =
      Finset.range 203 ∪ Finset.Ico 203 256 := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 203) (Finset.Ico 203 256) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ k ∈ Finset.Ico 203 256, (runTree 25).get k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_Ico] at hk
    change (stepBTree (stepATree (runTree 24))).get k = 0
    exact stepBTree_zero_tail _ k hk.1 hk.2
  rw [htail, add_zero, F_poly_eval, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (runTree 25).get k) 203]
  push_cast
  refine Finset.sum_congr rfl fun j _ => runTree_matches_real 25 j

private lemma runTree25_sum_neg : (runTree 25).sum < 0 := by
  decide +kernel

end FlowPolyDisproof

open FlowPolyDisproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_real_roots_of_the_flow_polynomial.main) := by
  intro hmain
  have hF_neg : F_poly.eval (33 / 8 : ℝ) < 0 := by
    have hsum : ((runTree 25).sum : ℝ) < 0 := by exact_mod_cast runTree25_sum_neg
    rw [runTree25_sum_eq] at hsum
    have hpow : (0 : ℝ) < (8 : ℝ) ^ 25 := by positivity
    nlinarith
  have hF_ne : F_poly ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hF_neg
    linarith
  have hF_5 : 0 ≤ F_poly.eval (5 : ℝ) := by
    have := F_poly_eq_nzFlowCount 5 (by decide)
    rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num] at this
    rw [this]
    exact Nat.cast_nonneg _
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (F_poly.eval (33 / 8 : ℝ)) (F_poly.eval (5 : ℝ)) :=
    ⟨hF_neg.le, hF_5⟩
  obtain ⟨x, hxIcc, hxroot⟩ := intermediate_value_Icc (by norm_num : (33 / 8 : ℝ) ≤ 5)
    F_poly.continuous.continuousOn hzero_mem
  have hle4 : x ≤ 4 := hmain (Fin G_final.nV) (Fin G_final.nE) G_final.src G_final.tgt
    F_poly F_poly_eq_nzFlowCount hF_ne x hxroot
  have hgt4 : (4 : ℝ) < x := lt_of_lt_of_le (by norm_num : (4 : ℝ) < 33 / 8) hxIcc.1
  linarith
