import OMAStatements.S_mo_91503

open Set Function SimpleGraph
open scoped BigOperators Topology

namespace OMA.X_mo_91503

open OMA.S_mo_91503

structure Bags {V : Type} (G : SimpleGraph V) (w : ℕ) {I : Type}
    (T : SimpleGraph I) where
  bag : I → Finset V
  small : ∀ i, (bag i).card ≤ w+1
  edge : ∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  connected : ∀ v, (T.induce {i | v ∈ bag i}).Connected

lemma reachable_retract {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (r : V → W) (hr : ∀ {a b}, G.Adj a b → r a = r b ∨ H.Adj (r a) (r b))
    {a b : V} (h : G.Reachable a b) : H.Reachable (r a) (r b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | cons h _ ih =>
    rcases hr h with he | ha
    · rwa [he]
    · exact ha.reachable.trans ih

lemma retract_connected {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (r : V → W) (hr : ∀ {a b}, G.Adj a b → r a = r b ∨ H.Adj (r a) (r b))
    (hs : Surjective r) (hG : G.Connected) : H.Connected := by
  refine { preconnected := ?_, nonempty := hG.nonempty.map r }
  intro a b
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨y,rfl⟩ := hs b
  exact reachable_retract r hr (hG x y)

lemma card_without {V : Type} [Fintype V] (x : V) [hcomp : Fintype ↑({x}ᶜ : Set V)] :
    Fintype.card ↑({x}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  let hsing : Fintype ↑({x} : Set V) := Fintype.ofFinite _
  calc
    _ = Fintype.card V - @Fintype.card ↑({x} : Set V) hsing :=
      @Fintype.card_subtype_compl V _ (fun i => i ∈ ({x} : Set V)) hsing hcomp
    _ = _ := by
      congr 1
      let e : ↑({x} : Set V) ≃ Unit :=
        ⟨fun _ => (), fun _ => ⟨x, by simp⟩,
          fun a => Subtype.ext (Set.mem_singleton_iff.mp a.property).symm,
          fun _ => Subsingleton.elim _ _⟩
      exact (Fintype.card_congr e).trans Fintype.card_unit

noncomputable def cut_leaf_bag {V I : Type} [Fintype I] {G : SimpleGraph V} {w : ℕ}
    {T : SimpleGraph I} (B : Bags G w T) {x s : I} (hxs : x ≠ s)
    (hx : ∀ y, T.Adj x y → y = s) (hs : B.bag x ⊆ B.bag s) :
    Bags G w (T.induce ({x}ᶜ : Set I)) := by
  classical
  refine ⟨fun i => B.bag i.val, fun i => B.small i.val, ?_, ?_⟩
  · intro u v h
    obtain ⟨i, hu, hv⟩ := B.edge u v h
    by_cases he : i = x
    · subst i
      exact ⟨⟨s, by simpa using hxs.symm⟩,hs hu,hs hv⟩
    · exact ⟨⟨i, by simpa using he⟩,hu,hv⟩
  · intro v
    let r (i : {i : I | v ∈ B.bag i}) :
        {j : ({x}ᶜ : Set I) | v ∈ B.bag j.val} :=
      if hi : i.val = x then ⟨⟨s, by simpa using hxs.symm⟩, hs (hi ▸ i.property)⟩
      else ⟨⟨i.val, by simpa using hi⟩, i.property⟩
    refine retract_connected r ?_ ?_ (B.connected v)
    · intro a b hab
      have h : T.Adj a.val b.val := hab
      by_cases ha : a.val = x
      · have hb : b.val = s := hx b.val (ha ▸ h)
        have hb' : b.val ≠ x := hb ▸ hxs.symm
        left
        apply Subtype.ext
        apply Subtype.ext
        change (r a).val.val = (r b).val.val
        simpa only [r, dif_pos ha, dif_neg hb'] using hb.symm
      · by_cases hb : b.val = x
        · have ha' : a.val = s := hx a.val (hb ▸ h.symm)
          left
          apply Subtype.ext
          apply Subtype.ext
          change (r a).val.val = (r b).val.val
          simpa only [r, dif_neg ha, dif_pos hb] using ha'
        · right
          change T.Adj (r a).val.val (r b).val.val
          simpa only [r, dif_neg ha, dif_neg hb] using h
    · intro a
      refine ⟨⟨a.val.val,a.property⟩, ?_⟩
      have ha : a.val.val ≠ x := a.val.property
      apply Subtype.ext
      apply Subtype.ext
      change (r ⟨a.val.val,a.property⟩).val.val = a.val.val
      simp only [r, dif_neg ha]

lemma unique_bag_of_leaf {V I : Type} {G : SimpleGraph V} {w : ℕ} {T : SimpleGraph I}
    (B : Bags G w T) {x s : I} (hx : ∀ y, T.Adj x y → y = s)
    {v : V} (hv : v ∈ B.bag x) (hvs : v ∉ B.bag s) :
    ∀ y, v ∈ B.bag y → y = x := by
  intro y hy
  by_contra hne
  let a : {i : I | v ∈ B.bag i} := ⟨x,hv⟩
  let b : {i : I | v ∈ B.bag i} := ⟨y,hy⟩
  have hab : a ≠ b := fun he => hne (congrArg Subtype.val he).symm
  have h := mem_support_of_reachable hab (B.connected v a b)
  obtain ⟨c,hc⟩ := (mem_support _).1 h
  have htc : T.Adj x c.val := hc
  exact hvs (hx c.val htc ▸ c.property)

lemma degree_from_bag {V I : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph I} {w : ℕ}
    (B : Bags G w T) {v : V} {x : I} (hv : v ∈ B.bag x)
    (hx : ∀ y, v ∈ B.bag y → y = x) : G.degree v ≤ w := by
  rw [← card_neighborFinset_eq_degree]
  have hsubset : G.neighborFinset v ⊆ (B.bag x).erase v := by
    intro u hu
    have ha := (mem_neighborFinset _ _ _).mp hu
    obtain ⟨y, hyv, hyu⟩ := B.edge v u ha
    rw [hx y hyv] at hyu
    exact Finset.mem_erase.mpr ⟨ha.ne.symm, hyu⟩
  have hc := Finset.card_le_card hsubset
  rw [Finset.card_erase_of_mem hv] at hc
  have hd := B.small x
  omega

lemma exists_small_degree_of_bags {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : ℕ} :
    ∀ (k : ℕ) {I : Type} [Fintype I] (T : SimpleGraph I), Fintype.card I = k →
      T.IsTree → Bags G w T → ∃ v, G.degree v ≤ w := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro I hI T hk hT B
    classical
    rcases subsingleton_or_nontrivial I with hI' | hI'
    · obtain ⟨x⟩ := hT.connected.nonempty
      let v : V := Classical.choice inferInstance
      obtain ⟨⟨y,hy⟩⟩ := (B.connected v).nonempty
      use v
      exact degree_from_bag B hy (fun i _ => Subsingleton.elim i y)
    · obtain ⟨x,hx⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨s,hxs,hs⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
      by_cases hsub : B.bag x ⊆ B.bag s
      · let J : Type := ↑({x}ᶜ : Set I)
        let T' : SimpleGraph J := T.induce {x}ᶜ
        have hT' : T'.IsTree :=
          ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hx,
            hT.isAcyclic.of_comap (Function.Embedding.subtype _)⟩
        have hcard : Fintype.card J < k := by
          rw [card_without, hk]
          exact Nat.sub_lt (by rw [← hk]; exact Fintype.card_pos_iff.mpr hT.connected.nonempty) (by decide)
        exact ih _ hcard T' rfl hT' (cut_leaf_bag B hxs.ne hs hsub)
      · obtain ⟨v,hv,hn⟩ : ∃ v ∈ B.bag x, v ∉ B.bag s := by
          simpa [Finset.subset_iff, not_forall] using hsub
        exact ⟨v, degree_from_bag B hv (unique_bag_of_leaf B hs hv hn)⟩

noncomputable def restrict_bags {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph I} {w : ℕ} (B : Bags G w T) (x : V) :
    Bags (G.induce ({x}ᶜ : Set V)) w T := by
  classical
  refine ⟨fun i => Finset.univ.filter (fun v : ({x}ᶜ : Set V) => v.val ∈ B.bag i), ?_, ?_, ?_⟩
  · intro i
    apply le_trans _ (B.small i)
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun v hv => (Finset.mem_filter.mp hv).2) (fun _ _ _ _ h => Subtype.ext h)
  · intro u v h
    obtain ⟨i,hu,hv⟩ := B.edge u.val v.val h
    exact ⟨i, by simp [hu,hv]⟩
  · intro v
    have he : {i | v ∈ Finset.univ.filter
      (fun v : ({x}ᶜ : Set V) => v.val ∈ B.bag i)} = {i | v.val ∈ B.bag i} := by
      ext i
      simp
    rw [he]
    exact B.connected v.val

lemma edge_budget_of_bags :
    ∀ n : ℕ, ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
      {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph I} {w : ℕ},
      Fintype.card V = n → T.IsTree → Bags G w T →
      G.edgeFinset.card + (n-w).choose 2 ≤ n.choose 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V I hV hDec hI G hRel T w hn hT B
    classical
    by_cases hs : n ≤ w+1
    · rw [Nat.choose_eq_zero_of_lt (by omega : n-w < 2), add_zero, ← hn]
      exact card_edgeFinset_le_card_choose_two
    · let : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨v,hv⟩ := exists_small_degree_of_bags (Fintype.card I) T rfl hT B
      have hn' : Fintype.card ↑({v}ᶜ : Set V) = n-1 := by rw [card_without, hn]
      have h' := ih (n-1) (by omega) hn' hT (restrict_bags B v)
      rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet] at h'
      have hg := degree_le_card_edgeFinset (G := G) (v := v)
      have hC : n.choose 2 = (n-1).choose 2 + (n-1) := by
        rw [show n = (n-1)+1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
        simp
        omega
      have hD : (n-w).choose 2 = (n-1-w).choose 2 + (n-1-w) := by
        conv_lhs => rw [show n-w = (n-1-w)+1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
        exact Nat.add_comm _ _
      omega

lemma edge_budget {n w : ℕ} {G : SimpleGraph (Fin n)} (h : HasTreewidthAtMost G w) :
    G.edgeSet.ncard + (n-w).choose 2 ≤ n.choose 2 := by
  classical
  obtain ⟨m,T,hT,bag,hs,he,hc⟩ := h
  rw [Set.ncard_eq_toFinset_card']
  simpa only [edgeFinset] using
    edge_budget_of_bags n (Fintype.card_fin n) hT (⟨bag,hs,he,hc⟩ : Bags G w T)

def omitInside {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ¬ (u ∈ S ∧ v ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hh => h.2 ⟨hh.2,hh.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma omitInside_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    omitInside G S ≤ G := fun _ _ h => h.1

lemma omitInside_width {n w : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : n-S.card ≤ w) : HasTreewidthAtMost (omitInside G S) w := by
  classical
  let core := Sᶜ
  let bag : Fin (n+1) → Finset (Fin n) := Fin.cases core (fun v => insert v core)
  refine ⟨n+1, starGraph 0, isTree_starGraph 0, bag, ?_, ?_, ?_⟩
  · have hc : core.card ≤ w := by simpa [core, Finset.card_compl] using hS
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hc.trans (Nat.le_succ _)
    · change (insert j core).card ≤ w+1
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc)
  · intro u v h
    by_cases hu : u ∈ S
    · have hv : v ∉ S := fun hv => h.2 ⟨hu,hv⟩
      exact ⟨u.succ, by simp [bag], by simp [bag, core, hv]⟩
    · exact ⟨v.succ, by simp [bag, core, hu], by simp [bag]⟩
  · intro v
    by_cases hv : v ∈ core
    · have hm (i : Fin (n+1)) : v ∈ bag i := by
        refine Fin.cases hv (fun j => ?_) i
        simp [bag,hv]
      let f : starGraph (0 : Fin (n+1)) →g
          (starGraph (0 : Fin (n+1))).induce {i | v ∈ bag i} :=
        ⟨fun i => ⟨i,hm i⟩, fun h => h⟩
      exact (connected_starGraph _).map f (fun i => ⟨i.val, Subtype.ext rfl⟩)
    · have hh (i : Fin (n+1)) (hi : v ∈ bag i) : i = v.succ := by
        induction i using Fin.cases with
        | zero => exact (hv hi).elim
        | succ i =>
          simpa [bag,hv,eq_comm] using hi
      rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨v.succ, by simp [bag]⟩, fun i => ?_⟩
      have e : i = ⟨v.succ, by simp [bag]⟩ := Subtype.ext (hh i.val i.property)
      rw [e]

section Mix
variable {A B : Type*} [Fintype B] [DecidableEq B]

noncomputable def uniformPush (D : Finset A) (f : A → B) (y : B) : ℝ :=
  ∑ a ∈ D, if f a = y then (D.card : ℝ)⁻¹ else 0

lemma uniformPush_nonneg (D : Finset A) (f : A → B) (y : B) :
    0 ≤ uniformPush D f y := by
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · positivity
  · rfl

lemma uniformPush_support (D : Finset A) (f : A → B) {y : B}
    (h : uniformPush D f y ≠ 0) : ∃ a ∈ D, f a = y := by
  by_contra! hh
  apply h
  apply Finset.sum_eq_zero
  intro a ha
  exact if_neg (hh a ha)

lemma uniformPush_sum (D : Finset A) (f : A → B) (h : D.Nonempty) :
    ∑ y, uniformPush D f y = 1 := by
  simp only [uniformPush]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq', (Finset.card_pos.mpr h).ne']

lemma uniformPush_event (D : Finset A) (f : A → B) (P : B → Prop) [DecidablePred P] :
    ∑ y, (if P y then uniformPush D f y else 0) =
      ((D.filter fun a => P (f a)).card : ℝ) / D.card := by
  classical
  simp only [uniformPush]
  have he (y : B) : (if P y then (∑ a ∈ D, if f a = y then (D.card : ℝ)⁻¹ else 0) else 0) =
      ∑ a ∈ D, if P y ∧ f a = y then (D.card : ℝ)⁻¹ else 0 := by
    by_cases h : P y <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  have he' (a : A) : (∑ y, if P y ∧ f a = y then (D.card : ℝ)⁻¹ else 0) =
      if P (f a) then (D.card : ℝ)⁻¹ else 0 := by
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [he']
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

end Mix

lemma card_retained {n r : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ G.edgeSet) (D : Finset (Finset (Fin n))) (hD : D = Finset.univ.powersetCard r)
    (hr : r ≤ n) :
    (by classical exact ((D.filter fun S => e ∈ (omitInside G S).edgeSet).card : ℝ) / D.card) =
      1 - (r.choose 2 : ℝ) / (n.choose 2 : ℝ) := by
  classical
  revert he
  induction e using Sym2.inductionOn with
  | hf u v =>
    intro he
    have hadj : G.Adj u v := he
    have huv : u ≠ v := hadj.ne
    have hret (S : Finset (Fin n)) : s(u,v) ∈ (omitInside G S).edgeSet ↔
        ¬ ({u,v} : Finset (Fin n)) ⊆ S := by
      rw [mem_edgeSet]
      change G.Adj u v ∧ ¬ (u ∈ S ∧ v ∈ S) ↔ _
      simp [hadj, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    have hcard : D.card = n.choose r := by simp [hD, Finset.card_powersetCard]
    have hp : 0 < D.card := hcard.symm ▸ Nat.choose_pos hr
    have hn : 2 ≤ n := by
      have h : ({u,v} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa [huv] using h
    by_cases hr' : r < 2
    · rw [Nat.choose_eq_zero_of_lt hr', Nat.cast_zero, zero_div, sub_zero]
      have hall : D.filter (fun S => s(u,v) ∈ (omitInside G S).edgeSet) = D := by
        apply Finset.filter_true_of_mem
        intro S hS
        apply (hret S).mpr
        intro hSub
        have h := Finset.card_le_card hSub
        have hS' := (Finset.mem_powersetCard.mp (hD ▸ hS)).2
        rw [hS', Finset.card_pair huv] at h
        omega
      rw [hall, div_self (by positivity)]
    · have hcount : (D.filter fun S => ({u,v} : Finset (Fin n)) ⊆ S).card =
          (n-2).choose (r-2) := by
        rw [hD, Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _)]
        · simp [Finset.card_pair huv]
        · simpa [Finset.card_pair huv] using (show 2 ≤ r by omega)
      have hsub : (D.filter fun S => ({u,v} : Finset (Fin n)) ⊆ S).card ≤ D.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hneq : (D.card : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      simp_rw [hret]
      have hcompl : (D.filter fun S => ¬ ({u,v} : Finset (Fin n)) ⊆ S).card =
          D.card - (D.filter fun S => ({u,v} : Finset (Fin n)) ⊆ S).card := by
        have h := Finset.card_filter_add_card_filter_not (s := D)
          (fun S => ({u,v} : Finset (Fin n)) ⊆ S)
        omega
      rw [hcompl, Nat.cast_sub hsub, sub_div, div_self hneq]
      congr 1
      have hn' : (n.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
      have hr'' : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
      rw [hcount, hcard, div_eq_div_iff hr'' hn']
      exact_mod_cast (show (n-2).choose (r-2) * n.choose 2 = r.choose 2 * n.choose r by
        simpa [mul_comm] using (Nat.choose_mul (n := n) (k := r) (s := 2) (by omega)).symm)

lemma retention_lower (n w : ℕ) (G : SimpleGraph (Fin n)) :
    CanRetain G w (worstCaseRetention n w) := by
  classical
  let r := n-w
  let D := (Finset.univ : Finset (Fin n)).powersetCard r
  have hr : r ≤ n := Nat.sub_le _ _
  have hDcard : D.card = n.choose r := by simp [D, Finset.card_powersetCard]
  have hp : D.Nonempty := Finset.card_pos.mp (hDcard.symm ▸ Nat.choose_pos hr)
  let f := omitInside G
  let μ := uniformPush D f
  have hpow : ((r.choose 2 : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 hr
  have hq : (r.choose 2 : ℝ) / (n.choose 2 : ℝ) ≤ 1 := by
    by_cases h : (n.choose 2 : ℝ) = 0
    · simp [h]
    · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr hpow
  refine ⟨⟨?_,?_⟩, μ, uniformPush_nonneg D f, uniformPush_sum D f hp, ?_, ?_⟩
  · exact sub_nonneg.mpr hq
  · exact sub_le_self _ (by positivity)
  · intro H hH
    obtain ⟨S,hS,h⟩ := uniformPush_support D f hH
    subst H
    have e : S.card = r := (Finset.mem_powersetCard.mp hS).2
    exact ⟨omitInside_le G S, omitInside_width G S (by rw [e]; dsimp [r]; omega)⟩
  · intro e he
    rw [uniformPush_event D f (fun H => e ∈ H.edgeSet)]
    exact (card_retained he D rfl hr).ge

end OMA.X_mo_91503

open Set Function SimpleGraph
open scoped BigOperators Topology

namespace OMA.X_mo_91503

open OMA.S_mo_91503

lemma finite_push_expectation {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (u : A → ℝ) (v : B → ℝ) :
    ∑ b, (∑ a, if f a = b then u a else 0) * v b = ∑ a, u a * v (f a) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma attain_weighted {n w : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ} (h : CanRetain G w p)
    (weights : Sym2 (Fin n) → ℝ) (hW : IsEdgeDistribution G weights) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧ p ≤ edgeMass H weights := by
  classical
  obtain ⟨_, μ, hn, hs, ha, hp⟩ := h
  obtain ⟨hw, hz, hsum⟩ := hW
  have hl : p ≤ ∑ H, μ H * edgeMass H weights := by
    calc
      p = ∑ e, p * weights e := by rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ ∑ e, (∑ H, if e ∈ H.edgeSet then μ H else 0) * weights e := by
        apply Finset.sum_le_sum
        intro e _
        by_cases he : e ∈ G.edgeSet
        · exact mul_le_mul_of_nonneg_right (hp e he) (hw e)
        · simp [hz e he]
      _ = ∑ H, μ H * edgeMass H weights := by
        unfold edgeMass
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro H _
        apply Finset.sum_congr rfl
        intro e _
        split_ifs <;> simp
  by_contra! hfalse
  have hh (H : SimpleGraph (Fin n)) (hH : 0 < μ H) : edgeMass H weights < p :=
    let ⟨h1,h2⟩ := ha H hH.ne'
    hfalse H h1 h2
  have hx : ∃ H, 0 < μ H := by
    by_contra! hz'
    have hz'' (H) : μ H = 0 := le_antisymm (hz' H) (hn H)
    simp [hz''] at hs
  obtain ⟨H,hH⟩ := hx
  have hlt : (∑ H, μ H * edgeMass H weights) < ∑ H, μ H * p := by
    apply Finset.sum_lt_sum
    · intro K _
      rcases (hn K).eq_or_lt with he|hk
      · simp [← he]
      · exact mul_le_mul_of_nonneg_left (hh K hk).le hk.le
    · exact ⟨H,Finset.mem_univ H,mul_lt_mul_of_pos_left (hh H hH) hH⟩
  rw [← Finset.sum_mul, hs, one_mul] at hlt
  exact (not_lt_of_ge hl) hlt

lemma convex_down {E : Type*} (K : Set (E → ℝ)) (hK : Convex ℝ K) :
    Convex ℝ {z | ∃ k ∈ K, z ≤ k} := by
  intro x ⟨k,hk,hx⟩ y ⟨l,hl,hy⟩ a b ha hb hab
  refine ⟨a • k + b • l, hK hk hl ha hb hab, fun e => ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hx e) ha)
    (mul_le_mul_of_nonneg_left (hy e) hb)

lemma closed_down {E : Type*} (K : Set (E → ℝ)) (hK : IsCompact K) :
    IsClosed {z | ∃ k ∈ K, z ≤ k} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set ((E → ℝ) × K) := {s | s.1 ≤ s.2.val}
  have hS : IsClosed S := by
    change IsClosed {s : (E → ℝ) × K | ∀ e, s.1 e ≤ s.2.val e}
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro e
    exact isClosed_le ((continuous_apply e).comp continuous_fst)
      ((continuous_apply e).comp (continuous_subtype_val.comp continuous_snd))
  have he : Prod.fst '' S = {z | ∃ k ∈ K, z ≤ k} := by
    ext z
    constructor
    · rintro ⟨⟨x,k⟩,hx,rfl⟩
      exact ⟨k.val,k.property,hx⟩
    · rintro ⟨k,hk,hz⟩
      exact ⟨⟨z,⟨k,hk⟩⟩,hz,rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ hS

lemma pi_expansion {E : Type*} [Fintype E] [DecidableEq E] (x : E → ℝ) :
    ∑ e, x e • Pi.single e (1 : ℝ) = x := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply, smul_ite]

lemma retain_of_weighted {n w : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1)
    (h : ∀ weights, IsEdgeDistribution G weights →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧
        p ≤ edgeMass H weights) :
    CanRetain G w p := by
  classical
  let A := {H : SimpleGraph (Fin n) // H ≤ G ∧ HasTreewidthAtMost H w}
  let E := G.edgeSet
  let vec (H : A) (e : E) : ℝ := if e.val ∈ H.val.edgeSet then 1 else 0
  let M : (A → ℝ) →ₗ[ℝ] (E → ℝ) :=
    ∑ a : A, (LinearMap.proj (R := ℝ) a).smulRight (vec a)
  have hM (u : A → ℝ) (e : E) :
      M u e = ∑ a, if e.val ∈ a.val.edgeSet then u a else 0 := by
    simp [M, vec, LinearMap.sum_apply, Finset.sum_apply, mul_ite]
  let K := M '' stdSimplex ℝ A
  let D : Set (E → ℝ) := {z | ∃ k ∈ K, z ≤ k}
  have hK : IsCompact K := (isCompact_stdSimplex _ _).image M.continuous_of_finiteDimensional
  have hKcv : Convex ℝ K := (convex_stdSimplex ℝ A).linear_image M
  have hvec (a : A) : vec a ∈ K := by
    refine ⟨Pi.single a 1,single_mem_stdSimplex ℝ a, ?_⟩
    ext e
    rw [hM]
    rw [Finset.sum_eq_single a]
    · simp [vec]
    · intro a' _ ha'
      simp [Pi.single_eq_of_ne ha']
    · simp
  have hA : Nonempty A := by
    have hw : HasTreewidthAtMost (omitInside G Finset.univ) w :=
      omitInside_width G Finset.univ (by simp)
    exact ⟨⟨omitInside G Finset.univ, omitInside_le _ _,hw⟩⟩
  let z : E → ℝ := fun _ => p
  have hz : z ∈ D := by
    by_contra hnot
    obtain ⟨F,b,hF,hz⟩ := geometric_hahn_banach_closed_point
      (convex_down K hKcv) (closed_down K hK) hnot
    let c (e : E) := F (Pi.single e (1 : ℝ))
    obtain ⟨a⟩ := hA
    have hk : vec a ∈ D := ⟨vec a,hvec a,le_rfl⟩
    have hc (e : E) : 0 ≤ c e := by
      by_contra! hneg
      let t := (b - F (vec a)) / (-c e)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hF _ hk).le) (by linarith)
      have hD : vec a - t • Pi.single e (1 : ℝ) ∈ D := by
        refine ⟨vec a,hvec a,fun i => sub_le_self _ ?_⟩
        change 0 ≤ t * (Pi.single e (1 : ℝ) : E → ℝ) i
        apply mul_nonneg ht
        simp only [Pi.single_apply]
        split_ifs <;> norm_num
      have he : F (vec a - t • Pi.single e (1 : ℝ)) = b := by
        rw [map_sub, map_smul]
        change F (vec a) - t * c e = b
        dsimp [t]
        field_simp [ne_of_lt hneg]
        ring
      exact (ne_of_lt (hF _ hD)) he
    have hdot (x : E → ℝ) : F x = ∑ e, x e * c e := by
      conv_lhs => rw [← pi_expansion x, map_sum]
      simp only [map_smul, smul_eq_mul, c]
    let s := ∑ e, c e
    have hnon : 0 ≤ F (vec a) := by
      rw [hdot]
      apply Finset.sum_nonneg
      intro e _
      exact mul_nonneg (by simp only [vec]; split_ifs <;> norm_num) (hc e)
    have hz' : F z = p*s := by
      rw [hdot, Finset.mul_sum]
    have hs : 0 < s := by
      have hpos : 0 < p*s := by linarith [hF _ hk, hz, hz']
      exact pos_of_mul_pos_right hpos hp.1
    let f : E → Sym2 (Fin n) := Subtype.val
    let weights (v : Sym2 (Fin n)) := ∑ e, if f e = v then c e / s else 0
    have hw : IsEdgeDistribution G weights := by
      refine ⟨?_,?_,?_⟩
      · intro v
        exact Finset.sum_nonneg fun e _ => by split_ifs <;> simp [div_nonneg (hc e) hs.le]
      · intro v hv
        apply Finset.sum_eq_zero
        intro e _
        have hn : f e ≠ v := by
          intro he
          exact hv (he ▸ e.property)
        exact if_neg hn
      · have he := finite_push_expectation f (fun e => c e / s) (fun _ => 1)
        calc
          ∑ v, weights v = ∑ e, c e / s := by simpa only [weights,mul_one] using he
          _ = s / s := by rw [Finset.sum_div]
          _ = 1 := div_self hs.ne' 
    obtain ⟨H,hHG,hHw,hHp⟩ := h weights hw
    let a' : A := ⟨H,hHG,hHw⟩
    have hmass : edgeMass H weights = F (vec a') / s := by
      rw [hdot, Finset.sum_div]
      have he := finite_push_expectation f (fun e => c e / s)
        (fun e => if e ∈ H.edgeSet then (1 : ℝ) else 0)
      calc
        edgeMass H weights =
            ∑ e, weights e * (if e ∈ H.edgeSet then (1 : ℝ) else 0) := by
          unfold edgeMass
          apply Finset.sum_congr rfl
          intro e _
          split_ifs <;> simp
        _ = ∑ e, (c e / s) * (if (f e) ∈ H.edgeSet then (1 : ℝ) else 0) := he
        _ = _ := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases ht : e.val ∈ H.edgeSet <;> simp [vec, a', f, ht]
    have hlt : F (vec a') < p*s := (hF _ ⟨vec a',hvec a',le_rfl⟩).trans (hz' ▸ hz)
    exact (not_lt_of_ge hHp) (hmass ▸ (div_lt_iff₀ hs).mpr hlt)
  obtain ⟨_,⟨u,hu,rfl⟩,hMu⟩ := hz
  change (∀ a, 0 ≤ u a) ∧ (∑ a, u a = 1) at hu
  let f : A → SimpleGraph (Fin n) := Subtype.val
  let μ (H : SimpleGraph (Fin n)) := ∑ a, if f a = H then u a else 0
  refine ⟨hp,μ,?_,?_,?_,?_⟩
  · intro H
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hu.1 a]
  · simpa only [μ, mul_one] using
      (finite_push_expectation f u (fun _ => 1)).trans
        (by simpa only [mul_one] using hu.2)
  · intro H hH
    by_contra hbad
    apply hH
    apply Finset.sum_eq_zero
    intro a _
    have hn : f a ≠ H := by
      intro he
      exact hbad (he ▸ a.property)
    exact if_neg hn
  · intro e he
    have hle := hMu (⟨e,he⟩ : E)
    rw [hM] at hle
    have heq := finite_push_expectation f u
      (fun H => if e ∈ H.edgeSet then (1 : ℝ) else 0)
    have hh (r : ℝ) (P : Prop) [Decidable P] :
        r * (if P then (1 : ℝ) else 0) = if P then r else 0 := by split_ifs <;> simp
    simp only [hh] at heq
    rw [heq]
    exact hle

lemma retention_upper {n w : ℕ} {p : ℝ} (hp : CanRetain (⊤ : SimpleGraph (Fin n)) w p) :
    p ≤ worstCaseRetention n w := by
  classical
  by_cases hn : n.choose 2 = 0
  · simpa [worstCaseRetention, hn] using hp.1.2
  · let weights (e : Sym2 (Fin n)) : ℝ :=
      if e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet then (n.choose 2 : ℝ)⁻¹ else 0
    have hcard : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hn' : (n.choose 2 : ℝ) ≠ 0 := by exact_mod_cast hn
    have hw : IsEdgeDistribution (⊤ : SimpleGraph (Fin n)) weights := by
      refine ⟨?_,?_,?_⟩
      · intro e
        simp only [weights]
        split_ifs <;> positivity
      · intro e he
        exact if_neg he
      · simp only [weights, ← Finset.sum_filter]
        have he : Finset.univ.filter
            (fun e => e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) =
            (⊤ : SimpleGraph (Fin n)).edgeFinset := by ext e; simp
        rw [he]
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hn']
    obtain ⟨H,hH,hwidth,hm⟩ := attain_weighted hp weights hw
    have hm' : edgeMass H weights = (H.edgeSet.ncard : ℝ) / (n.choose 2 : ℝ) := by
      unfold edgeMass
      have he (e : Sym2 (Fin n)) :
          (if e ∈ H.edgeSet then weights e else 0) =
          if e ∈ H.edgeSet then (n.choose 2 : ℝ)⁻¹ else 0 := by
        by_cases he : e ∈ H.edgeSet
        · rw [if_pos he, if_pos he]; exact if_pos (edgeSet_mono hH he)
        · simp [he]
      simp_rw [he, ← Finset.sum_filter]
      have hs : Finset.univ.filter (fun e => e ∈ H.edgeSet) = H.edgeFinset := by ext e; simp
      rw [hs, Set.ncard_eq_toFinset_card']
      simp [edgeFinset, div_eq_mul_inv]
    have hb : (H.edgeSet.ncard : ℝ) + ((n-w).choose 2 : ℝ) ≤ n.choose 2 := by
      exact_mod_cast edge_budget hwidth
    apply hm.trans
    rw [hm', worstCaseRetention, ← div_self hn', ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end OMA.X_mo_91503

theorem OMA.solution : type_of% @OMA.S_mo_91503.main := by
  refine ⟨fun n w => ⟨OMA.X_mo_91503.retention_lower n w,
    fun _ => OMA.X_mo_91503.retention_upper⟩, ?_⟩
  intro n w G p hp
  exact ⟨OMA.X_mo_91503.attain_weighted, OMA.X_mo_91503.retain_of_weighted hp⟩
