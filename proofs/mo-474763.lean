import OMAStatements.S_mo_474763

/-!
The construction follows Richard Stong, *Minimal graphs with a prescribed number of spanning trees*,
Sections 5–6. Putting the graphs in a chain makes their separating-forest counts add after
normalization by their spanning-tree counts. A return path sets the quotient after the Chinese
remainder theorem sets the residue, and a pendant path supplies the remaining vertices.
-/

namespace OMA.Mo474763

open S_mo_474763 SimpleGraph

noncomputable section


/-- A two-page drawing described by the order of the vertices along its spine. -/
private structure Pages {V : Type*} (G : SimpleGraph V) where
  pos : V → ℕ
  inj : Function.Injective pos
  page : V → V → Bool
  symm : ∀ u v, page u v = page v u
  separate : ∀ ⦃u v x y⦄, G.Adj u v → G.Adj x y → page u v = page x y →
    ¬ (pos u < pos x ∧ pos x < pos v ∧ pos v < pos y)

private theorem Pages.planar {V : Type*} {G : SimpleGraph V} (D : Pages G) : IsPlanar G := by
  let p (v : V) : ℝ × ℝ := (D.pos v, 0)
  let X (u v : V) (t : ℝ) : ℝ := (D.pos u : ℝ) + t * ((D.pos v : ℝ) - D.pos u)
  let lo (u v : V) := min (D.pos u) (D.pos v)
  let hi (u v : V) := max (D.pos u) (D.pos v)
  let K (u v : V) : ℝ := if D.page u v then 1 else -1
  let Y (u v : V) (x : ℝ) : ℝ := K u v * ((x - lo u v) * (hi u v - x))
  have ends (u v : V) : Y u v (D.pos u) = 0 ∧ Y u v (D.pos v) = 0 := by
    rcases le_total (D.pos u) (D.pos v) with h | h <;>
      simp [Y, lo, hi, min_eq_left, min_eq_right, max_eq_left, max_eq_right, h]
  let γ (u v : V) (_ : G.Adj u v) : Path (p u) (p v) :=
    { toFun := fun t => (X u v t, Y u v (X u v t))
      continuous_toFun := by dsimp [X, Y]; fun_prop
      source' := by simp [X, p, (ends u v).1]
      target' := by simp [X, p, (ends u v).2, add_sub_cancel] }
  have interval (u v : V) (t : unitInterval) :
      (lo u v : ℝ) ≤ X u v t ∧ X u v t ≤ hi u v := by
    have ht := t.2
    rcases le_total (D.pos u) (D.pos v) with h | h
    · have h' : (D.pos u : ℝ) ≤ D.pos v := by exact_mod_cast h
      simp only [lo, hi, min_eq_left h, max_eq_right h, X]
      constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h'),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h')]
    · have h' : (D.pos v : ℝ) ≤ D.pos u := by exact_mod_cast h
      simp only [lo, hi, min_eq_right h, max_eq_left h, X]
      constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h'),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h')]
  have boundary (u v : V) {x : ℝ} (hx : x = lo u v ∨ x = hi u v) :
      (x, Y u v x) = p u ∨ (x, Y u v x) = p v := by
    rcases le_total (D.pos u) (D.pos v) with h | h
    · simp only [lo, hi, min_eq_left h, max_eq_right h] at hx
      rcases hx with rfl | rfl
      · exact Or.inl (by simp [p, (ends u v).1])
      · exact Or.inr (by simp [p, (ends u v).2])
    · simp only [lo, hi, min_eq_right h, max_eq_left h] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (by simp [p, (ends u v).2])
      · exact Or.inl (by simp [p, (ends u v).1])
  have yrange (u v : V) {x : ℝ} (hl : (lo u v : ℝ) < x) (hh : x < hi u v) :
      0 < (x - (lo u v : ℝ)) * ((hi u v : ℝ) - x) := by
    exact mul_pos (sub_pos.mpr hl) (sub_pos.mpr hh)
  have pinj : Function.Injective p := by
    intro u v h
    have he : (D.pos u : ℝ) = D.pos v := congrArg Prod.fst h
    exact D.inj (by exact_mod_cast he)
  refine ⟨p, γ, pinj, ?_, ?_, ?_⟩
  · intro u v huv s t h
    have he : X u v s = X u v t := congrArg Prod.fst h
    have hn : (D.pos v : ℝ) - D.pos u ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (D.inj.ne huv.ne.symm))
    exact Subtype.ext (mul_right_cancel₀ hn (add_left_cancel he))
  · intro u v huv w t h
    have he : Y u v (X u v t) = 0 := congrArg Prod.snd h
    have h' := interval u v t
    by_cases hbd : X u v t = lo u v ∨ X u v t = hi u v
    · exact (boundary u v hbd).imp (fun hu => pinj (h.symm.trans hu)) (fun hv => pinj (h.symm.trans hv))
    · have hp := yrange u v (lt_of_le_of_ne h'.1 (Ne.symm (not_or.mp hbd).1))
        (lt_of_le_of_ne h'.2 (not_or.mp hbd).2)
      dsimp [Y, K] at he
      split at he <;> linarith
  · intro u v huv w z hwz s t hne he
    let x := X u v s
    have hxt : x = X w z t := congrArg Prod.fst he
    have hY : Y u v x = Y w z x := by
      have h : Y u v x = Y w z (X w z t) := congrArg Prod.snd he
      exact h.trans (congrArg (Y w z) hxt.symm)
    have h₁ : (lo u v : ℝ) ≤ x ∧ x ≤ hi u v := interval u v s
    have h₂ : (lo w z : ℝ) ≤ x ∧ x ≤ hi w z := hxt.symm ▸ interval w z t
    by_cases hbd₁ : x = lo u v ∨ x = hi u v
    · rcases boundary u v hbd₁ with h | h
      · exact ⟨u, h⟩
      · exact ⟨v, h⟩
    by_cases hbd₂ : x = lo w z ∨ x = hi w z
    · rcases boundary w z hbd₂ with h | h
      · exact ⟨w, by change (x, Y u v x) = p w; rw [hY]; exact h⟩
      · exact ⟨z, by change (x, Y u v x) = p z; rw [hY]; exact h⟩
    exfalso
    have hlt₁ : (lo u v : ℝ) < x ∧ x < hi u v :=
      ⟨lt_of_le_of_ne h₁.1 (Ne.symm (not_or.mp hbd₁).1), lt_of_le_of_ne h₁.2 (not_or.mp hbd₁).2⟩
    have hlt₂ : (lo w z : ℝ) < x ∧ x < hi w z :=
      ⟨lt_of_le_of_ne h₂.1 (Ne.symm (not_or.mp hbd₂).1), lt_of_le_of_ne h₂.2 (not_or.mp hbd₂).2⟩
    have hpage : D.page u v = D.page w z := by
      have hp := yrange u v hlt₁.1 hlt₁.2
      have hq := yrange w z hlt₂.1 hlt₂.2
      dsimp [Y, K] at hY
      cases h : D.page u v <;> cases h' : D.page w z <;> simp [h, h'] at hY ⊢ <;>
        linarith only [hp, hq, hY]
    have no_cross {u v w z : V} (huv : G.Adj u v) (hwz : G.Adj w z)
        (hp : D.page u v = D.page w z) :
        ¬(lo u v < lo w z ∧ lo w z < hi u v ∧ hi u v < hi w z) := by
      rcases le_total (D.pos u) (D.pos v) with h | h <;>
        rcases le_total (D.pos w) (D.pos z) with h' | h' <;>
        simp only [lo, hi, min_eq_left h, min_eq_right h, max_eq_left h, max_eq_right h,
          min_eq_left h', min_eq_right h', max_eq_left h', max_eq_right h'] <;>
        first
        | exact D.separate huv hwz hp
        | exact D.separate huv hwz.symm ((D.symm w z) ▸ hp)
        | exact D.separate huv.symm hwz ((D.symm u v) ▸ hp)
        | exact D.separate huv.symm hwz.symm (by rw [D.symm v u, D.symm z w, hp])
    have h₃ : lo u v < hi w z := by exact_mod_cast hlt₁.1.trans hlt₂.2
    have h₄ : lo w z < hi u v := by exact_mod_cast hlt₂.1.trans hlt₁.2
    have hY' : (x - (lo u v : ℝ)) * ((hi u v : ℝ) - x) =
        (x - (lo w z : ℝ)) * ((hi w z : ℝ) - x) := by
      have hk : (if D.page u v then (1:ℝ) else -1) ≠ 0 := by split <;> norm_num
      exact mul_left_cancel₀ hk (by simpa only [Y, K, ← hpage] using hY)
    have strict {u v w z : V} (hl : lo u v ≤ lo w z) (hh : hi w z ≤ hi u v)
        (hs : lo u v ≠ lo w z ∨ hi u v ≠ hi w z)
        (hx : (lo w z : ℝ) < x ∧ x < hi w z) :
        (x - (lo w z : ℝ)) * ((hi w z : ℝ) - x) <
          (x - (lo u v : ℝ)) * ((hi u v : ℝ) - x) := by
      have a : (lo u v : ℝ) ≤ lo w z := by exact_mod_cast hl
      have b : (hi w z : ℝ) ≤ hi u v := by exact_mod_cast hh
      rcases hs with hs | hs
      · have h : (lo u v : ℝ) < lo w z := by exact_mod_cast lt_of_le_of_ne hl hs
        exact mul_lt_mul (by linarith) (by linarith) (by linarith [hx.2]) (by linarith [hx.1])
      · have h : (hi w z : ℝ) < hi u v := by exact_mod_cast lt_of_le_of_ne hh hs.symm
        rw [mul_comm (x - _), mul_comm (x - _)]
        exact mul_lt_mul (by linarith) (by linarith) (by linarith [hx.1]) (by linarith [hx.2])
    have hn₁ := no_cross huv hwz hpage
    have hn₂ := no_cross hwz huv hpage.symm
    by_cases hl : lo u v = lo w z ∧ hi u v = hi w z
    · apply hne
      apply Sym2.eq_iff.mpr
      rcases le_total (D.pos u) (D.pos v) with hu | hu <;>
        rcases le_total (D.pos w) (D.pos z) with hw | hw <;>
        simp only [lo, hi, min_eq_left hu, min_eq_right hu, min_eq_left hw, min_eq_right hw,
          max_eq_left hu, max_eq_right hu, max_eq_left hw, max_eq_right hw] at hl
      · exact Or.inl ⟨D.inj hl.1, D.inj hl.2⟩
      · exact Or.inr ⟨D.inj hl.1, D.inj hl.2⟩
      · exact Or.inr ⟨D.inj hl.2, D.inj hl.1⟩
      · exact Or.inl ⟨D.inj hl.2, D.inj hl.1⟩
    · have hnest : (lo u v ≤ lo w z ∧ hi w z ≤ hi u v) ∨
          (lo w z ≤ lo u v ∧ hi u v ≤ hi w z) := by omega
      rcases hnest with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact (strict ha hb (by omega) hlt₂).ne hY'.symm
      · exact (strict ha hb (by omega) hlt₁).ne hY'

/-- An edge set with named edges, allowing parallel edges in the q2 being subdivided. -/
private structure q0 (V E : Type*) where
  src : E → V
  dst : E → V

namespace q0

private def q30 {V E : Type*} (W : q0 V E) (i : E) : Sym2 V := s(W.src i, W.dst i)

private def q2 {V E : Type*} (W : q0 V E) (s : Set E) : SimpleGraph V :=
  fromEdgeSet (W.q30 '' s)

private theorem adj {V E : Type*} (W : q0 V E) {s : Set E} {u v : V} :
    (W.q2 s).Adj u v ↔ u ≠ v ∧ ∃ i ∈ s,
      (u = W.src i ∧ v = W.dst i) ∨ (u = W.dst i ∧ v = W.src i) := by
  simp only [q2, fromEdgeSet_adj, Set.mem_image, q30, Sym2.eq_iff]
  constructor <;> rintro ⟨h, H⟩
  · obtain ⟨i, hi, he⟩ := h
    exact ⟨H, i, hi, he.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
      (fun h => Or.inr ⟨h.2.symm, h.1.symm⟩)⟩
  · obtain ⟨i, hi, he⟩ := H
    exact ⟨⟨i, hi, he.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
      (fun h => Or.inr ⟨h.2.symm, h.1.symm⟩)⟩, h⟩

private theorem reach {V E : Type*} (W : q0 V E) {s : Set E} {i : E} (hi : i ∈ s) :
    (W.q2 s).Reachable (W.src i) (W.dst i) := by
  by_cases h : W.src i = W.dst i
  · rw [h]
  · exact ((W.adj).2 ⟨h, i, hi, Or.inl ⟨rfl, rfl⟩⟩).reachable

private theorem q68 {V V' : Type*} {G : SimpleGraph V} {H : SimpleGraph V'} (f : V → V')
    (hf : ∀ ⦃u v⦄, G.Adj u v → H.Reachable (f u) (f v)) {u v : V}
    (h : G.Reachable u v) : H.Reachable (f u) (f v) := by
  have hr := (reachable_iff_reflTransGen u v).1 h
  clear h
  induction hr with
  | refl => exact .rfl
  | tail _ h ih => exact ih.trans (hf h)

private def q50 {V E : Type*} (W : q0 V E) (s : Set E) (a b : V) : Prop :=
  ∀ v, (W.q2 s).Reachable v a ∨ (W.q2 s).Reachable v b

private def q67 {V E : Type*} (W : q0 V E) (a b : V) (j : Bool) (s : Set E) : Prop :=
  W.q50 s a b ∧ ((W.q2 s).Reachable a b ↔ j = true) ∧
    Nat.card s + (if j then 1 else 2) = Nat.card V

private abbrev q42 {V E : Type*} (W : q0 V E) (a b : V) (j : Bool) :=
  {s : Set E // W.q67 a b j s}

private theorem connected {V E : Type*} {W : q0 V E} {s : Set E} {a b : V}
    (hc : W.q50 s a b) (h : (W.q2 s).Reachable a b) : (W.q2 s).Connected :=
  (connected_iff _).2 ⟨fun u v => ((hc u).elim id (fun e => e.trans h.symm)).trans
    ((hc v).elim id (fun e => e.trans h.symm)).symm, ⟨a⟩⟩

private theorem card_bound {V E : Type*} [Finite E] (W : q0 V E) (s : Set E) (a b : V)
    (j : Bool) (hc : W.q50 s a b) (hj : (W.q2 s).Reachable a b ↔ j = true) :
    Nat.card V ≤ Nat.card s + (if j then 1 else 2) := by
  have sub : (W.q2 s).edgeSet ⊆ W.q30 '' s := by
    rw [q2, edgeSet_fromEdgeSet]; exact Set.sdiff_subset
  cases j
  · have hh : (W.q2 s ⊔ edge a b).Connected := by
      have hab : (W.q2 s ⊔ edge a b).Reachable a b := by
        by_cases he : a = b
        · rw [he]
        exact .mono le_sup_right ((edge_adj a b a b).2 ⟨Or.inl ⟨rfl, rfl⟩, he⟩).reachable
      have H (v) : (W.q2 s ⊔ edge a b).Reachable v a :=
        (hc v).elim (fun h => h.mono le_sup_left) (fun h => (h.mono le_sup_left).trans hab.symm)
      exact (connected_iff _).2 ⟨fun u v => (H u).trans (H v).symm, ⟨a⟩⟩
    have hsub : (W.q2 s ⊔ edge a b).edgeSet ⊆ insert s(a,b) (W.q30 '' s) := by
      rw [edgeSet_sup]
      exact Set.union_subset (sub.trans (Set.subset_insert ..)) (by
        intro e he
        have : e = s(a,b) := by
          by_cases h : a = b
          · simp [h] at he
          · exact (by simpa [edgeSet_edge] using he : e = s(a,b) ∧ ¬ e.IsDiag).1
        exact this ▸ Set.mem_insert _ _)
    have hk := (Nat.card_mono (Set.toFinite _) hsub).trans (Set.ncard_insert_le _ _)
    have hi := Nat.card_image_le (f := W.q30) (Set.toFinite s)
    have := hh.card_vert_le_card_edgeSet_add_one
    simp only [Bool.false_eq_true, ↓reduceIte]
    change Nat.card _ ≤ Nat.card _ + 1 at hk
    omega
  · have := (connected hc (hj.mpr rfl)).card_vert_le_card_edgeSet_add_one
    have := (Nat.card_mono (Set.toFinite _) sub).trans (Nat.card_image_le (f := W.q30) (Set.toFinite s))
    simp only [↓reduceIte]
    omega

private theorem card_trees {V E : Type*} [Finite V] (W : q0 V E)
    (hi : Function.Injective W.q30) (hd : ∀ i, W.src i ≠ W.dst i) (a b : V) :
    spanningTreeCount (W.q2 Set.univ) = Nat.card (W.q42 a b true) := by
  classical
  have he (s : Set E) : (W.q2 s).edgeSet = W.q30 '' s := by
    rw [q2, edgeSet_fromEdgeSet]
    apply Set.Subset.antisymm Set.sdiff_subset
    rintro e ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, fun h => hd i (Sym2.mk_isDiag_iff.mp h)⟩
  have he' (s : Set E) : W.q2 s ≤ W.q2 Set.univ :=
    fromEdgeSet_mono (Set.image_mono (Set.subset_univ _))
  have hr (s : Set E) : (W.q2 s).Connected ↔
      W.q50 s a b ∧ ((W.q2 s).Reachable a b ↔ true = true) :=
    ⟨fun h => ⟨fun v => Or.inl (h.preconnected v a), ⟨fun _ => rfl, fun _ => h.preconnected a b⟩⟩,
      fun h => connected h.1 (h.2.mpr rfl)⟩
  unfold spanningTreeCount
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun (s : W.q42 a b true) => ⟨W.q2 s, he' s, ?_⟩) ⟨?_, ?_⟩
  · rw [isTree_iff_connected_and_card, he, Nat.card_image_of_injective hi]
    exact ⟨(hr s).2 ⟨s.2.1, s.2.2.1⟩, s.2.2.2⟩
  · intro s t h
    apply Subtype.ext
    have h' := congrArg (fun x : {H : SimpleGraph V // H ≤ W.q2 Set.univ ∧ H.IsTree} => x.1.edgeSet) h
    change (W.q2 s).edgeSet = (W.q2 t).edgeSet at h'
    rwa [he, he, (Set.image_injective.mpr hi).eq_iff] at h'
  · rintro ⟨H, hH, ht⟩
    have hs : H.edgeSet ⊆ Set.range W.q30 := by
      simpa [he] using edgeSet_mono hH
    let s := W.q30 ⁻¹' H.edgeSet
    have hgr : W.q2 s = H := by
      rw [q2, Set.image_preimage_eq_of_subset hs, fromEdgeSet_edgeSet]
    have hh := (hr s).1 (hgr.symm ▸ ht.connected)
    refine ⟨⟨s, hh.1, hh.2, ?_⟩, Subtype.ext hgr⟩
    have hcard := (isTree_iff_connected_and_card.mp ht).2
    rw [← hgr, he, Nat.card_image_of_injective hi] at hcard
    exact hcard

end q0

namespace q0

section Assembly

variable {V I : Type} (W : q0 V I) {X E : I → Type}

private def q6 (i : I) : Bool ⊕ X i → V ⊕ (Σ i, X i)
  | .inl false => .inl (W.src i)
  | .inl true => .inl (W.dst i)
  | .inr x => .inr ⟨i, x⟩

private theorem place_inj (i : I) (h : W.src i ≠ W.dst i) :
    Function.Injective (W.q6 (X := X) i) := by
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · cases a <;> cases b <;> simp_all [q6]
  · cases a <;> simp [q6] at hab
  · cases b <;> simp [q6] at hab
  · simpa [q6] using hab

private theorem place_inner {i j : I} {x : Bool ⊕ X i} {y : X j}
    (h : W.q6 i x = .inr ⟨j, y⟩) : ∃ hij : i = j, hij ▸ x = Sum.inr y := by
  rcases x with x | x
  · cases x <;> simp [q6] at h
  · have hh := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
    obtain ⟨rfl, hx⟩ := hh
    exact ⟨rfl, congrArg Sum.inr (eq_of_heq hx)⟩

private def q4 (N : ∀ i, q0 (Bool ⊕ X i) (E i)) :
    q0 (V ⊕ (Σ i, X i)) (Σ i, E i) :=
  ⟨fun e => W.q6 e.1 ((N e.1).src e.2), fun e => W.q6 e.1 ((N e.1).dst e.2)⟩

private def q23 (s : Set (Σ i, E i)) (i : I) : Set (E i) := {e | ⟨i, e⟩ ∈ s}

variable (N : ∀ i, q0 (Bool ⊕ X i) (E i)) (s : Set (Σ i, E i))

private def q26 : Set I := {i | ((N i).q2 (q23 s i)).Reachable (.inl false) (.inl true)}

private theorem lift_reach (i : I) {p q : Bool ⊕ X i}
    (h : ((N i).q2 (q23 s i)).Reachable p q) :
    ((W.q4 N).q2 s).Reachable (W.q6 i p) (W.q6 i q) := by
  refine q68 (W.q6 i) (fun u v huv => ?_) h
  obtain ⟨_, e, he, hs | hs⟩ := (adj (N i)).1 huv
  · rw [hs.1, hs.2]
    exact (W.q4 N).reach (i := ⟨i,e⟩) he
  · rw [hs.1, hs.2]
    exact ((W.q4 N).reach (i := ⟨i,e⟩) he).symm

private theorem q51 {a b : V} (h : (W.q2 (q26 N s)).Reachable a b) :
    ((W.q4 N).q2 s).Reachable (.inl a) (.inl b) := by
  refine q68 Sum.inl (fun u v huv => ?_) h
  obtain ⟨_, i, hi, hs | hs⟩ := (W.adj).1 huv
  · rw [hs.1, hs.2]; exact W.lift_reach N s i hi
  · rw [hs.1, hs.2]; exact (W.lift_reach N s i hi).symm

private theorem local_cover {a b : V} (hc : (W.q4 N).q50 s (.inl a) (.inl b))
    (i : I) : (N i).q50 (q23 s i) (.inl false) (.inl true) := by
  intro v
  rcases v with v | x
  · cases v
    · exact Or.inl .rfl
    · exact Or.inr .rfl
  change ((N i).q2 (q23 s i)).Reachable (.inr x) (.inl false) ∨
    ((N i).q2 (q23 s i)).Reachable (.inr x) (.inl true)
  by_contra no
  have hop {v w} (h : ((W.q4 N).q2 s).Adj v w)
      (hv : ∃ y : X i, v = .inr ⟨i,y⟩ ∧ ((N i).q2 (q23 s i)).Reachable (.inr x) (.inr y)) :
      ∃ y : X i, w = .inr ⟨i,y⟩ ∧ ((N i).q2 (q23 s i)).Reachable (.inr x) (.inr y) := by
    obtain ⟨y, rfl, hy⟩ := hv
    obtain ⟨_, ⟨j,e⟩, he, h⟩ := adj (W.q4 N) |>.mp h
    have H (j : I) (c d : Bool ⊕ X j) (hadj : ((N j).q2 (q23 s j)).Reachable c d)
        (hsrc : W.q6 j c = .inr ⟨i,y⟩) (hdst : w = W.q6 j d) :
        ∃ y : X i, w = .inr ⟨i,y⟩ ∧ ((N i).q2 (q23 s i)).Reachable (.inr x) (.inr y) := by
      obtain ⟨rfl, rfl⟩ := W.place_inner hsrc
      have hh := hy.trans hadj
      rcases d with d | d
      · exact (no (by cases d <;> first | exact Or.inl hh | exact Or.inr hh)).elim
      · exact ⟨d, hdst, hh⟩
    rcases h with h | h
    · exact H j _ _ ((N j).reach he) h.1.symm h.2
    · exact H j _ _ ((N j).reach he).symm h.1.symm h.2
  have closure {v} (h : ((W.q4 N).q2 s).Reachable (.inr ⟨i,x⟩) v) :
      ∃ y : X i, v = .inr ⟨i,y⟩ ∧ ((N i).q2 (q23 s i)).Reachable (.inr x) (.inr y) := by
    have hr := (reachable_iff_reflTransGen _ _).mp h
    clear h
    induction hr with
    | refl => exact ⟨x, rfl, .rfl⟩
    | tail _ h ih => exact hop h ih
  rcases hc (.inr ⟨i,x⟩) with h | h <;>
    obtain ⟨y, hy, _⟩ := closure h <;> cases hy

private theorem core_project
    (hc : ∀ i, (N i).q50 (q23 s i) (.inl false) (.inl true)) :
    ∃ f : V ⊕ (Σ i, X i) → V, (∀ a, f (.inl a) = a) ∧
      ∀ ⦃u v⦄, ((W.q4 N).q2 s).Reachable u v →
        (W.q2 (q26 N s)).Reachable (f u) (f v) := by
  classical
  let pole (i : I) (b : Bool) := if b then W.dst i else W.src i
  let flag (i : I) : Bool ⊕ X i → Bool
    | .inl b => b
    | .inr x => if ((N i).q2 (q23 s i)).Reachable (.inr x) (.inl false) then false else true
  let f : V ⊕ (Σ i, X i) → V :=
    fun v => v.elim id fun e => pole e.1 (flag e.1 (.inr e.2))
  have hf (i : I) (v : Bool ⊕ X i) : f (W.q6 i v) = pole i (flag i v) := by
    rcases v with v | v
    · cases v <;> rfl
    · rfl
  have hr (i : I) (v : Bool ⊕ X i) :
      ((N i).q2 (q23 s i)).Reachable v (.inl (flag i v)) := by
    cases v with
    | inl v => exact .rfl
    | inr x =>
      by_cases h : ((N i).q2 (q23 s i)).Reachable (.inr x) (.inl false)
      · simpa only [flag, if_pos h] using h
      · simpa only [flag, if_neg h] using (hc i (.inr x)).resolve_left h
  refine ⟨f, fun _ => rfl, fun _ _ h => q68 f (fun u v h => ?_) h⟩
  obtain ⟨_, ⟨i,e⟩, he, hs⟩ := adj (W.q4 N) |>.mp h
  have hp (u v : Bool ⊕ X i) (h : ((N i).q2 (q23 s i)).Reachable u v) :
      (W.q2 (q26 N s)).Reachable (f (W.q6 i u)) (f (W.q6 i v)) := by
    have hh := (hr i u).symm.trans (h.trans (hr i v))
    rw [hf, hf]
    cases hu : flag i u <;> cases hv : flag i v <;> simp only [hu, hv] at hh
    · exact .rfl
    · exact W.reach (s := q26 N s) (i := i) hh
    · exact (W.reach (s := q26 N s) (i := i) hh.symm).symm
    · exact .rfl
  rcases hs with hs | hs <;> rw [hs.1, hs.2]
  · exact hp _ _ ((N i).reach he)
  · exact hp _ _ ((N i).reach he).symm

private theorem cover_iff (a b : V) :
    (W.q4 N).q50 s (.inl a) (.inl b) ↔
    (∀ i, (N i).q50 (q23 s i) (.inl false) (.inl true)) ∧ W.q50 (q26 N s) a b := by
  constructor
  · intro h
    have hh := W.local_cover N s h
    obtain ⟨f, hf, hr⟩ := W.core_project N s hh
    refine ⟨hh, fun v => ?_⟩
    rcases h (.inl v) with h | h
    · exact Or.inl (by simpa only [hf] using hr h)
    · exact Or.inr (by simpa only [hf] using hr h)
  · rintro ⟨hl, h⟩ (v | ⟨i,x⟩)
    · exact (h v).imp (W.q51 N s) (W.q51 N s)
    · have hp (j : Bool) (hh : ((N i).q2 (q23 s i)).Reachable (.inr x) (.inl j)) :=
        W.lift_reach N s i hh
      rcases hl i (.inr x) with hr | hr
      · exact (h (W.src i)).imp (fun k => (hp false hr).trans (W.q51 N s k))
          (fun k => (hp false hr).trans (W.q51 N s k))
      · exact (h (W.dst i)).imp (fun k => (hp true hr).trans (W.q51 N s k))
          (fun k => (hp true hr).trans (W.q51 N s k))

private theorem reach_core_iff (a b : V)
    (hl : ∀ i, (N i).q50 (q23 s i) (.inl false) (.inl true)) :
    ((W.q4 N).q2 s).Reachable (.inl a) (.inl b) ↔ (W.q2 (q26 N s)).Reachable a b := by
  obtain ⟨f, hf, hr⟩ := W.core_project N s hl
  exact ⟨fun h => by simpa only [hf] using hr h, W.q51 N s⟩

variable [Fintype I] [Finite V] [∀ i, Finite (X i)] [∀ i, Finite (E i)]

private theorem card_fibers : Nat.card s = ∑ i, Nat.card (q23 s i) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun e => ⟨e.1.1, e.1.2, e.2⟩
      invFun := fun e => ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }

private theorem card_indicators (q : Set I) [DecidablePred (· ∈ q)] :
    Nat.card q = ∑ i : I, if i ∈ q then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter (· ∈ q))]
  · simp [Finset.sum_boole]
  · simp

open scoped Classical in
private theorem q59 (a b : V) (j : Bool) :
    (W.q4 N).q67 (.inl a) (.inl b) j s ↔
    W.q67 a b j (q26 N s) ∧
      ∀ i, (N i).q67 (.inl false) (.inl true) (decide (i ∈ q26 N s)) (q23 s i) := by
  classical
  have countV : Nat.card (V ⊕ (Σ i, X i)) = Nat.card V + ∑ i, Nat.card (X i) := by
    rw [Nat.card_sum, Nat.card_sigma]
  let c (i : I) := Nat.card (X i) + if i ∈ q26 N s then 1 else 0
  have hsum : ∑ i, c i = (∑ i, Nat.card (X i)) + Nat.card (q26 N s) := by
    rw [card_indicators (q26 N s), ← Finset.sum_add_distrib]
  have he (i : I) :
      ((N i).q2 (q23 s i)).Reachable (.inl false) (.inl true) ↔
        decide (i ∈ q26 N s) = true := by exact (decide_eq_true_iff (p := i ∈ q26 N s)).symm
  have he' (i : I) : Nat.card (q23 s i) + (if decide (i ∈ q26 N s) then 1 else 2) =
      Nat.card (Bool ⊕ X i) ↔ Nat.card (q23 s i) = c i := by
    rw [Nat.card_sum]; norm_num [Nat.card_eq_fintype_card (α := Bool)]
    by_cases h : i ∈ q26 N s <;> simp [h, c] <;> omega
  constructor
  · rintro ⟨hc, hj, hz⟩
    obtain ⟨hl, hc⟩ := (W.cover_iff N s a b).1 hc
    have hj' := (W.reach_core_iff N s a b hl).symm.trans hj
    have low i : c i ≤ Nat.card (q23 s i) := by
      have hh := (N i).card_bound (q23 s i) _ _ _ (hl i) (he i)
      rw [Nat.card_sum] at hh
      norm_num [Nat.card_eq_fintype_card (α := Bool)] at hh
      by_cases h : i ∈ q26 N s <;> simp [h, c] at hh ⊢ <;> omega
    have hlow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => low i)
    have hb := W.card_bound (q26 N s) a b j hc hj'
    rw [countV, card_fibers s] at hz
    have hesum : ∑ i, c i = ∑ i, Nat.card (q23 s i) := by omega
    refine ⟨⟨hc, hj', by omega⟩, fun i => ⟨hl i, he i, (he' i).2 ?_⟩⟩
    by_contra h
    have := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => low i)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (low i) (Ne.symm h)⟩
    omega
  · rintro ⟨⟨hc, hj, hz⟩, h⟩
    have hl i := (h i).1
    refine ⟨(W.cover_iff N s a b).2 ⟨hl, hc⟩, (W.reach_core_iff N s a b hl).trans hj, ?_⟩
    rw [countV, card_fibers s]
    have eq : (∑ i, Nat.card (q23 s i)) = ∑ i, c i :=
      Finset.sum_congr rfl fun i _ => (he' i).1 (h i).2.2
    omega

open scoped Classical in
private theorem q62 (a b : V) (j : Bool) :
    letI : Fintype (W.q42 a b j) := Fintype.ofFinite _
    Nat.card ((W.q4 N).q42 (.inl a) (.inl b) j) =
      ∑ q : W.q42 a b j, ∏ i : I,
        Nat.card ((N i).q42 (.inl false) (.inl true) (if i ∈ q.1 then true else false)) := by
  classical
  let S := W.q42 a b j
  let B (q : S) (i : I) := (N i).q42 (.inl false) (.inl true) (if i ∈ q.1 then true else false)
  letI : Fintype S := Fintype.ofFinite _
  change _ = ∑ q : S, ∏ i : I, Nat.card (B q i)
  have hsum : (∑ q : S, Nat.card (∀ i, B q i)) = ∑ q : S, ∏ i : I, Nat.card (B q i) := by
    simp only [Nat.card_pi]
  rw [← hsum, ← Nat.card_sigma]
  refine Nat.card_congr (Equiv.ofBijective (fun g => ?_) ⟨?_, ?_⟩)
  · have hg := (W.q59 N g.1 a b j).1 g.2
    exact ⟨⟨q26 N g.1, hg.1⟩, fun i => ⟨q23 g.1 i, by simpa [B] using hg.2 i⟩⟩
  · intro g h eq
    apply Subtype.ext
    ext ⟨i,e⟩
    have he := congrArg (fun x : Σ q : S, ∀ i, B q i => ((x.2 i).1 : Set (E i))) eq
    exact Set.ext_iff.mp he e
  · rintro ⟨q, h⟩
    let t : Set (Σ i, E i) := {e | e.2 ∈ (h e.1).1}
    have hf (i : I) : q23 t i = (h i).1 := rfl
    have hq : q26 N t = q.1 := by
      ext i
      change ((N i).q2 (q23 t i)).Reachable (.inl false) (.inl true) ↔ _
      rw [hf, (h i).2.2.1]
      by_cases hi : i ∈ q.1 <;> simp [hi]
    have ht : (W.q4 N).q67 (.inl a) (.inl b) j t := by
      rw [W.q59 N t a b j]
      refine ⟨by rw [hq]; exact q.2, fun i => ?_⟩
      rw [hq, hf]
      by_cases hi : i ∈ q.1 <;> simpa [B, hi] using (h i).2
    refine ⟨⟨t, ht⟩, ?_⟩
    have eq : (⟨q26 N t, (W.q59 N t a b j |>.mp ht).1⟩ : S) = q := Subtype.ext hq
    apply Sigma.ext eq
    have help {q r : S} (e : q = r) (f : ∀ i, B q i) (g : ∀ i, B r i)
        (h : ∀ i, (f i).1 = (g i).1) : HEq f g := by
      subst r
      exact heq_of_eq (funext fun i => Subtype.ext (h i))
    exact help eq _ _ hf

end Assembly
end q0

namespace q0

private def q5 (n k : ℕ) : Bool ⊕ Fin n :=
  if h : 0 < k ∧ k ≤ n then .inr ⟨k-1, by omega⟩ else .inl (decide (k ≠ 0))

private def q8 (n : ℕ) : Bool ⊕ Fin n → ℕ
  | .inl false => 0
  | .inl true => n+1
  | .inr k => k.val+1

private theorem linePos_inj (n : ℕ) : Function.Injective (q8 n) := by
  intro u v h
  rcases u with u | u <;> rcases v with v | v
  · cases u <;> cases v <;> simp_all [q8]
  · cases u <;> simp [q8] at h <;> omega
  · cases v <;> simp [q8] at h <;> omega
  · exact congrArg Sum.inr (Fin.ext (by simpa [q8] using h))

private theorem linePos_le (n : ℕ) (u : Bool ⊕ Fin n) : q8 n u ≤ n+1 := by
  rcases u with u | u
  · cases u <;> simp [q8]
  · simp [q8]

private theorem q61 {n k : ℕ} (h : k ≤ n+1) : q8 n (q5 n k) = k := by
  by_cases hk : k = 0
  · simp [hk, q5, q8]
  by_cases hn : k ≤ n
  · simp [q5, q8, hn, show 0 < k by omega]; omega
  · simp [q5, q8, hn, hk]; omega

private def q24 (n : ℕ) : q0 (Bool ⊕ Fin n) (Fin (n+1)) :=
  ⟨fun i => q5 n i.val, fun i => q5 n (i.val+1)⟩

@[simp] private theorem line_src (n : ℕ) (i : Fin (n+1)) :
    q8 n ((q24 n).src i) = i.val := q61 i.isLt.le

@[simp] private theorem line_dst (n : ℕ) (i : Fin (n+1)) :
    q8 n ((q24 n).dst i) = i.val+1 := q61 i.isLt

private theorem q64 {n : ℕ} {s : Set (Fin (n+1))} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n+1)
    (hs : ∀ i : Fin (n+1), a ≤ i.val → i.val < b → i ∈ s) :
    ((q24 n).q2 s).Reachable (q5 n a) (q5 n b) := by
  induction b, hab using Nat.le_induction with
  | base => exact .rfl
  | succ b hb' ih =>
    have he := (q24 n).reach (i := ⟨b, by omega⟩) (hs ⟨b, by omega⟩ hb' (by simp))
    exact (ih (by omega) (fun i hi h => hs i hi (by omega))).trans he

private theorem line_covers {n : ℕ} {s : Set (Fin (n+1))} (k : Fin (n+1))
    (hs : ∀ i, i ≠ k → i ∈ s) : (q24 n).q50 s (.inl false) (.inl true) := by
  intro u
  have hu := linePos_le n u
  have hx : q5 n (q8 n u) = u := linePos_inj n (q61 hu)
  have h0 : q5 n 0 = .inl false := by simp [q5]
  have h1 : q5 n (n+1) = .inl true := by simp [q5]
  by_cases h : q8 n u ≤ k.val
  · left
    rw [← h0, ← hx]
    apply (q64 (by omega) hu (fun i _ hi => hs i (fun he => by subst i; omega))).symm
  · right
    rw [← h1, ← hx]
    exact q64 hu le_rfl (fun i hi _ => hs i (fun he => by subst i; omega))

private theorem line_no_reach {n : ℕ} {s : Set (Fin (n+1))} {k : Fin (n+1)} (hk : k ∉ s) :
    ¬ ((q24 n).q2 s).Reachable (.inl false) (.inl true) := by
  intro h
  have hr := (reachable_iff_reflTransGen _ _).1 h
  clear h
  have step {u v} (h : ((q24 n).q2 s).Adj u v) (hu : q8 n u ≤ k.val) : q8 n v ≤ k.val := by
    obtain ⟨_, i, hi, he | he⟩ := (adj (q24 n)).1 h
    · rw [he.1, line_src] at hu
      rw [he.2, line_dst]
      have hn : i.val ≠ k.val := fun h => hk ((Fin.ext h : i = k) ▸ hi)
      omega
    · rw [he.1, line_dst] at hu
      rw [he.2, line_src]
      omega
  have closure {v} (h : Relation.ReflTransGen ((q24 n).q2 s).Adj (.inl false) v) : q8 n v ≤ k.val := by
    induction h with
    | refl => simp [q8]
    | tail _ h ih => exact step h ih
  have this := closure hr
  simp [q8] at this
  omega

private theorem q31 (n : ℕ) (j : Bool) (s : Set (Fin (n+1))) :
    (q24 n).q67 (.inl false) (.inl true) j s ↔
    if j then s = Set.univ else ∃ k : Fin (n+1), s = {k}ᶜ := by
  have cover_all : (q24 n).q50 Set.univ (.inl false) (.inl true) :=
    line_covers ⟨0, by omega⟩ (fun _ _ => Set.mem_univ _)
  have reach_all : ((q24 n).q2 Set.univ).Reachable (.inl false) (.inl true) := by
    have h := q64 (n := n) (s := Set.univ) (a := 0) (b := n+1)
      (by omega) le_rfl (fun i _ _ => Set.mem_univ i)
    simpa [q5] using h
  have comp := Set.ncard_add_ncard_compl s
  rw [Nat.card_fin] at comp
  have cv : Nat.card (Bool ⊕ Fin n) = n+2 := by simp [Nat.card_sum, Nat.card_eq_fintype_card]; omega
  cases j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      have he := h.2.2
      rw [cv] at he
      have hc : sᶜ.ncard = 1 := by change s.ncard + 2 = n+2 at he; omega
      obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp hc
      exact ⟨k, by simpa using congrArg (fun t : Set (Fin (n+1)) => tᶜ) hk⟩
    · rintro ⟨k, rfl⟩
      refine ⟨line_covers k (fun _ h => h), ?_, ?_⟩
      · simpa using line_no_reach (s := ({k} : Set (Fin (n+1)))ᶜ) (k := k) (by simp)
      · rw [cv]
        change ({k} : Set (Fin (n+1)))ᶜ.ncard + 2 = n+2
        simp at comp
        omega
  · simp only [↓reduceIte]
    constructor
    · intro h
      by_contra hn
      apply hn
      exact Set.eq_univ_of_forall fun k => by
        by_contra hk
        exact line_no_reach hk (h.2.1.mpr rfl)
    · rintro rfl
      exact ⟨cover_all, ⟨fun _ => rfl, fun _ => reach_all⟩, by simp; omega⟩

private theorem count_line (n : ℕ) (j : Bool) :
    Nat.card ((q24 n).q42 (.inl false) (.inl true) j) = if j then 1 else n+1 := by
  cases j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (Nat.card_congr ?_).trans (Nat.card_fin (n+1))
    symm
    apply Equiv.ofBijective (fun k : Fin (n+1) => (⟨{k}ᶜ, (q31 n false _).2 ⟨k,rfl⟩⟩ : (q24 n).q42 (.inl false) (.inl true) false))
    constructor
    · intro i j h
      exact Set.singleton_injective (compl_injective (congrArg Subtype.val h))
    · intro s
      obtain ⟨k,hk⟩ := (q31 n false s.1).1 s.2
      exact ⟨k, Subtype.ext hk.symm⟩
  · apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun s t => Subtype.ext (((q31 n true s.1).1 s.2).trans
      ((q31 n true t.1).1 t.2).symm)⟩, ⟨⟨_, (q31 n true Set.univ).2 rfl⟩⟩⟩

end q0

namespace q0

private def q17 {V U E : Type*} (W : q0 V E) (f : V ≃ U) : q0 U E :=
  ⟨f ∘ W.src, f ∘ W.dst⟩

private theorem q43 {V U E : Type*} (W : q0 V E) (f : V ≃ U)
    (s : Set E) (u v : V) : ((W.q17 f).q2 s).Reachable (f u) (f v) ↔ (W.q2 s).Reachable u v := by
  have h (u v) : (W.q2 s).Adj u v ↔ ((W.q17 f).q2 s).Adj (f u) (f v) := by
    rw [W.adj, (W.q17 f).adj]
    simp [q17, f.injective.eq_iff]
  constructor
  · intro H
    simpa using q68 f.symm (G := (W.q17 f).q2 s) (H := W.q2 s)
      (fun x y hxy => ((h (f.symm x) (f.symm y)).mpr (by simpa using hxy)).reachable) H
  · exact q68 f (fun _ _ hxy => ((h _ _).mp hxy).reachable)

private theorem relabel_valid {V U E : Type*} (W : q0 V E) (f : V ≃ U)
    (s : Set E) (a b : V) (j : Bool) :
    (W.q17 f).q67 (f a) (f b) j s ↔ W.q67 a b j s := by
  simp only [q67, ← Nat.card_congr f, q43]
  apply and_congr_left
  intro _
  constructor
  · intro h v
    simpa only [q43] using h (f v)
  · intro h v
    simpa only [q43, f.apply_symm_apply] using
      ((h (f.symm v)).imp ((q43 W f s _ _).mpr) ((q43 W f s _ _).mpr))

private theorem q66 {V U E : Type*} (W : q0 V E) (f : V ≃ U) (a b : V) (j : Bool) :
    Nat.card ((W.q17 f).q42 (f a) (f b) j) = Nat.card (W.q42 a b j) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun s => W.relabel_valid f s a b j)

private def stateDec {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (W : q0 V E) (a b : V) (j : Bool) (s : Finset E) : Decidable (W.q67 a b j (s : Set E)) := by
  letI : DecidableRel (W.q2 (s : Set E)).Adj := fun u v => decidable_of_iff
    (u ≠ v ∧ ∃ i : E, i ∈ s ∧ ((u = W.src i ∧ v = W.dst i) ∨ (u = W.dst i ∧ v = W.src i))) (W.adj).symm
  exact decidable_of_iff
    ((∀ v, (W.q2 (s : Set E)).Reachable v a ∨ (W.q2 (s : Set E)).Reachable v b) ∧
      ((W.q2 (s : Set E)).Reachable a b ↔ j = true) ∧ s.card + (if j then 1 else 2) = Fintype.card V)
    (by simp [q67, q50, Nat.card_eq_fintype_card])

private def q56 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (W : q0 V E) (a b : V) (j : Bool) : Finset (Finset E) :=
  @Finset.filter _ (fun s => W.q67 a b j (s : Set E)) (W.stateDec a b j) Finset.univ

private theorem count_masks {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (W : q0 V I) {X E : I → Type} [∀ i, Finite (X i)] [∀ i, Finite (E i)]
    (N : ∀ i, q0 (Bool ⊕ X i) (E i)) (a b : V) (j : Bool) :
    Nat.card ((W.q4 N).q42 (.inl a) (.inl b) j) =
      ∑ q ∈ W.q56 a b j, ∏ i : I,
        Nat.card ((N i).q42 (.inl false) (.inl true) (if i ∈ q then true else false)) := by
  classical
  rw [W.q62 N a b j]
  conv_rhs => rw [← Finset.sum_coe_sort]
  let S := W.q42 a b j
  let T := ↥(W.q56 a b j)
  have hm (q : Finset I) : q ∈ W.q56 a b j ↔ W.q67 a b j (q : Set I) := by
    simp [q56]
  let e : T ≃ S :=
    { toFun := fun q => ⟨q.1, (hm q.1).mp q.2⟩
      invFun := fun q => ⟨q.1.toFinite.toFinset, (hm _).2 (by simpa using q.2)⟩
      left_inv := fun q => Subtype.ext (by
        apply Finset.ext
        intro x
        exact Set.Finite.mem_toFinset _)
      right_inv := fun q => Subtype.ext (by simp) }
  letI : Fintype S := Fintype.ofFinite _
  exact Fintype.sum_equiv e.symm
    (fun q : S => ∏ i : I, Nat.card ((N i).q42 (.inl false) (.inl true) (if i ∈ q.1 then true else false)))
    (fun q : T => ∏ i : I, Nat.card ((N i).q42 (.inl false) (.inl true) (if i ∈ q.1 then true else false)))
    (fun x => Finset.prod_congr rfl fun i _ => by simp [e])

/-- Edge pages and vertex positions for an edge-labelled drawing. -/
private structure q58 {V E : Type*} (W : q0 V E) where
  pos : V → ℕ
  inj : Function.Injective pos
  up : E → Bool
  forward : ∀ i, pos (W.src i) < pos (W.dst i)
  separated : ∀ i k, up i = up k →
    ¬ (pos (W.src i) < pos (W.src k) ∧ pos (W.src k) < pos (W.dst i) ∧ pos (W.dst i) < pos (W.dst k))

private theorem q58.planar {V E : Type*} {W : q0 V E} (D : W.q58)
    (hi : Function.Injective W.q30) : IsPlanar (W.q2 Set.univ) := by
  classical
  let page (u v : V) := decide (∃ i : E, W.q30 i = s(u,v) ∧ D.up i = true)
  have he (i) (u v : V) (h : W.q30 i = s(u,v)) : page u v = D.up i := by
    have H : (∃ k : E, W.q30 k = s(u,v) ∧ D.up k = true) ↔ D.up i = true := by
      refine ⟨?_, fun hk => ⟨i, h, hk⟩⟩
      rintro ⟨k, hk, hu⟩
      rwa [hi (hk.trans h.symm)] at hu
    cases h' : D.up i <;> simp [page, H, h']
  refine Pages.planar ⟨D.pos, D.inj, page, ?_, ?_⟩
  · intro u v
    simp only [page, Sym2.eq_swap]
  · intro u v x y huv hxy hp hc
    obtain ⟨_, i, _, h₁ | h₁⟩ := W.adj.mp huv
    · obtain ⟨_, k, _, h₂ | h₂⟩ := W.adj.mp hxy
      · obtain ⟨rfl,rfl⟩ := h₁
        obtain ⟨rfl,rfl⟩ := h₂
        rw [he i _ _ rfl, he k _ _ rfl] at hp
        exact D.separated i k hp hc
      · rw [h₂.1, h₂.2] at hc
        exact (D.forward k).not_gt (hc.2.1.trans hc.2.2)
    · rw [h₁.1, h₁.2] at hc
      exact (D.forward i).not_gt (hc.1.trans hc.2.1)

private theorem q53 {V U E : Type*} (W : q0 V E) (f : V ≃ U)
    (h : Function.Injective W.q30) : Function.Injective (W.q17 f).q30 := by
  intro i k he
  apply h
  exact Sym2.eq_iff.mpr ((Sym2.eq_iff.mp he).imp
    (fun h => ⟨f.injective h.1, f.injective h.2⟩)
    (fun h => ⟨f.injective h.1, f.injective h.2⟩))

private def q58.q17 {V U E : Type*} {W : q0 V E} (D : W.q58) (f : V ≃ U) :
    (W.q17 f).q58 where
  pos := D.pos ∘ f.symm
  inj := D.inj.comp f.symm.injective
  up := D.up
  forward i := by simpa [q0.q17] using D.forward i
  separated i k hk := by simpa [q0.q17] using D.separated i k hk

private def lineLayout (n : ℕ) : (q24 n).q58 :=
  ⟨q8 n, linePos_inj n, fun _ => false, by simp only [line_src, line_dst]; omega,
    fun i k _ => by simp only [line_src, line_dst]; omega⟩

private theorem q63 (n : ℕ) : Function.Injective (q24 n).q30 := by
  intro i k h
  apply Fin.ext
  rcases Sym2.eq_iff.mp h with h | h <;>
    obtain ⟨ha,hb⟩ := h <;>
    have h₁ := congrArg (q8 n) ha <;>
    have h₂ := congrArg (q8 n) hb <;>
    simp only [line_src, line_dst] at h₁ h₂ <;> omega

end q0

namespace q0

section Placement

variable {V I : Type} (W : q0 V I) (d : I → ℕ)

private abbrev q40 := W.q4 (fun i => q24 (d i))

private def q49 (p : V → ℕ) (o : I → ℕ) : V ⊕ (Σ i, Fin (d i)) → ℕ
  | .inl v => p v
  | .inr ⟨i,x⟩ => o i + x.val + 1

private def q29 (o : I → ℕ) (i : I) := Set.Ioc (o i) (o i + d i)

private theorem subPos_inj (p : V → ℕ) (o : I → ℕ) (hp : Function.Injective p)
    (hc : ∀ v i, p v ∉ q29 d o i)
    (hi : ∀ i j, i ≠ j → Disjoint (q29 d o i) (q29 d o j)) :
    Function.Injective (q49 d p o) := by
  have hm (i : I) (x : Fin (d i)) : o i + x.val + 1 ∈ q29 d o i := by
    change o i < o i + x.val + 1 ∧ o i + x.val + 1 ≤ o i + d i
    omega
  intro a b h
  rcases a with a | ⟨i,x⟩ <;> rcases b with b | ⟨j,y⟩
  · exact congrArg Sum.inl (hp h)
  · change p a = o j + y.val+1 at h
    exact (hc a j (h ▸ hm j y)).elim
  · change o i + x.val+1 = p b at h
    exact (hc b i (h.symm ▸ hm i x)).elim
  · by_cases hij : i = j
    · subst j
      change o i + x.val + 1 = o i + y.val + 1 at h
      have he : x = y := Fin.ext (by omega)
      subst y; rfl
    · change o i + x.val+1 = o j + y.val+1 at h
      exact (Set.disjoint_left.mp (hi i j hij) (hm i x) (h ▸ hm j y)).elim

private def along (p : V → ℕ) (o : I → ℕ) (i : I) (k : ℕ) : ℕ :=
  if k = 0 then p (W.src i) else if k ≤ d i then o i + k else p (W.dst i)

private theorem position_vertex (p : V → ℕ) (o : I → ℕ) (i : I) (k : ℕ) :
    q49 d p o (W.q6 i (q5 (d i) k)) = W.along d p o i k := by
  by_cases hk : k = 0
  · simp [hk, q49, q6, along, q5]
  by_cases hi : k ≤ d i
  · simp [q5, along, hk, hi, show 0 < k by omega, q49, q6]; omega
  · simp [q5, along, hk, hi, q49, q6]

private theorem along_mono (p : V → ℕ) (o : I → ℕ) (i : I)
    (hl : p (W.src i) ≤ o i) (hr : o i+d i < p (W.dst i)) :
    StrictMonoOn (W.along d p o i) (Set.Iic (d i+1)) := by
  intro a ha b hb hab
  change b ≤ d i+1 at hb
  have h0 : b ≠ 0 := by omega
  by_cases ha0 : a = 0 <;> by_cases ha' : a ≤ d i <;> by_cases hb' : b ≤ d i <;>
    simp [along, ha0, h0, ha', hb'] <;> omega

private def Jump (p : V → ℕ) (o : I → ℕ) (i : I) (a b : ℕ) : Prop :=
  (d i = 0 ∧ a = p (W.src i) ∧ b = p (W.dst i)) ∨
  (0 < d i ∧ a = p (W.src i) ∧ b = o i+1) ∨
  (0 < d i ∧ a = o i+d i ∧ b = p (W.dst i))

private theorem jump_or_succ (p : V → ℕ) (o : I → ℕ) (i : I) (k : Fin (d i+1)) :
    let a := W.along d p o i k.val
    let b := W.along d p o i (k.val+1)
    W.Jump d p o i a b ∨ a+1 = b := by
  dsimp only
  have h := k.isLt
  by_cases hk : k.val = 0 <;> by_cases hd : d i = 0 <;> by_cases hb : k.val+1 ≤ d i <;>
    simp [Jump, along, hk, hd, hb, show k.val ≤ d i by omega] <;> omega

private def subdivideLayout (p : V → ℕ) (o : I → ℕ) (up : I → Bool)
    (hp : Function.Injective p)
    (hc : ∀ v i, p v ∉ q29 d o i)
    (hi : ∀ i j, i ≠ j → Disjoint (q29 d o i) (q29 d o j))
    (hl : ∀ i, p (W.src i) ≤ o i) (hr : ∀ i, o i + d i < p (W.dst i))
    (hs : ∀ i j, i ≠ j → up i = up j → ∀ {a b c t},
      W.Jump d p o i a b → W.Jump d p o j c t → ¬ (a < c ∧ c < b ∧ b < t)) :
    (W.q40 d).q58 := by

  have src (i : I) (k : Fin (d i+1)) :
      q49 d p o ((W.q40 d).src ⟨i,k⟩) = W.along d p o i k.val := W.position_vertex d p o i k.val
  have dst (i : I) (k : Fin (d i+1)) :
      q49 d p o ((W.q40 d).dst ⟨i,k⟩) = W.along d p o i (k.val+1) := W.position_vertex d p o i (k.val+1)
  refine ⟨q49 d p o, subPos_inj d p o hp hc hi, fun i => up i.1, ?_, ?_⟩
  · rintro ⟨i,k⟩
    rw [src, dst]
    exact W.along_mono d p o i (hl i) (hr i) (by change k.val ≤ _; omega)
      (by change k.val+1 ≤ _; omega) (by omega)
  · rintro ⟨i,k⟩ ⟨j,l⟩ eq
    change up i = up j at eq
    change ¬ (q49 d p o ((W.q40 d).src ⟨i,k⟩) < q49 d p o ((W.q40 d).src ⟨j,l⟩) ∧
      q49 d p o ((W.q40 d).src ⟨j,l⟩) < q49 d p o ((W.q40 d).dst ⟨i,k⟩) ∧
      q49 d p o ((W.q40 d).dst ⟨i,k⟩) < q49 d p o ((W.q40 d).dst ⟨j,l⟩))
    simp only [src, dst]
    intro h
    by_cases hij : i = j
    · subst j
      have hk : k.val < l.val := by
        by_contra! hkl
        exact h.1.not_ge ((W.along_mono d p o i (hl i) (hr i)).monotoneOn
          (by change l.val ≤ _; omega) (by change k.val ≤ _; omega) hkl)
      exact h.2.1.not_ge ((W.along_mono d p o i (hl i) (hr i)).monotoneOn
        (by change k.val+1 ≤ _; omega) (by change l.val ≤ _; omega) (by omega))
    · rcases W.jump_or_succ d p o i k with hk | hk <;> rcases W.jump_or_succ d p o j l with hh | hh
      · exact hs i j hij eq hk hh h
      · omega
      · omega
      · omega

set_option maxHeartbeats 3000000 in
private theorem q55 {X E : I → Type} (N : ∀ i, q0 (Bool ⊕ X i) (E i))
    (hd : ∀ i, W.src i ≠ W.dst i) (hl : ∀ i, Function.Injective (N i).q30)
    (hn : ∀ i k, (N i).src k ≠ (N i).dst k)
    (hc : ∀ i j, i ≠ j → W.q30 i = W.q30 j →
      (∀ k : E i, (∃ x, (N i).src k = .inr x) ∨ ∃ x, (N i).dst k = .inr x) ∨
      (∀ k : E j, (∃ x, (N j).src k = .inr x) ∨ ∃ x, (N j).dst k = .inr x)) :
    Function.Injective (W.q4 N).q30 := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  by_cases hij : i = j
  · subst j
    have h' : ( (N i).src k = (N i).src l ∧ (N i).dst k = (N i).dst l ) ∨
        ((N i).src k = (N i).dst l ∧ (N i).dst k = (N i).src l) := (Sym2.eq_iff.mp h).imp
      (fun hh => ⟨W.place_inj i (hd i) hh.1, W.place_inj i (hd i) hh.2⟩)
      (fun hh => ⟨W.place_inj i (hd i) hh.1, W.place_inj i (hd i) hh.2⟩)
    have he := hl i (Sym2.eq_iff.mpr h')
    exact congrArg (Sigma.mk i) he
  · exfalso
    have endpoints {i j : I} (hij : i ≠ j) {u v : Bool ⊕ X i} {x y : Bool ⊕ X j}
        (h : W.q6 i u = W.q6 j x) (h' : W.q6 i v = W.q6 j y) :
        (∃ a b c e : Bool, u = .inl a ∧ v = .inl b ∧ x = .inl c ∧ y = .inl e) := by
      have nop {i j : I} (hij : i ≠ j) {u : Bool ⊕ X i} {x : Bool ⊕ X j}
          (h : W.q6 i u = W.q6 j x) : ∃ a : Bool, u = .inl a := by
        rcases u with u | u
        · exact ⟨u,rfl⟩
        · exact (hij (W.place_inner h.symm).choose.symm).elim
      obtain ⟨a, ha⟩ := nop hij h
      obtain ⟨b, hb⟩ := nop hij h'
      obtain ⟨c, hc⟩ := nop hij.symm h.symm
      obtain ⟨d, hd⟩ := nop hij.symm h'.symm
      exact ⟨a, b, c, d, ha, hb, hc, hd⟩
    have check {u v : Bool ⊕ X i} {x y : Bool ⊕ X j} (hu : u ≠ v) (hx : x ≠ y)
        (h : W.q6 i u = W.q6 j x) (h' : W.q6 i v = W.q6 j y)
        (ok : (∃ z, u = .inr z) ∨ (∃ z, v = .inr z) ∨ (∃ z, x = .inr z) ∨ ∃ z, y = .inr z) : False := by
      obtain ⟨a,b,c,e,rfl,rfl,rfl,rfl⟩ := endpoints hij h h'
      simp at ok
    have cases' {u v : Bool ⊕ X i} {x y : Bool ⊕ X j} (hu : u ≠ v) (hx : x ≠ y)
        (h : W.q6 i u = W.q6 j x) (h' : W.q6 i v = W.q6 j y) : W.q30 i = W.q30 j := by
      obtain ⟨a,b,c,e,rfl,rfl,rfl,rfl⟩ := endpoints hij h h'
      cases a <;> cases b <;> cases c <;> cases e <;> simp_all [q6, q30, Sym2.eq_iff]

    have hk := hn i k
    have hh := hn j l
    rcases Sym2.eq_iff.mp h with h | h
    · have hq := hc i j hij (cases' hk hh h.1 h.2)
      apply check hk hh h.1 h.2
      exact hq.elim (fun h => (h k).imp id Or.inl) (fun h => Or.inr (Or.inr (h l)))
    · have hq := hc i j hij (cases' hk hh.symm h.1 h.2)
      apply check hk hh.symm h.1 h.2
      exact hq.elim (fun h => (h k).imp id Or.inl) (fun h => Or.inr (Or.inr ((h l).symm)))

end Placement
end q0

namespace q0

private abbrev left {X : Type} : Bool ⊕ X := .inl false
private abbrev right {X : Type} : Bool ⊕ X := .inl true
private abbrev middle {r : ℕ} (i : Fin r) : Bool ⊕ Fin r := .inr i

private structure q44 where
  X : Type
  E : Type
  [finX : Fintype X]
  [finE : Fintype E]
  wires : q0 (Bool ⊕ X) E
  drawing : wires.q58
  simple : Function.Injective wires.q30
  width : ℕ
  lo : drawing.pos left = 0
  hi : drawing.pos right = width
  bound : ∀ x : X, 0 < drawing.pos (.inr x) ∧ drawing.pos (.inr x) < width

private instance (N : q44) : Fintype N.X := N.finX
private instance (N : q44) : Fintype N.E := N.finE

private def q44.count (N : q44) (j : Bool) : ℕ := Nat.card (N.wires.q42 left right j)

private theorem line_inner {n : ℕ} (hn : 0 < n) (k : Fin (n+1)) :
    (∃ x, (q24 n).src k = .inr x) ∨ ∃ x, (q24 n).dst k = .inr x := by
  by_cases hk : k.val = 0
  · right
    refine ⟨⟨0, hn⟩, ?_⟩
    simp [q24, q5, hk, hn]
  · left
    refine ⟨⟨k.val-1, by omega⟩, ?_⟩
    have hh : (0 : Fin (n+1)) < k := by exact (show 0 < k.val by omega)
    simp [q24, q5, hh, show k.val ≤ n by omega]

private def q36 (n : ℕ) : q44 where
  X := Fin n
  E := Fin (n+1)
  wires := q24 n
  drawing := lineLayout n
  simple := q63 n
  width := n+1
  lo := rfl
  hi := rfl
  bound x := by change 0 < x.val+1 ∧ x.val+1 < n+1; omega

private theorem q60 (n : ℕ) (j : Bool) : (q36 n).count j = if j then 1 else n+1 := count_line n j

private def foldBead {K I : Type} [Fintype K] [Fintype I] {X E : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (E i)]
    (W : q0 (Bool ⊕ K) I) (N : ∀ i, q0 (Bool ⊕ X i) (E i)) (D : (W.q4 N).q58)
    (hs : Function.Injective (W.q4 N).q30) (w : ℕ) (h0 : D.pos (.inl left) = 0)
    (h1 : D.pos (.inl right) = w) (hb : ∀ x, 0 < D.pos (.inl (.inr x)) ∧ D.pos (.inl (.inr x)) < w)
    (hb' : ∀ i x, 0 < D.pos (.inr ⟨i,x⟩) ∧ D.pos (.inr ⟨i,x⟩) < w) : q44 where
  X := K ⊕ (Σ i, X i)
  E := Σ i, E i
  wires := (W.q4 N).q17 (Equiv.sumAssoc ..)
  drawing := D.q17 _
  simple := q53 _ _ hs
  width := w
  lo := h0
  hi := h1
  bound x := by
    rcases x with x | ⟨i,x⟩
    · exact hb x
    · exact hb' i x

set_option maxHeartbeats 3000000 in
private theorem q65 {K I : Type} [Fintype K] [Fintype I] {X E : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (E i)]
    (W : q0 (Bool ⊕ K) I) (N : ∀ i, q0 (Bool ⊕ X i) (E i)) (D : (W.q4 N).q58)
    (hs : Function.Injective (W.q4 N).q30) (w : ℕ) (h0 : D.pos (.inl left) = 0)
    (h1 : D.pos (.inl right) = w) (hb : ∀ x, 0 < D.pos (.inl (.inr x)) ∧ D.pos (.inl (.inr x)) < w)
    (hb' : ∀ i x, 0 < D.pos (.inr ⟨i,x⟩) ∧ D.pos (.inr ⟨i,x⟩) < w) (j : Bool) :
    (foldBead W N D hs w h0 h1 hb hb').count j = Nat.card ((W.q4 N).q42 (.inl left) (.inl right) j) :=
  q66 (W.q4 N) (Equiv.sumAssoc Bool K (Σ i, X i)) (.inl left) (.inl right) j

set_option maxHeartbeats 3000000 in
private def q27 {K I : Type} [Fintype K] [Fintype I] (W : q0 (Bool ⊕ K) I) (d : I → ℕ)
    (p : Bool ⊕ K → ℕ) (o : I → ℕ) (up : I → Bool) (hp : Function.Injective p)
    (hc : ∀ v i, p v ∉ q29 d o i)
    (hi : ∀ i j, i ≠ j → Disjoint (q29 d o i) (q29 d o j))
    (hl : ∀ i, p (W.src i) ≤ o i) (hr : ∀ i, o i + d i < p (W.dst i))
    (hs : ∀ i j, i ≠ j → up i = up j → ∀ {a b c t},
      W.Jump d p o i a b → W.Jump d p o j c t → ¬ (a < c ∧ c < b ∧ b < t))
    (hx : ∀ i j, i ≠ j → W.q30 i = W.q30 j → 0 < d i ∨ 0 < d j)
    (h0 : p left = 0) (hb : ∀ x : K, 0 < p (.inr x) ∧ p (.inr x) < p right) : q44 := by
  have hw (v) : p v ≤ p right := by
    rcases v with v | v
    · cases v
      · simp [left] at h0; simp [h0]
      · exact le_rfl
    · exact (hb v).2.le
  refine foldBead W (fun i => q24 (d i)) (W.subdivideLayout d p o up hp hc hi hl hr hs) ?_ (p right) h0 rfl hb ?_
  · apply W.q55 _ (fun i h => by have h' := hr i; have hh := hl i; rw [← h] at h'; omega)
      (fun i => q63 (d i)) (fun i k h => by have he := (lineLayout (d i)).forward k; rw [h] at he; exact lt_irrefl _ he)
    intro i j hij h
    exact (hx i j hij h).imp (fun hi e => line_inner hi e) (fun hj e => line_inner hj e)
  · intro i x
    change 0 < o i + x.val+1 ∧ o i + x.val+1 < p right
    have := (hr i).trans_le (hw (W.dst i))
    omega

set_option maxHeartbeats 3000000 in
private theorem q22 {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (W : q0 (Bool ⊕ K) I) (d : I → ℕ)
    (p : Bool ⊕ K → ℕ) (o : I → ℕ) (up : I → Bool) (hp : Function.Injective p)
    (hc : ∀ v i, p v ∉ q29 d o i)
    (hi : ∀ i j, i ≠ j → Disjoint (q29 d o i) (q29 d o j))
    (hl : ∀ i, p (W.src i) ≤ o i) (hr : ∀ i, o i + d i < p (W.dst i))
    (hs : ∀ i j, i ≠ j → up i = up j → ∀ {a b c t},
      W.Jump d p o i a b → W.Jump d p o j c t → ¬ (a < c ∧ c < b ∧ b < t))
    (hx : ∀ i j, i ≠ j → W.q30 i = W.q30 j → 0 < d i ∨ 0 < d j)
    (h0 : p left = 0) (hb : ∀ x : K, 0 < p (.inr x) ∧ p (.inr x) < p right) (j : Bool) :
    (W.q27 d p o up hp hc hi hl hr hs hx h0 hb).count j =
      ∑ q ∈ W.q56 left right j, ∏ i, if i ∈ q then 1 else d i+1 := by
  unfold q27
  erw [q65, count_masks]
  simp_rw [count_line]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ q <;> simp [hi]

private def q1 {r : ℕ} (w : ℕ) (coords : Fin r → ℕ) : Bool ⊕ Fin r → ℕ
  | .inl false => 0
  | .inl true => w
  | .inr j => coords j

private theorem q48 {r : ℕ} (w : ℕ) (coords : Fin r → ℕ) (hw : 0 < w)
    (hc : Function.Injective coords) (hb : ∀ j, 0 < coords j ∧ coords j < w) : Function.Injective (q1 w coords) := by
  intro u v h
  cases u with
  | inl a =>
    cases v with
    | inl b => cases a <;> cases b <;> simp_all [q1]
    | inr b => have := hb b; cases a <;> simp [q1] at h <;> omega
  | inr a =>
    cases v with
    | inl b => have := hb a; cases b <;> simp [q1] at h <;> omega
    | inr b => exact congrArg Sum.inr (hc h)

end q0

namespace q0

private def q28 : q0 (Bool ⊕ Fin 0) (Fin 2) :=
  ⟨![left, left], ![right, right]⟩

private def q11 (a b : ℕ) : Fin 2 → ℕ := ![a, b]
private def q33 (a b : ℕ) := q1 (a+b+1) ![]
private def q34 (a b : ℕ) : Fin 2 → ℕ := ![0, a]
private def cycleBeadPage : Fin 2 → Bool := ![false, true]

set_option maxHeartbeats 3000000 in
private def q69 (a b : ℕ) (h : 0 < a+b) : q44 := by
  refine q28.q27 (q11 a b) (q33 a b) (q34 a b) cycleBeadPage
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_
  · apply q48
    · simp <;> omega
    · intro i j h'
      fin_cases i <;> fin_cases j <;> simp at h' ⊢ <;> omega
    · intro i
      fin_cases i <;> simp <;> omega
  · intro v i
    rcases v with v | v
    · cases v <;> fin_cases i <;> simp [q33, q1, q11, q34, q29] <;> omega
    · fin_cases v <;> fin_cases i <;> simp [q33, q1, q11, q34, q29] <;> omega
  · intro i j hij
    simp only [Set.disjoint_left]
    intro u hu hv
    fin_cases i <;> fin_cases j <;> simp [q11, q34, q29] at hu hv hij <;> omega
  · intro i
    fin_cases i <;> simp [q28, q33, q34, q1] <;> omega
  · intro i
    fin_cases i <;> simp [q28, q33, q34, q11, q1] <;> omega
  · intro i j hij he a b c d h₁ h₂ h₃
    fin_cases i <;> fin_cases j <;> simp [cycleBeadPage, q28, q33, q34, q11, Jump, q1] at * <;> omega
  · intro i j hij he
    fin_cases i <;> fin_cases j <;> simp [q28, q11, q30, Sym2.eq_iff] at * <;> omega
  · intro i
    fin_cases i <;> simp [q33, q1] <;> omega

private theorem cycleBeadMasks1 : q28.q56 left right true = {{0}, {1}} := by
  decide +kernel

private theorem cycleBeadMasks0 : q28.q56 left right false = {∅} := by
  decide +kernel
private def q39 : q0 (Bool ⊕ Fin 0) (Fin 3) :=
  ⟨![left, left, left], ![right, right, right]⟩

private def q19 (a : ℕ) : Fin 3 → ℕ := ![1, a, 0]
private def q45 (a : ℕ) := q1 (a+2) ![]
private def q46 (a : ℕ) : Fin 3 → ℕ := ![0, 1, 0]
private def hubBeadPage : Fin 3 → Bool := ![false, true, true]

set_option maxHeartbeats 3000000 in
private def hubBead (a : ℕ) (h : 0 < a) : q44 := by
  refine q39.q27 (q19 a) (q45 a) (q46 a) hubBeadPage
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_
  · apply q48
    · simp <;> omega
    · intro i j h'
      fin_cases i <;> fin_cases j <;> simp at h' ⊢ <;> omega
    · intro i
      fin_cases i <;> simp <;> omega
  · intro v i
    rcases v with v | v
    · cases v <;> fin_cases i <;> simp [q45, q1, q19, q46, q29] <;> omega
    · fin_cases v <;> fin_cases i <;> simp [q45, q1, q19, q46, q29] <;> omega
  · intro i j hij
    simp only [Set.disjoint_left]
    intro u hu hv
    fin_cases i <;> fin_cases j <;> simp [q19, q46, q29] at hu hv hij <;> omega
  · intro i
    fin_cases i <;> simp [q39, q45, q46, q1] <;> omega
  · intro i
    fin_cases i <;> simp [q39, q45, q46, q19, q1] <;> omega
  · intro i j hij he a b c d h₁ h₂ h₃
    fin_cases i <;> fin_cases j <;> simp [hubBeadPage, q39, q45, q46, q19, Jump, q1] at * <;> omega
  · intro i j hij he
    fin_cases i <;> fin_cases j <;> simp [q39, q19, q30, Sym2.eq_iff] at * <;> omega
  · intro i
    fin_cases i <;> simp [q45, q1] <;> omega

private theorem hubBeadMasks1 : q39.q56 left right true = {{0}, {1}, {2}} := by
  decide +kernel

private theorem hubBeadMasks0 : q39.q56 left right false = {∅} := by
  decide +kernel
private def q13 : q0 (Bool ⊕ Fin 1) (Fin 4) :=
  ⟨![left, left, middle 0, left], ![right, middle 0, right, middle 0]⟩

private def q7 (a b c : ℕ) : Fin 4 → ℕ := ![a, b, c, 0]
private def q14 (a b c : ℕ) := q1 (a+b+c+2) ![a+b+1]
private def q15 (a b c : ℕ) : Fin 4 → ℕ := ![0, a, a+b+1, 0]
private def q70 : Fin 4 → Bool := ![false, true, true, true]

set_option maxHeartbeats 3000000 in
private def q41 (a b c : ℕ) (h : 0 < b) : q44 := by
  refine q13.q27 (q7 a b c) (q14 a b c) (q15 a b c) q70
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_
  · apply q48
    · simp <;> omega
    · intro i j h'
      fin_cases i <;> fin_cases j <;> simp at h' ⊢ <;> omega
    · intro i
      fin_cases i <;> simp <;> omega
  · intro v i
    rcases v with v | v
    · cases v <;> fin_cases i <;> simp [q14, q1, q7, q15, q29] <;> omega
    · fin_cases v <;> fin_cases i <;> simp [q14, q1, q7, q15, q29] <;> omega
  · intro i j hij
    simp only [Set.disjoint_left]
    intro u hu hv
    fin_cases i <;> fin_cases j <;> simp [q7, q15, q29] at hu hv hij <;> omega
  · intro i
    fin_cases i <;> simp [q13, q14, q15, q1] <;> omega
  · intro i
    fin_cases i <;> simp [q13, q14, q15, q7, q1] <;> omega
  · intro i j hij he a b c d h₁ h₂ h₃
    fin_cases i <;> fin_cases j <;> simp [q70, q13, q14, q15, q7, Jump, q1] at * <;> omega
  · intro i j hij he
    fin_cases i <;> fin_cases j <;> simp [q13, q7, q30, Sym2.eq_iff] at * <;> omega
  · intro i
    fin_cases i <;> simp [q14, q1] <;> omega

private theorem triangleBeadMasks1 : q13.q56 left right true = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 3}} := by
  decide +kernel

private theorem triangleBeadMasks0 : q13.q56 left right false = {{1}, {2}, {3}} := by
  decide +kernel
private def q16 : q0 (Bool ⊕ Fin 2) (Fin 5) :=
  ⟨![left, middle 0, left, middle 1, middle 0], ![middle 0, right, middle 1, right, middle 1]⟩

private def q9 (a b : ℕ) : Fin 5 → ℕ := ![0, a, 0, b, 0]
private def q20 (a b : ℕ) := q1 (a+b+3) ![1, a+2]
private def q21 (a b : ℕ) : Fin 5 → ℕ := ![0, 1, 0, a+2, 1]
private def diamondBeadPage : Fin 5 → Bool := ![false, false, true, true, true]

set_option maxHeartbeats 3000000 in
private def q54 (a b : ℕ) : q44 := by
  refine q16.q27 (q9 a b) (q20 a b) (q21 a b) diamondBeadPage
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_
  · apply q48
    · simp <;> omega
    · intro i j h'
      fin_cases i <;> fin_cases j <;> simp at h' ⊢ <;> omega
    · intro i
      fin_cases i <;> simp <;> omega
  · intro v i
    rcases v with v | v
    · cases v <;> fin_cases i <;> simp [q20, q1, q9, q21, q29] <;> omega
    · fin_cases v <;> fin_cases i <;> simp [q20, q1, q9, q21, q29] <;> omega
  · intro i j hij
    simp only [Set.disjoint_left]
    intro u hu hv
    fin_cases i <;> fin_cases j <;> simp [q9, q21, q29] at hu hv hij <;> omega
  · intro i
    fin_cases i <;> simp [q16, q20, q21, q1] <;> omega
  · intro i
    fin_cases i <;> simp [q16, q20, q21, q9, q1] <;> omega
  · intro i j hij he a b c d h₁ h₂ h₃
    fin_cases i <;> fin_cases j <;> simp [diamondBeadPage, q16, q20, q21, q9, Jump, q1] at * <;> omega
  · intro i j hij he
    fin_cases i <;> fin_cases j <;> simp [q16, q9, q30, Sym2.eq_iff] at * <;> omega
  · intro i
    fin_cases i <;> simp [q20, q1] <;> omega

set_option maxHeartbeats 3000000 in
private theorem diamondBeadMasks1 : q16.q56 left right true = {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {2, 3, 4}} := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem diamondBeadMasks0 : q16.q56 left right false = {{0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 4}, {3, 4}} := by
  decide +kernel

end q0

namespace q0

private theorem cycleBead_counts (a b : ℕ) (h : 0 < a+b) :
    (q69 a b h).count true = a+b+2 ∧
    (q69 a b h).count false = (a+1)*(b+1) := by
  constructor <;> unfold q69 <;> erw [q22]
  · rw [cycleBeadMasks1]
    simp [Fin.prod_univ_two, q11] <;> omega
  · rw [cycleBeadMasks0]
    simp [Fin.prod_univ_two, q11]

private theorem hubBead_counts (a : ℕ) (h : 0 < a) :
    (hubBead a h).count true = 3*(a+1)+2 ∧ (hubBead a h).count false = 2*(a+1) := by
  constructor <;> unfold hubBead <;> erw [q22]
  · rw [hubBeadMasks1]
    simp [Fin.prod_univ_succ, q19] <;> ring
  · rw [hubBeadMasks0]
    simp [Fin.prod_univ_succ, q19]

private theorem q57 (a b c : ℕ) (h : 0 < b) :
    (q41 a b c h).count true = (a+c+2)*(b+2)+(b+1) ∧
    (q41 a b c h).count false = (a+1)*((b+1)+(c+1)*(b+2)) := by
  constructor <;> unfold q41 <;> erw [q22]
  · rw [triangleBeadMasks1]
    simp (disch := decide) [Finset.sum_insert, Fin.prod_univ_succ, q7] <;> ring
  · rw [triangleBeadMasks0]
    simp (disch := decide) [Finset.sum_insert, Fin.prod_univ_succ, q7] <;> ring

set_option maxHeartbeats 3000000 in
private theorem diamondBead_counts (a b : ℕ) :
    (q54 a b).count true = 3*(a+b+2)+2 ∧
    (q54 a b).count false = 2*(a+b+2)+1+3*(a+1)*(b+1) := by
  constructor <;> unfold q54 <;> erw [q22]
  · rw [diamondBeadMasks1]
    simp (disch := decide) [Finset.sum_insert, Fin.prod_univ_succ, q9] <;> ring
  · rw [diamondBeadMasks0]
    simp (disch := decide) [Finset.sum_insert, Fin.prod_univ_succ, q9] <;> ring

end q0

namespace q0

private def q18 {V I : Type} (W : q0 V I) (N : I → q44) (p : V → ℕ) (o : I → ℕ) :
    V ⊕ (Σ i, (N i).X) → ℕ
  | .inl v => p v
  | .inr ⟨i,x⟩ => o i + (N i).drawing.pos (.inr x)

private theorem polePos_inj {V I : Type} (W : q0 V I) (N : I → q44) (p : V → ℕ) (o : I → ℕ)
    (hp : Function.Injective p)
    (hm : ∀ v i, ¬ (o i < p v ∧ p v < o i + (N i).width))
    (hj : ∀ i j, i ≠ j → Nonempty (N i).X → Nonempty (N j).X →
      o i + (N i).width ≤ o j ∨ o j + (N j).width ≤ o i) :
    Function.Injective (W.q18 N p o) := by
  intro u v h
  rcases u with u | ⟨i,x⟩ <;> rcases v with v | ⟨j,y⟩
  · exact congrArg Sum.inl (hp h)
  · have hb := (N j).bound y
    change p u = o j + (N j).drawing.pos (.inr y) at h
    exact (hm u j (by omega)).elim
  · have ha := (N i).bound x
    change o i + (N i).drawing.pos (.inr x) = p v at h
    exact (hm v i (by omega)).elim
  · change o i + (N i).drawing.pos (.inr x) = o j + (N j).drawing.pos (.inr y) at h
    by_cases h' : i = j
    · subst j
      have he : x = y := Sum.inr.inj ((N i).drawing.inj (Nat.add_left_cancel h))
      subst y; rfl
    · have h₁ := (N i).bound x
      have h₂ := (N j).bound y
      exact False.elim (by rcases hj i j h' ⟨x⟩ ⟨y⟩ with hh | hh <;> omega)

private theorem q10 {V I : Type} (W : q0 V I) (N : I → q44) (p : V → ℕ) (o : I → ℕ)
    (hl : ∀ i, p (W.src i) ≤ o i) (hr : ∀ i, o i + (N i).width ≤ p (W.dst i))
    (hd : ∀ i, p (W.src i) < p (W.dst i)) (i : I) (x : Bool ⊕ (N i).X) :
    p (W.src i) ≤ W.q18 N p o (W.q6 i x) ∧ W.q18 N p o (W.q6 i x) ≤ p (W.dst i) := by
  rcases x with x | x
  · cases x
    · exact ⟨le_rfl, (hd i).le⟩
    · exact ⟨(hd i).le, le_rfl⟩
  · have := (N i).bound x
    have := hl i
    have := hr i
    change _ ≤ o i + _ ∧ o i + _ ≤ _
    constructor <;> omega

private theorem q35 {V I : Type} (W : q0 V I) (N : I → q44) (p : V → ℕ) (o : I → ℕ)
    (hl : ∀ i, p (W.src i) ≤ o i) (hr : ∀ i, o i + (N i).width ≤ p (W.dst i))
    (hd : ∀ i, p (W.src i) < p (W.dst i)) (i : I) (u v : Bool ⊕ (N i).X) :
    W.q18 N p o (W.q6 i u) < W.q18 N p o (W.q6 i v) ↔
    (N i).drawing.pos u < (N i).drawing.pos v := by
  have hw : 0 < (N i).width := by
    have hh := (N i).drawing.inj.ne (show (left : Bool ⊕ (N i).X) ≠ right by simp)
    rw [(N i).lo, (N i).hi] at hh
    omega
  have hli := hl i
  have hri := hr i
  rcases u with u | u <;> rcases v with v | v
  · cases u <;> cases v <;> simp [q18, q6, (N i).lo, (N i).hi, hd i, hw, (hd i).not_gt]
  · have hb := (N i).bound v
    cases u <;> simp [q18, q6, (N i).lo, (N i).hi] <;> omega
  · have hb := (N i).bound u
    cases v <;> simp [q18, q6, (N i).lo, (N i).hi] <;> omega
  · simp [q18, q6]

private def q72 {V I : Type} (W : q0 V I) (N : I → q44) (p : V → ℕ) (o : I → ℕ)
    (hp : Function.Injective p)
    (hm : ∀ v i, ¬ (o i < p v ∧ p v < o i + (N i).width))
    (hj : ∀ i j, i ≠ j → Nonempty (N i).X → Nonempty (N j).X →
      o i + (N i).width ≤ o j ∨ o j + (N j).width ≤ o i)
    (hl : ∀ i, p (W.src i) ≤ o i) (hr : ∀ i, o i + (N i).width ≤ p (W.dst i))
    (hd : ∀ i, p (W.src i) < p (W.dst i))
    (hx : ∀ i j, i ≠ j → ∀ k : (N i).E, ∀ l : (N j).E,
      ¬ (W.q18 N p o (W.q6 i ((N i).wires.src k)) < W.q18 N p o (W.q6 j ((N j).wires.src l)) ∧
         W.q18 N p o (W.q6 j ((N j).wires.src l)) < W.q18 N p o (W.q6 i ((N i).wires.dst k)) ∧
         W.q18 N p o (W.q6 i ((N i).wires.dst k)) < W.q18 N p o (W.q6 j ((N j).wires.dst l)))) :
    (W.q4 fun i => (N i).wires).q58 := by
  refine ⟨W.q18 N p o, polePos_inj W N p o hp hm hj, fun i => (N i.1).drawing.up i.2, ?_, ?_⟩
  · rintro ⟨i,k⟩
    exact (W.q35 N p o hl hr hd i _ _).mpr ((N i).drawing.forward k)
  · rintro ⟨i,k⟩ ⟨j,l⟩ eq H
    by_cases hij : i = j
    · subst j
      exact (N i).drawing.separated k l eq
        ⟨(W.q35 N p o hl hr hd i _ _).mp H.1,
          (W.q35 N p o hl hr hd i _ _).mp H.2.1,
          (W.q35 N p o hl hr hd i _ _).mp H.2.2⟩
    · exact hx i j hij k l H

set_option maxHeartbeats 3000000 in
private def q52 {n : ℕ} (N : Fin (n+1) → q44) (D : ℕ) (hD : 0 < D)
    (hN : ∀ i, (N i).width ≤ D) : q44 := by
  let p (v : Bool ⊕ Fin n) := D * q8 n v
  let o (i : Fin (n+1)) := D * i.val
  have hl (i) : p ((q24 n).src i) ≤ o i := by simp [p,o]
  have he (i) : p ((q24 n).dst i) = o i + D := by simp [p,o,Nat.mul_add]
  have hr (i) : o i + (N i).width ≤ p ((q24 n).dst i) := by rw [he]; exact Nat.add_le_add_left (hN i) _
  have hd (i) : p ((q24 n).src i) < p ((q24 n).dst i) := by simp [p,o]; exact Nat.mul_lt_mul_of_pos_left (by omega) hD
  have lim (i j : Fin (n+1)) (h : i < j) : o i + D ≤ o j := by
    simpa [o, Nat.mul_add] using Nat.mul_le_mul_left D (show i.val+1 ≤ j.val from h)
  have dis (i j : Fin (n+1)) (h : i ≠ j) : o i + D ≤ o j ∨ o j+D ≤ o i :=
    (lt_or_gt_of_ne h).imp (lim i j) (lim j i)
  let L := (q24 n).q72 N p o (fun _ _ h => linePos_inj n (Nat.eq_of_mul_eq_mul_left hD h))
    (fun v i h => by
      by_cases hh : q8 n v ≤ i.val
      · exact h.1.not_ge (Nat.mul_le_mul_left D hh)
      · exact h.2.not_ge ((Nat.add_le_add_left (hN i) _).trans (by
          simpa [p,o,Nat.mul_add] using Nat.mul_le_mul_left D (show i.val+1 ≤ q8 n v by omega))))
    (fun i j h _ _ => (dis i j h).imp (fun hi => (Nat.add_le_add_left (hN i) _).trans hi)
      (fun hj => (Nat.add_le_add_left (hN j) _).trans hj)) hl hr hd
    (fun i j h k l h' => by
      have l₁ := (q24 n).q10 N p o hl hr hd i ((N i).wires.src k)
      have l₂ := (q24 n).q10 N p o hl hr hd i ((N i).wires.dst k)
      have l₃ := (q24 n).q10 N p o hl hr hd j ((N j).wires.src l)
      rcases dis i j h with hh | hh
      · have : p ((q24 n).dst i) ≤ p ((q24 n).src j) := by simpa [he,p,o] using hh
        omega
      · have : p ((q24 n).dst j) ≤ p ((q24 n).src i) := by simpa [he,p,o] using hh
        have l₄ := (q24 n).q10 N p o hl hr hd j ((N j).wires.dst l)
        omega)
  refine foldBead (q24 n) (fun i => (N i).wires) L ?_ (D*(n+1)) (by simp [L, p, q72, q18, q8]) rfl ?_ ?_
  · refine (q24 n).q55 _ (fun i h => (hd i).ne (congrArg p h)) (fun i => (N i).simple)
      (fun i k h => (N i).drawing.forward k |>.ne (congrArg (N i).drawing.pos h)) ?_
    exact fun i j h he => (h (q63 n he)).elim
  · intro x
    change 0 < D * (x.val+1) ∧ D*(x.val+1) < D*(n+1)
    exact ⟨by positivity, Nat.mul_lt_mul_of_pos_left (by omega) hD⟩
  · intro i x
    have hb := (N i).bound x
    have hi := hN i
    change 0 < o i + (N i).drawing.pos (.inr x) ∧ o i + (N i).drawing.pos (.inr x) < D*(n+1)
    have hp : o i+D ≤ D*(n+1) := by
      simpa [o, Nat.mul_add] using Nat.mul_le_mul_left D (show i.val+1 ≤ n+1 from i.isLt)
    omega

private theorem seriesBead_card {n : ℕ} (N : Fin (n+1) → q44) (D : ℕ) (hD : 0 < D) (hN : ∀ i, (N i).width ≤ D) :
    Nat.card (q52 N D hD hN).X = n + ∑ i, Nat.card (N i).X := by
  change Nat.card (Fin n ⊕ (Σ i : Fin (n+1), (N i).X)) = _
  rw [Nat.card_sum, Nat.card_fin, Nat.card_sigma]

set_option maxHeartbeats 3000000 in
private theorem seriesBead_counts {n : ℕ} (N : Fin (n+1) → q44) (D : ℕ) (hD : 0 < D) (hN : ∀ i, (N i).width ≤ D) :
    (q52 N D hD hN).count true = ∏ i, (N i).count true ∧
    (q52 N D hD hN).count false = ∑ i : Fin (n+1), ∏ j : Fin (n+1), (N j).count (decide (i ≠ j)) := by
  classical
  constructor
  · unfold q52
    erw [q65, q62]
    let S := (q24 n).q42 (left : Bool ⊕ Fin n) right true
    let q : S := ⟨Set.univ, (q31 n true _).2 rfl⟩
    rw [Finset.sum_eq_single q]
    · simp [q, q44.count]
    · intro r hr hn
      exact (hn (Subtype.ext ((q31 n true r.1).1 r.2))).elim
    · simp
  · unfold q52
    erw [q65, q62]
    let S := (q24 n).q42 (left : Bool ⊕ Fin n) right false
    let e : Fin (n+1) ≃ S := Equiv.ofBijective
      (fun k : Fin (n+1) => ⟨{k}ᶜ, (q31 n false _).2 ⟨k,rfl⟩⟩)
      ⟨fun i j h => Set.singleton_injective (compl_injective (congrArg Subtype.val h)),
        fun s => by obtain ⟨k,hk⟩ := (q31 n false s.1).1 s.2; exact ⟨k, Subtype.ext hk.symm⟩⟩
    letI : Fintype S := Fintype.ofFinite _
    symm
    apply Fintype.sum_equiv e
    intro i
    apply Finset.prod_congr rfl
    intro j _
    have eq : (e i).1 = ({i} : Set _)ᶜ := by rfl
    rw [eq]
    apply congrArg (N j).count
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h]

end q0

namespace q0

private def q3 : q0 (Bool ⊕ Fin 2) (Fin 4) :=
  ⟨![left, middle 0, left, middle 1], ![middle 0, middle 1, middle 1, right]⟩

private theorem claspMasks : q3.q56 left right true = {{0,1,3}, {0,2,3}, {1,2,3}} := by
  decide +kernel

private theorem q44.width_pos (N : q44) : 0 < N.width := by
  have h := N.drawing.inj.ne (show (left : Bool ⊕ N.X) ≠ right by simp)
  rw [N.lo, N.hi] at h
  omega

set_option maxHeartbeats 3000000 in
private theorem closeBead (N : q44) (k t : ℕ) :
    ∃ G : SimpleGraph (Fin (Nat.card N.X + k + t + 4)),
      IsPlanar G ∧ spanningTreeCount G = (k+2)*N.count true + N.count false := by
  let B : Fin 4 → q44 := ![N, q36 k, q36 0, q36 t]
  let p := q1 (N.width+k+t+2) (![N.width, N.width+k+1] : Fin 2 → ℕ)
  let o : Fin 4 → ℕ := ![0, N.width, 0, N.width+k+1]
  have w := N.width_pos
  have hp : Function.Injective p := by
    apply q48
    · omega
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
    · intro i
      fin_cases i <;> simp <;> omega
  have hm (v) (i : Fin 4) : ¬ (o i < p v ∧ p v < o i + (B i).width) := by
    rcases v with v | v
    · cases v <;> fin_cases i <;> simp [p, o, B, q1, q36] <;> omega
    · fin_cases v <;> fin_cases i <;> simp [p,o,B,q1,q36] <;> omega
  have hj (i j : Fin 4) (h : i ≠ j) (hi : Nonempty (B i).X) (hj : Nonempty (B j).X) :
      o i + (B i).width ≤ o j ∨ o j + (B j).width ≤ o i := by
    have h₂i : i ≠ 2 := fun e => by subst i; exact Fin.elim0 hi.some
    have h₂j : j ≠ 2 := fun e => by subst j; exact Fin.elim0 hj.some
    fin_cases i <;> fin_cases j <;> simp [B,o,q36] at * <;> omega
  have hl (i : Fin 4) : p (q3.src i) ≤ o i := by
    fin_cases i <;> simp [B, p, o, q36, q3, q1]
  have hr (i : Fin 4) : o i + (B i).width ≤ p (q3.dst i) := by
    fin_cases i <;> simp [B,p,o,q36,q3,q1,Nat.add_assoc] <;> omega
  have hd (i : Fin 4) : p (q3.src i) < p (q3.dst i) := by
    fin_cases i <;> simp [B,p,o,q36,q3,q1,Nat.add_assoc] <;> omega
  have bridge (e : (B (2 : Fin 4)).E) : ((B (2 : Fin 4)).wires.src e = left ∧ (B (2 : Fin 4)).wires.dst e = right) := by
    change (q24 0).src e = left ∧ (q24 0).dst e = right
    fin_cases e
    decide
  have sep (i j : Fin 4) (h : i ≠ j) (hi : i ≠ 2) (hj : j ≠ 2) :
      p (q3.dst i) ≤ p (q3.src j) ∨ p (q3.dst j) ≤ p (q3.src i) := by
    fin_cases i <;> fin_cases j <;> simp [p, q3, q1] at * <;> omega
  have front (i : Fin 4) (h : i ≠ 3) : p (q3.dst i) ≤ N.width+k+1 := by
    fin_cases i <;> simp [p, q3, q1] at * <;> omega
  have back : N.width+k+1 ≤ p (q3.src 3) := le_rfl
  have fix₁ (e : (B 2).E) : q3.q18 B p o (q3.q6 2 ((B 2).wires.src e)) = 0 := by
    rw [(bridge e).1]; rfl
  have fix₂ (e : (B 2).E) : q3.q18 B p o (q3.q6 2 ((B 2).wires.dst e)) = N.width+k+1 := by
    rw [(bridge e).2]; rfl
  let D := q3.q72 B p o hp hm hj hl hr hd (by
    intro i j h e f hk
    have a₁ := q3.q10 B p o hl hr hd i ((B i).wires.src e)
    have a₂ := q3.q10 B p o hl hr hd i ((B i).wires.dst e)
    have b₁ := q3.q10 B p o hl hr hd j ((B j).wires.src f)
    have b₂ := q3.q10 B p o hl hr hd j ((B j).wires.dst f)
    by_cases hi : i = 2
    · subst i
      rw [fix₁ e, fix₂ e] at hk
      by_cases hj : j = 3
      · subst j; omega
      · have := front j hj; omega
    by_cases hj : j = 2
    · subst j
      rw [fix₁ f, fix₂ f] at hk
      omega
    rcases sep i j h hi hj with h | h <;> omega)
  let W := q3.q4 fun i => (B i).wires
  have hW : Function.Injective W.q30 := by
    refine q3.q55 _ (fun i h => (hd i).ne (congrArg p h))
      (fun i => (B i).simple) (fun i k h => (B i).drawing.forward k |>.ne (congrArg (B i).drawing.pos h)) ?_
    intro i j h he
    fin_cases i <;> fin_cases j <;> simp [q3, q30, Sym2.eq_iff] at h he
  have hcard : Nat.card ((Bool ⊕ Fin 2) ⊕ (Σ i : Fin 4, (B i).X)) = Nat.card N.X + k + t + 4 := by
    change Nat.card ((Bool ⊕ Fin 2) ⊕ (Σ i : Fin 4, (B i).X)) = _
    rw [Nat.card_sum, Nat.card_sigma]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change Nat.card (Bool ⊕ Fin 2) + (Nat.card N.X + (Nat.card (Fin k) + (Nat.card (Fin 0) + (Nat.card (Fin t) + 0)))) = _
    simp [Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool)] <;> omega
  let f := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard)
  let H := W.q17 f
  have Hs : Function.Injective H.q30 := q53 _ _ hW
  have Hd := D.q17 f
  refine ⟨H.q2 Set.univ, Hd.planar Hs, ?_⟩
  rw [card_trees H Hs (fun i h => (Hd.forward i).ne (congrArg Hd.pos h)) (f (.inl left)) (f (.inl right)),
    q66 W f, count_masks q3 _ left right true, claspMasks]
  simp (disch := decide) [Finset.sum_insert, Fin.prod_univ_succ, B, ← q44.count.eq_1, q60] <;> ring

end q0

namespace q0

private def q32 : q0 (Bool ⊕ Fin 1) (Fin 3) :=
  ⟨![left, middle 0, middle 0], ![right, right, right]⟩

private def q25 (a : ℕ) : Fin 3 → ℕ := ![0, 0, a]
private def q37 (a : ℕ) := q1 (a+2) ![1]
private def q38 (a : ℕ) : Fin 3 → ℕ := ![0, 1, 1]
private def zeroBeadPage : Fin 3 → Bool := ![false, true, false]

set_option maxHeartbeats 3000000 in
private def zeroBead (a : ℕ) (h : 0 < a) : q44 := by
  refine q32.q27 (q25 a) (q37 a) (q38 a) zeroBeadPage
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_
  · apply q48
    · simp <;> omega
    · intro i j h'
      fin_cases i <;> fin_cases j <;> simp at h' ⊢ <;> omega
    · intro i
      fin_cases i <;> simp <;> omega
  · intro v i
    rcases v with v | v
    · cases v <;> fin_cases i <;> simp [q37, q1, q25, q38, q29] <;> omega
    · fin_cases v <;> fin_cases i <;> simp [q37, q1, q25, q38, q29] <;> omega
  · intro i j hij
    simp only [Set.disjoint_left]
    intro u hu hv
    fin_cases i <;> fin_cases j <;> simp [q25, q38, q29] at hu hv hij <;> omega
  · intro i
    fin_cases i <;> simp [q32, q37, q38, q1] <;> omega
  · intro i
    fin_cases i <;> simp [q32, q37, q38, q25, q1] <;> omega
  · intro i j hij he a b c d h₁ h₂ h₃
    fin_cases i <;> fin_cases j <;> simp [zeroBeadPage, q32, q37, q38, q25, Jump, q1] at * <;> omega
  · intro i j hij he
    fin_cases i <;> fin_cases j <;> simp [q32, q25, q30, Sym2.eq_iff] at * <;> omega
  · intro i
    fin_cases i <;> simp [q37, q1] <;> omega

private theorem zeroBeadMasks1 : q32.q56 left right true = {{0, 1}, {0, 2}} := by
  decide +kernel

private theorem zeroBeadMasks0 : q32.q56 left right false = {{1}, {2}} := by
  decide +kernel

private theorem zeroBead_counts (a : ℕ) (h : 0 < a) :
    (zeroBead a h).count true = a+2 ∧ (zeroBead a h).count false = a+2 := by
  constructor <;> unfold zeroBead <;> erw [q22]
  · rw [zeroBeadMasks1]
    simp (disch := decide) [Finset.sum_insert, Fin.prod_univ_succ, q25] <;> omega
  · rw [zeroBeadMasks0]
    simp (disch := decide) [Finset.sum_insert, Fin.prod_univ_succ, q25] <;> omega

private theorem q71 : ¬ IsSquare (2 : ZMod 3) := by
  change ¬ ∃ x : ZMod 3, 2 = x * x
  decide +kernel
private theorem three_nonsquare {p : ℕ} [Fact p.Prime] (hp : p % 12 = 5) : ¬ IsSquare (3 : ZMod p) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have he : (p : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod p 3]
    rw [show p % 3 = 2 by omega]
    rfl
  exact fun h => q71 (he ▸
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) (by omega) (by decide)).1 h)

set_option maxHeartbeats 3000000 in
private theorem pBead {p : ℕ} (h : Nat.Prime p) (hp : p % 12 = 5) (hp' : 5 < p) (z : ZMod p) :
    ∃ N : q44, N.width ≤ p ∧ N.count true = p ∧ N.count false ≤ p*p ∧ (N.count false : ZMod p) = z := by
  letI : Fact (Nat.Prime p) := ⟨h⟩
  by_cases hz : z = 0
  · let N := zeroBead (p-2) (by omega)
    have he := zeroBead_counts (p-2) (by omega)
    have hp₂ : p-2+2 = p := by omega
    refine ⟨N, by change p-2+2 ≤ p; omega, he.1.trans hp₂, ?_, ?_⟩
    · rw [he.2, hp₂]; exact Nat.le_mul_of_pos_right _ h.pos
    · rw [he.2, hp₂, hz]; exact ZMod.natCast_self p
  by_cases hs : IsSquare (-z)
  · obtain ⟨r, hr⟩ := hs
    have hr0 : r ≠ 0 := by intro he; simp [he, hz] at hr
    let d := r.val
    have hd₀ : 0 < d := Nat.pos_of_ne_zero (fun he => hr0 (((ZMod.val_eq_zero r).mp he)))
    have hd₁ : d < p := r.val_lt
    let N := q69 (d-1) (p-d-1) (by omega)
    have hN := cycleBead_counts (d-1) (p-d-1) (by omega)
    have hf : N.count false = d*(p-d) := by rw [hN.2]; congr 1 <;> omega
    have hw : N.width ≤ p := by change (d-1)+(p-d-1)+1 ≤ p; omega
    refine ⟨N,hw,by rw [hN.1]; omega, ?_, ?_⟩
    · rw [hf]; gcongr <;> omega
    · rw [hf, Nat.cast_mul, Nat.cast_sub hd₁.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      linear_combination hr
  have h3 : ¬ IsSquare (3 : ZMod p) := three_nonsquare hp
  have h3' : (3 : ZMod p) ≠ 0 := fun he => h3 ⟨0, by simp [he]⟩
  have h2' : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat]
    exact fun he => (by omega : ¬ (p ≤ 2)) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp he))
  have hr' : IsSquare ((-z)*3) := by
    apply (quadraticChar_one_iff_isSquare (mul_ne_zero (neg_ne_zero.mpr hz) h3')).1
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hs,
      quadraticChar_neg_one_iff_not_isSquare.mpr h3]; norm_num
  obtain ⟨r',hr'⟩ := hr'
  let r := r'/3
  have hr : z = -3*r^2 := by
    dsimp [r]; field_simp [h3']; linear_combination -hr'
  let c := (p-2)/3
  have hc : p = 3*c+2 := by dsimp [c]; omega
  have hc' : c % 2 = 1 := by dsimp [c]; omega
  have hc0 : 1 < c := by omega
  have hcz : (3:ZMod p)*(c:ZMod p)+2 = 0 := by
    have he := congrArg (fun n : ℕ => (n : ZMod p)) hc
    simpa using he.symm
  let a := (2*r).val
  have ha : a < p := ZMod.val_lt _
  have ha0 : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro ha
    have he := (mul_eq_zero.mp (((ZMod.val_eq_zero (2*r)).mp ha))).resolve_left h2'
    exact hz (by simp [hr,he])
  let u := if (a%2=0 ∧ a≤2*c) ∨ (a%2=1 ∧ a≤c) then a else p-a
  have hu0 : 0 < u := by dsimp [u]; split <;> omega
  have hu : (u%2=0 ∧ u≤2*c) ∨ (u%2=1 ∧ u≤c) := by
    dsimp [u]; split
    · assumption
    · omega
  have huZ : (u:ZMod p)^2 = (2*r)^2 := by
    dsimp [u]
    split
    · simp [a, ZMod.natCast_zmod_val]
    · rw [Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]
      simp [a, ZMod.natCast_zmod_val, neg_sq]
  rcases hu with ⟨hu₁,hu₂⟩ | ⟨hu₁,hu₂⟩
  · let t := u/2
    have ht : 2*t=u := by dsimp [t]; omega
    have ht0 : 0 < t := by omega
    have ht1 : t ≤ c := by omega
    have hx : (t:ZMod p)^2 = r^2 := by
      have he : (2:ZMod p)*(t:ZMod p) = u := by simpa using congrArg (fun x : ℕ => (x:ZMod p)) ht
      rw [← he, mul_pow, mul_pow, mul_right_inj' (pow_ne_zero _ h2')] at huZ
      exact huZ
    have hv : ∃ N : q44, N.width ≤ p ∧ N.count true = p ∧ N.count false = t*(p-3*t) := by
      by_cases he : t=c
      · let N := hubBead (c-1) (by omega)
        have hN := hubBead_counts (c-1) (by omega)
        refine ⟨N,by change (c-1)+2 ≤ p; omega, by rw [hN.1]; omega, ?_⟩
        rw [hN.2, he, show p-3*c=2 by omega]; omega
      · let N := q41 (t-1) 1 (c-t-1) (by decide)
        have hN := q57 (t-1) 1 (c-t-1) (by decide)
        refine ⟨N, by change (t-1)+1+(c-t-1)+2 ≤ p; omega, by rw [hN.1]; omega, ?_⟩
        rw [hN.2, show t-1+1=t by omega]
        congr 1; omega
    obtain ⟨N, hw, hN, hf⟩ := hv
    refine ⟨N,hw,hN,by rw [hf]; gcongr <;> omega, ?_⟩
    rw [hf, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, ZMod.natCast_self, zero_sub, hr, ← hx]
    push_cast; ring
  · let t := (c-u)/2
    have ht : u+2*t=c := by dsimp [t]; omega
    have ht1 : t < c := by omega
    have hv : ∃ N : q44, N.width ≤ p ∧ N.count true = p ∧ N.count false = 2*c+1+3*t*(c-t) := by
      by_cases he : t=0
      · let N := q41 0 (c-1) 0 (by omega)
        have hN := q57 0 (c-1) 0 (by omega)
        refine ⟨N,by change 0+(c-1)+0+2≤p; omega, ?_, ?_⟩
        · rw [hN.1]; omega
        · rw [hN.2,he]; omega
      · let N := q54 (t-1) (c-t-1)
        have hN := diamondBead_counts (t-1) (c-t-1)
        refine ⟨N, by change (t-1)+(c-t-1)+3 ≤ p; omega, by rw [hN.1]; omega, ?_⟩
        rw [hN.2, show t-1+1=t by omega, show c-t-1+1=c-t by omega,
          show t-1+(c-t-1)+2=c by omega, mul_assoc (3:ℕ)]
    obtain ⟨N,hw,hN,hf⟩ := hv
    refine ⟨N,hw,hN,?_,?_⟩
    · rw [hf]
      have hb : 3*t*(c-t) ≤ 3*c*c := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (Nat.sub_le ..)
      nlinarith [Nat.zero_le (c*c)]
    · have h' : (u:ZMod p) = (c:ZMod p)-2*(t:ZMod p) := by
        have hv : (u:ZMod p)+2*(t:ZMod p)=c := by simpa using congrArg (fun x : ℕ => (x:ZMod p)) ht
        linear_combination hv
      have h4 : (4 : ZMod p) ≠ 0 := by
        rw [show (4:ZMod p) = 2^2 by ring]
        exact pow_ne_zero _ h2'
      apply mul_left_cancel₀ h4
      rw [hf, hr, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht1.le]
      rw [h', mul_pow] at huZ
      push_cast
      linear_combination -3*huZ + ((c:ZMod p)+2)*hcz

end q0

open ArithmeticFunction.vonMangoldt Filter

private abbrev q47 (p : ℕ) := p.Prime ∧ (p : ZMod 12) = 5

private def q12 (x : ℝ) (p : ℕ) : ℝ :=
  if q47 p then Real.log p / (p : ℝ)^x else 0

set_option maxHeartbeats 3000000 in
private theorem mass_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (1 : ℝ) 2,
    Summable (q12 x) ∧
    |(∑' p, q12 x p) - 1/(4*(x-1))| ≤ C := by
  let a : ZMod 12 := 5
  have ha : IsUnit a := by decide
  let F (x : ℝ) := (LFunctionResidueClassAux a (x : ℂ)).re
  have hF : ContinuousOn F (Set.Icc 1 2) :=
    Complex.continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun _ _ => trivial) |>.comp Complex.continuous_ofReal.continuousOn
        (fun _ h => by simpa using h.1)
  obtain ⟨B,hB⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image hF.abs)
  let C₀ := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  refine ⟨|B| + C₀, add_nonneg (abs_nonneg _) (tsum_nonneg (by intro n; positivity [residueClass_nonneg a n])), ?_⟩
  intro x hx
  have hs : Summable (fun n : ℕ => residueClass a n / (n : ℝ)^x) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx.1))
  have he : (∑' n, residueClass a n / (n : ℝ)^x) = F x + 1/(4*(x-1)) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_ofNat, F]
    rw [← LFunctionResidueClassAux_real ha hx.1, eqOn_LFunctionResidueClassAux ha (by simpa using hx.1)]
    norm_num [show Nat.totient 12 = 4 by decide, LSeries, LSeries.term, div_div, mul_comm, one_div]
    apply tsum_congr; intro n; by_cases h : n = 0 <;> simp [h]
  let b (n : ℕ) := (if n.Prime then 0 else residueClass a n) / (n : ℝ)^x
  have hn (n) : 0 ≤ b n := by dsimp [b]; positivity [residueClass_nonneg a n]
  have h0 (n) : 0 ≤ q12 x n := by
    unfold q12
    split_ifs with h
    · positivity [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast h.1.one_lt.le)]
    · rfl
  have hadd (n : ℕ) : q12 x n + b n = residueClass a n / (n : ℝ)^x := by
    by_cases h : n.Prime <;> by_cases hh : (n : ZMod 12) = 5 <;>
      simp [q12,b,q47,h,hh,a,residueClass, ArithmeticFunction.vonMangoldt_apply_prime]
  have hp := Summable.of_nonneg_of_le h0 (fun n => by linarith [hadd n, hn n]) hs
  have hb (n : ℕ) : b n ≤ (if n.Prime then 0 else residueClass a n) / (n : ℝ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [b]
    · refine div_le_div_of_nonneg_left (by positivity [residueClass_nonneg a n]) (by exact_mod_cast hn) ?_
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
  have hsb := Summable.of_nonneg_of_le hn hb (summable_residueClass_non_primes_div a)
  have H := hsb.tsum_le_tsum hb (summable_residueClass_non_primes_div a)
  have eq : (∑' n : ℕ, (q12 x n + b n)) = ∑' n : ℕ, residueClass a n / (n:ℝ)^x := tsum_congr hadd
  rw [hp.tsum_add hsb,he] at eq
  have hF' := hB _ (Set.mem_image_of_mem _ (Set.mem_Icc_of_Ioc hx))
  have hB' := le_abs_self B
  have hnn : 0 ≤ ∑' n, b n := tsum_nonneg hn
  refine ⟨hp, abs_le.mpr ?_⟩
  rcases abs_le.mp hF' with ⟨h₁,h₂⟩
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
private theorem enough_primes : ∃ K A : ℕ, ∀ n : ℕ,
    n+1 ≤ ((Finset.range (A*(n+1)^K+1)).filter fun p => q47 p ∧ 5 < p).card := by
  classical
  obtain ⟨C,hC,h⟩ := mass_bounds
  let R : ℝ := Real.exp 2
  obtain ⟨K,hK⟩ := exists_nat_gt (100*(R+1))
  have hR : 0 < R := Real.exp_pos _
  have hK0 : (0:ℝ) < K := by linarith
  let B := K*K
  let S (n : ℕ) := (Finset.range (n^B+1)).filter (fun p => q47 p ∧ n^2 < p)
  have hmain : ∀ᶠ n : ℕ in atTop, n+1 ≤ (S n).card := by
    have H := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [H.eventually_ge_atTop (1+(R+2)*C), eventually_ge_atTop (B+B+6)] with n hn hn'
    let L := Real.log (n : ℝ)
    change 1 + (R+2)*C ≤ L at hn
    have hL : 1 ≤ L := by linarith [mul_nonneg (show 0 ≤ R+2 by positivity) hC]
    have hL' : 0 < L := by linarith
    let δ : ℝ := 1/(K*L)
    let ε : ℝ := 1/L
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hε : 0 < ε := by dsimp [ε]; positivity
    have heps : ε ≤ 1 := by dsimp [ε]; exact (div_le_one hL').2 hL
    have hK1 : (1:ℝ) ≤ K := by linarith
    have hδ' : δ ≤ ε := by
      dsimp [δ,ε]
      refine div_le_div_of_nonneg_left (by norm_num) hL' ?_
      simpa using mul_le_mul_of_nonneg_right hK1 hL'.le
    have h1 : 1+δ ∈ Set.Ioc (1:ℝ) 2 := ⟨by linarith, by linarith⟩
    have h2 : 1+ε ∈ Set.Ioc (1:ℝ) 2 := ⟨by linarith, by linarith⟩
    have h3 : 1+δ/2 ∈ Set.Ioc (1:ℝ) 2 := ⟨by linarith, by linarith⟩
    obtain ⟨hs₁,ha₁⟩ := h _ h1
    obtain ⟨hs₂,ha₂⟩ := h _ h2
    obtain ⟨hs₃,ha₃⟩ := h _ h3
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let F (x : ℝ) := ∑' p, q12 x p
    have exp_le : Real.exp (-(K:ℝ)/2) ≤ 2/(K:ℝ) := by
      rw [show -(K:ℝ)/2 = -((K:ℝ)/2) by ring, Real.exp_neg]
      have := Real.add_one_le_exp ((K:ℝ)/2)
      have h := div_le_div_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num) (by linarith : 0 < (K:ℝ)/2)
        (show (K:ℝ)/2 ≤ Real.exp ((K:ℝ)/2) by linarith)
      simpa [one_div, div_eq_mul_inv, mul_comm] using h
    let w : ℝ := (B:ℝ)*L/(n:ℝ)^2
    have factor (p : ℕ) (hp : (0:ℝ) < p) (x y : ℝ) :
        Real.exp (Real.log (p:ℝ)*(y-x)) * (Real.log (p:ℝ)/(p:ℝ)^y) = Real.log (p:ℝ)/(p:ℝ)^x := by
      rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp]
      simp only [div_eq_mul_inv, ← Real.exp_neg]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have hpw (p : ℕ) : q12 (1+δ) p ≤
        R * q12 (1+ε) p + (2/(K:ℝ)) * q12 (1+δ/2) p + (if p ∈ S n then w else 0) := by
      by_cases hg : q47 p
      · have hp : (0:ℝ) < p := by exact_mod_cast hg.1.pos
        have hpp : (1:ℝ) ≤ p := by exact_mod_cast hg.1.one_lt.le
        have hpl := Real.log_nonneg hpp
        have hA : 0 ≤ R * (Real.log (p:ℝ) / (p:ℝ)^(1+ε)) := by positivity
        have hB : 0 ≤ (2/(K:ℝ)) * (Real.log (p:ℝ) / (p:ℝ)^(1+δ/2)) := by positivity
        simp only [q12, if_pos hg]
        by_cases hsmall : p ≤ n^2
        · have hh : Real.log (p:ℝ) ≤ 2*L := by
            have := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr (by positivity : 0 < (n:ℝ)^2))
              (by exact_mod_cast hsmall)
            simpa [Real.log_pow,L] using this
          have hh' : Real.exp (Real.log (p:ℝ)*((1+ε)-(1+δ))) ≤ R := by
            apply Real.exp_le_exp.mpr
            have heq : ε*L = 1 := by dsimp [ε]; field_simp
            nlinarith [mul_le_mul_of_nonneg_left hh hε.le, mul_nonneg hδ.le hpl]
          have := mul_le_mul_of_nonneg_right hh' (div_nonneg hpl (by positivity : 0 ≤ (p:ℝ)^(1+ε)))
          rw [factor p hp] at this
          exact this.trans (by
            have hw : 0 ≤ w := by dsimp [w]; positivity
            split <;> linarith)
        by_cases hlarge : n^B < p
        · have hh : (B:ℝ)*L ≤ Real.log (p:ℝ) := by
            have := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (by positivity : 0 < (n:ℝ)^B)) (Set.mem_Ioi.mpr hp)
              (by exact_mod_cast hlarge.le)
            simpa [Real.log_pow,L] using this
          have hh' : Real.exp (Real.log (p:ℝ)*((1+δ/2)-(1+δ))) ≤ 2/(K:ℝ) := by
            apply le_trans (Real.exp_le_exp.mpr _) exp_le
            have hh₀ : δ*((B:ℝ)*L) = K := by dsimp [δ,B]; push_cast; field_simp
            nlinarith [mul_le_mul_of_nonneg_left hh hδ.le]
          have := mul_le_mul_of_nonneg_right hh' (div_nonneg hpl (by positivity : 0 ≤ (p:ℝ)^(1+δ/2)))
          rw [factor p hp] at this
          exact this.trans (by
            have hw : 0 ≤ w := by dsimp [w]; positivity
            split <;> linarith)
        have hm : p ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hg,by omega⟩
        rw [if_pos hm]
        have hlog : Real.log (p:ℝ) ≤ (B:ℝ)*L := by
          have := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr (by positivity : 0 < (n:ℝ)^B))
            (by exact_mod_cast not_lt.mp hlarge)
          simpa [Real.log_pow,L] using this
        have hpow : (n:ℝ)^2 ≤ (p:ℝ)^(1+δ) := by
          refine (show (n:ℝ)^2 ≤ p by exact_mod_cast (not_le.mp hsmall).le).trans ?_
          conv_lhs => rw [← Real.rpow_one (p:ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hpp (by linarith)
        exact (div_le_div₀ (by positivity) hlog (by positivity) hpow).trans (by linarith)
      · simp only [q12, if_neg hg, mul_zero, add_zero, zero_add]
        have hw : 0 ≤ w := by dsimp [w]; positivity
        split <;> positivity
    have hs₄ : Summable (fun p : ℕ => if p ∈ S n then w else 0) :=
      summable_of_ne_finset_zero (s := S n) (by simp +contextual)
    have hh := hs₁.tsum_le_tsum hpw (((hs₂.mul_left R).add (hs₃.mul_left _)).add hs₄)
    have eqw : (∑' p : ℕ, if p ∈ S n then w else 0) = ((S n).card:ℝ)*w := by
      rw [tsum_eq_sum (s := S n) (fun p hp => if_neg hp)]
      simp
    change (∑' p, q12 (1+δ) p) ≤
      ∑' p, ((R * q12 (1+ε) p + (2/(K:ℝ)) * q12 (1+δ/2) p) + (if p ∈ S n then w else 0)) at hh
    rw [Summable.tsum_add ((hs₂.mul_left R).add (hs₃.mul_left _)) hs₄,
      Summable.tsum_add (hs₂.mul_left R) (hs₃.mul_left _), tsum_mul_left, tsum_mul_left, eqw] at hh
    have e₁ : 1 / (4 * (1+δ-1)) = K*L/4 := by dsimp [δ]; field_simp; ring
    have e₂ : 1 / (4 * (1+ε-1)) = L/4 := by dsimp [ε]; field_simp; ring
    have e₃ : 1 / (4 * (1+δ/2-1)) = K*L/2 := by dsimp [δ]; field_simp; ring
    rw [e₁] at ha₁; rw [e₂] at ha₂; rw [e₃] at ha₃
    by_contra! hsmall
    have hsN : ((S n).card:ℝ) ≤ n := by exact_mod_cast (show (S n).card ≤ n by omega)
    have hw : (n:ℝ)*w ≤ L := by
      dsimp [w]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).2
      have hb : (B:ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hn0.le) hL'.le]
    have hew : ((S n).card:ℝ)*w ≤ L := (mul_le_mul_of_nonneg_right hsN (by dsimp [w]; positivity)).trans hw
    have h₁ := (abs_le.mp ha₁).1
    have h₂ := (abs_le.mp ha₂).2
    have h₃ := (abs_le.mp ha₃).2
    have hcK : 2/(K:ℝ) ≤ 1 := (div_le_one hK0).2 (by linarith)
    have he₃ : (2/(K:ℝ))*((K:ℝ)*L/2+C) ≤ L+C := by
      have hh := mul_le_mul_of_nonneg_right hcK hC
      have eq : 2/(K:ℝ)*((K:ℝ)*L/2) = L := by field_simp <;> ring
      rw [mul_add,eq]; linarith
    have he₂ := mul_le_mul_of_nonneg_left (show F (1+ε) ≤ L/4+C by dsimp [F]; linarith) hR.le
    have hhh := mul_le_mul_of_nonneg_left (show F (1+δ/2) ≤ K*L/2+C by dsimp [F]; linarith)
      (by positivity : 0 ≤ 2/(K:ℝ))
    dsimp [F] at he₂ hhh
    change 1 + (R+2)*C ≤ L at hn
    nlinarith [mul_lt_mul_of_pos_right hK hL']
  obtain ⟨T,hT⟩ := eventually_atTop.1 hmain
  refine ⟨B, (T+6)^B + 1, fun n => ?_⟩
  let m := max (T+6) n
  have hm := hT m (by dsimp [m]; omega)
  refine (le_trans (by dsimp [m]; omega) (hm.trans (Finset.card_le_card ?_)))
  intro p hp
  simp [S, Nat.lt_succ_iff] at hp ⊢
  have hm6 : 6 ≤ m := le_trans (by omega) (le_max_left ..)
  have hm2 : 6 ≤ m^2 := hm6.trans (by simpa [pow_two] using Nat.le_mul_of_pos_right m (by omega))
  refine ⟨hp.1.trans ?_, hp.2.1, (show 5 < p by have hh := hm2.trans_lt hp.2.2; omega)⟩
  have hm' : m ≤ (T+6)*(n+1) := max_le (Nat.le_mul_of_pos_right _ (by omega)) (by
    calc n ≤ n+1 := Nat.le_succ _
         _ ≤ (T+6)*(n+1) := by rw [mul_comm]; exact Nat.le_mul_of_pos_right _ (by omega))
  calc
    m^B ≤ ((T+6)*(n+1))^B := Nat.pow_le_pow_left hm' _
    _ ≤ ((T+6)^B+1)*(n+1)^B := by rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)

namespace q0

private theorem closed_at_size (N : q44) (k m : ℕ) (hm : Nat.card N.X+k+4 ≤ m) :
    ∃ G : SimpleGraph (Fin m), IsPlanar G ∧ spanningTreeCount G = (k+2)*N.count true+N.count false := by
  have h : Nat.card N.X+k+(m-(Nat.card N.X+k+4))+4 = m := by omega
  rw [← h]
  exact closeBead N k (m-(Nat.card N.X+k+4))

private theorem small (m i : ℕ) (hm : 2 ≤ m) (hmi : i+1 ≤ m) (hi : i ≠ 2) :
    ∃ G : SimpleGraph (Fin m), IsPlanar G ∧ spanningTreeCount G = i := by
  rcases i with _ | i
  · let G : SimpleGraph (Fin m) := ⊥
    have he : IsEmpty {H : SimpleGraph (Fin m) // H ≤ G ∧ H.IsTree} := ⟨fun ⟨H,hH,ht⟩ => by
      have he := (ht.connected.preconnected (⟨0,by omega⟩ : Fin m) ⟨1,by omega⟩).mono hH
      simpa [G, Fin.ext_iff] using he⟩
    refine ⟨G, Pages.planar ⟨Fin.val,Fin.val_injective,fun _ _ => false,by simp,?_⟩, Nat.card_eq_zero.mpr (Or.inl he)⟩
    simp [G]
  rcases i with _ | i
  · let W := q24 (m-2)
    let ψ : Bool ⊕ Fin (m-2) ≃ Fin m := Fintype.equivFinOfCardEq (by simp; omega)
    let D := (lineLayout (m-2)).q17 ψ
    have hW : Function.Injective (W.q17 ψ).q30 := q53 _ _ (q63 _)
    refine ⟨(W.q17 ψ).q2 Set.univ,D.planar hW,?_⟩
    rw [card_trees _ hW (fun i h => (D.forward i).ne (congrArg D.pos h)) (ψ left) (ψ right), q66]
    exact count_line _ true
  · have hi' : 3 ≤ i+2 := by omega
    obtain ⟨G,hG,hc⟩ := closed_at_size (q36 (i-1)) 0 m (by change Nat.card (Fin (i-1))+0+4 ≤ m; rw [Nat.card_fin]; omega)
    refine ⟨G,hG,?_⟩
    rw [hc,q60,q60]
    simp; omega

set_option maxHeartbeats 3000000 in
private theorem necklace {n B : ℕ} (p : Fin (n+1) → ℕ) (inj : Function.Injective p)
    (hp : ∀ i, q47 (p i) ∧ 5 < p i ∧ p i ≤ B)
    (a T m : ℕ) (hA : (n+1)*B+2 ≤ a)
    (hT : a*(∏ i, p i) ≤ T) (hT' : T ≤ a*B*(∏ i,p i))
    (hm : a*B+(n+1)*(B+1)+4 ≤ m) :
    ∃ G : SimpleGraph (Fin m), IsPlanar G ∧ spanningTreeCount G = T := by
  classical
  let P := ∏ i, p i
  let Q (i : Fin (n+1)) := ∏ j ∈ Finset.univ.erase i, p j
  have hPQ (i) : Q i * p i = P := Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  have hP : 0 < P := Finset.prod_pos fun i _ => (hp i).1.1.pos
  have hB : 0 < B := (hp 0).1.1.pos.trans_le (hp 0).2.2
  letI (i : Fin (n+1)) : Fact (Nat.Prime (p i)) := ⟨(hp i).1.1⟩
  have hQ (i) : (Q i : ZMod (p i)) ≠ 0 := by
    dsimp [Q]
    rw [Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact fun h => (Finset.mem_erase.mp hj).1 (inj (((hp j).1.1.dvd_iff_eq (hp i).1.1.ne_one).mp
      ((ZMod.natCast_eq_zero_iff (p j) (p i)).mp h)))
  have hq (i j) (h : i ≠ j) : (Q j : ZMod (p i)) = 0 := by
    dsimp [Q]
    rw [Nat.cast_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩) (ZMod.natCast_self _)
  have H (i : Fin (n+1)) := pBead ((hp i).1.1) (by
    have eq := (ZMod.natCast_eq_natCast_iff' (p i) 5 12).mp (hp i).1.2
    simpa using eq) (hp i).2.1 ((T : ZMod (p i))/(Q i : ZMod (p i)))
  choose N hw ht hf hz using H
  have hW (i) : (N i).width ≤ B := (hw i).trans (hp i).2.2
  let S := q52 N B hB hW
  have hc := seriesBead_counts N B hB hW
  have sc : S.count true = P := by rw [hc.1]; simp [ht, P]
  have sf : S.count false = ∑ i, Q i * (N i).count false := by
    rw [hc.2]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, decide_false]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have he := (Finset.mem_erase.mp hj).1.symm
    simp [he, ht]
  have sb : S.count false ≤ P*((n+1)*B) := by
    rw [sf]
    calc
      _ ≤ ∑ i : Fin (n+1), P*B := Finset.sum_le_sum fun i _ => calc
        _ ≤ Q i * (p i*p i) := Nat.mul_le_mul_left _ (hf i)
        _ = P*p i := by rw [← Nat.mul_assoc,hPQ]
        _ ≤ P*B := Nat.mul_le_mul_left _ (hp i).2.2
      _ = _ := by simp; ring
  have hb : S.count false ≤ T := sb.trans ((Nat.mul_le_mul_left P (by omega : (n+1)*B ≤ a)).trans (by simpa [P,mul_comm] using hT))
  have hdiv (i : Fin (n+1)) : p i ∣ T-S.count false := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hb, sub_eq_zero, sf, Nat.cast_sum]
    symm
    rw [Finset.sum_eq_single i]
    · rw [Nat.cast_mul, hz, mul_div_cancel₀ _ (hQ i)]
    · intro j hj hji
      rw [Nat.cast_mul,hq i j hji.symm,zero_mul]
    · simp
  have hd' (t : Finset (Fin (n+1))) : (∏ i ∈ t, p i) ∣ T-S.count false := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.prod_insert hi]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hdiv i) ih
      exact Nat.coprime_prod_right_iff.mpr fun j hj =>
        (Nat.coprime_primes (hp i).1.1 (hp j).1.1).2 (inj.ne (fun h => hi (h ▸ hj)))
  have hd : P ∣ T-S.count false := hd' Finset.univ
  obtain ⟨k,hk⟩ := hd
  have hk0 : 2 ≤ k := by
    have hv : P*((n+1)*B)+P*2 ≤ T := by
      calc
        _ = P*((n+1)*B+2) := by ring
        _ ≤ a*P := by rw [mul_comm a]; gcongr
        _ ≤ T := hT
    have he : T = P*k + S.count false := (Nat.sub_eq_iff_eq_add hb).mp hk
    have hle : P*2 ≤ P*k := by omega
    exact Nat.le_of_mul_le_mul_left hle hP
  have hk1 : k ≤ a*B := by
    apply Nat.le_of_mul_le_mul_left _ hP
    calc
      P*k = T-S.count false := hk.symm
      _ ≤ T := Nat.sub_le ..
      _ ≤ P*(a*B) := by simpa [mul_comm P] using hT'
  have hv : Nat.card S.X ≤ (n+1)*(B+1) := by
    rw [seriesBead_card]
    have hN (i) : Nat.card (N i).X ≤ B := Nat.card_le_card_of_injective
      (fun x => (⟨(N i).drawing.pos (.inr x), ((N i).bound x).2.trans_le (hW i)⟩ : Fin B))
      (fun _ _ h => Sum.inr.inj ((N i).drawing.inj (congrArg Fin.val h))) |>.trans_eq (Nat.card_fin B)
    have he : (∑ i, Nat.card (N i).X) ≤ (n+1)*B := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hN i)
    rw [Nat.mul_add, mul_one]; omega
  obtain ⟨G,hG,hcG⟩ := closed_at_size S (k-2) m (by omega)
  refine ⟨G,hG,?_⟩
  rw [hcG, sc, Nat.sub_add_cancel hk0, mul_comm, ← hk]
  omega

set_option maxHeartbeats 3000000 in
private theorem realize {n B : ℕ} (s : Finset ℕ) (hn : n+1 ≤ s.card)
    (hs : ∀ p ∈ s, q47 p ∧ 5 < p ∧ p ≤ B) (i : ℕ) (hi : i < 2^n) (hi2 : i ≠ 2) :
    let a := (n+1)*B+2
    ∃ G : SimpleGraph (Fin (a*B+(n+1)*(B+1)+4)), IsPlanar G ∧ spanningTreeCount G = i := by
  classical
  let a := (n+1)*B+2
  let m := a*B+(n+1)*(B+1)+4
  change ∃ G : SimpleGraph (Fin m), IsPlanar G ∧ spanningTreeCount G = i
  by_cases hsmall : i ≤ a*B
  · exact small m i (by dsimp [m]; omega) (by dsimp [m]; omega) hi2
  have ha : a ≤ i := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hB : 1 ≤ B := by have := (hs p hp).2.1.trans_le (hs p hp).2.2; omega
    exact (by simpa using Nat.mul_le_mul_left a hB : a ≤ a*B).trans (not_le.mp hsmall).le
  let P (t : Finset ℕ) := ∏ x ∈ t, x
  let F := s.powerset.filter fun t => a*P t ≤ i
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image F P ⟨∅,by simp [F,P,ha]⟩
  have htS : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have htI : a*P t ≤ i := (Finset.mem_filter.mp ht).2
  have hcard : t.card ≤ n := by
    by_contra! h
    have hprod : 2^t.card ≤ P t := by simpa [P] using Finset.prod_le_prod' (s := t) (fun p hp => (hs p (htS hp)).1.1.two_le)
    have hapos : 1 ≤ a := by dsimp [a]; omega
    have hh : P t ≤ a*P t := by simpa using Nat.mul_le_mul_right (P t) hapos
    exact (hi.trans_le ((Nat.pow_le_pow_right (by decide) h.le).trans (hprod.trans (hh.trans htI)))).false
  have hex : ∃ q ∈ s, q ∉ t := by
    by_contra! h
    have ht' := Finset.card_le_card h
    omega
  obtain ⟨q,hq,hqt⟩ := hex
  have extend (q : ℕ) (hq : q ∈ s) (hqt : q ∉ t) : i < a*(q*P t) := by
    by_contra! hh
    have hh' : P (insert q t) ≤ P t := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hq htS), by simpa [P,hqt] using hh⟩)
    have hpos : 0 < P t := Finset.prod_pos fun p hp => (hs p (htS hp)).1.1.pos
    rw [show P (insert q t) = q*P t by simp [P,hqt]] at hh'
    nlinarith [(hs q hq).1.1.two_le]
  have hT' : i ≤ a*B*P t := (extend q hq hqt).le.trans (by rw [Nat.mul_assoc]; gcongr; exact (hs q hq).2.2)
  have ht0 : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hT'
    exact hsmall (by simpa [P] using hT')
  let r := t.card-1
  let e : Fin (r+1) ≃ ↥t := (Finset.equivFinOfCardEq (by have := Finset.card_pos.mpr ht0; dsimp [r]; omega)).symm
  let p (i : Fin (r+1)) := (e i).val
  have pP : ∏ i,p i = P t := by
    change (∏ i,p i) = ∏ x ∈ t, x
    conv_rhs => rw [← Finset.prod_coe_sort]
    exact Fintype.prod_equiv e p (fun x : ↥t => x.val) fun i => rfl
  exact necklace p (fun _ _ h => e.injective (Subtype.ext h)) (fun j => hs (p j) (htS (e j).2)) a i m
    (Nat.add_le_add_right (Nat.mul_le_mul_right B (by dsimp [r]; omega)) _)
    (pP.symm ▸ htI) (pP.symm ▸ hT') (by dsimp [m]; gcongr; dsimp [r]; omega)

end q0

end
end OMA.Mo474763

open OMA.Mo474763 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_474763.main := by
  classical
  obtain ⟨K,A,h⟩ := enough_primes
  let q := 2*K+1
  let D := 10*(A+1)^2
  refine ⟨D*2^q,q,fun n => ?_⟩
  let B := A*(n+1)^K
  let a := (n+1)*B+2
  let m := a*B+(n+1)*(B+1)+4
  have hw : B+1 ≤ (A+1)*(n+1)^K := by
    rw [Nat.add_mul, one_mul]
    have hp : 0 < (n+1)^K := by positivity
    dsimp [B]; omega
  have hm : m ≤ D*(n+1)^q := by
    calc
      m ≤ 10*(n+1)*(B+1)^2 := by
        dsimp [m,a]
        nlinarith [Nat.zero_le (n*B*B), Nat.zero_le (B*B), Nat.zero_le (n*B)]
      _ ≤ 10*(n+1)*((A+1)*(n+1)^K)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
      _ = D*(n+1)^q := by
        have e : q = K*2+1 := by dsimp [q]; omega
        rw [mul_pow, ← pow_mul, e, pow_succ]
        dsimp [D]; ring
  refine ⟨m, hm.trans ?_, fun i hi hi2 => ?_⟩
  · cases n with
    | zero => simp; exact Nat.le_mul_of_pos_right _ (by positivity)
    | succ n =>
      have hn : n+1+1 ≤ 2*(n+1) := by omega
      calc
        D*(n+1+1)^q ≤ D*(2*(n+1))^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
        _ = (D*2^q)*(n+1)^q := by rw [Nat.mul_pow]; dsimp [D]; ring
        _ ≤ _ := Nat.le_add_right _ _
  · apply q0.realize ((Finset.range (B+1)).filter fun p => q47 p ∧ 5 < p) (h n) _ i hi hi2
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
    exact ⟨h₂.1,h₂.2,Nat.le_of_lt_succ (Finset.mem_range.mp h₁)⟩
