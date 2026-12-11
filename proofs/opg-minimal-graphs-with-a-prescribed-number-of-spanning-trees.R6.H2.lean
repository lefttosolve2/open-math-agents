import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R6

-- Problem: opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R6.H2
-- Credit: @zhongyuhaole

namespace OMA.R6H2Proof

open SimpleGraph OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

section VertexSplit

variable {k : ℕ} (H : SimpleGraph (Fin k)) (w : Fin k) (p : Fin k → Bool)

private def splitRel (a b : Fin (k + 1)) : Prop :=
  if ha : a.val < k then
    if hb : b.val < k then
      H.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ ∧
        (⟨a.val, ha⟩ ≠ w ∨ p ⟨b.val, hb⟩ = true) ∧
        (⟨b.val, hb⟩ ≠ w ∨ p ⟨a.val, ha⟩ = true)
    else H.Adj ⟨a.val, ha⟩ w ∧ p ⟨a.val, ha⟩ = false
  else if hb : b.val < k then H.Adj ⟨b.val, hb⟩ w ∧ p ⟨b.val, hb⟩ = false
  else False

private def splitG : SimpleGraph (Fin (k + 1)) := SimpleGraph.fromRel (splitRel H w p)

private def uV : Fin (k + 1) := ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩
private def vV : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩

private def proj (x : Fin (k + 1)) : Fin k :=
  if hx : x.val < k then ⟨x.val, hx⟩ else w

private lemma splitRel_symm {a b : Fin (k + 1)} (h : splitRel H w p a b) :
    splitRel H w p b a := by
  dsimp [splitRel] at h ⊢
  by_cases ha : a.val < k <;> by_cases hb : b.val < k <;> simp only [ha, hb, ↓reduceDIte] at h ⊢
  · exact ⟨h.1.symm, h.2.2, h.2.1⟩
  · exact h
  · exact h

private lemma splitRel_irrefl (a : Fin (k + 1)) : ¬ splitRel H w p a a := by
  dsimp [splitRel]
  split_ifs with ha
  · intro h
    exact H.loopless.irrefl ⟨a.val, ha⟩ h.1
  · exact id

private lemma splitG_adj_iff (a b : Fin (k + 1)) :
    (splitG H w p).Adj a b ↔ splitRel H w p a b := by
  simp only [splitG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact splitRel_symm H w p h
  · intro h
    refine ⟨fun heq => splitRel_irrefl H w p a (heq ▸ h), Or.inl h⟩

private lemma uV_ne_vV : uV w ≠ vV (k := k) := by
  intro h
  have hv : w.val = k := congrArg Fin.val h
  omega

private lemma splitG_not_adj_uv : ¬ (splitG H w p).Adj (uV w) (vV (k := k)) := by
  rw [splitG_adj_iff]
  dsimp [splitRel, uV, vV]
  simp [w.isLt, H.loopless.irrefl w]

private lemma proj_uV : proj w (uV w) = w := by
  dsimp [proj, uV]
  simp [w.isLt]

private lemma proj_vV : proj w (vV (k := k)) = w := by
  dsimp [proj, vV]
  simp

private lemma proj_cast (x : Fin k) : proj w ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = x := by
  dsimp [proj]
  simp [x.isLt]

private lemma proj_eq_w_iff (x : Fin (k + 1)) : proj w x = w ↔ x = uV w ∨ x = vV (k := k) := by
  dsimp [proj]
  split_ifs with hx
  · constructor
    · intro h
      left
      exact Fin.ext (show x.val = (uV w).val by simpa [uV] using congrArg Fin.val h)
    · rintro (rfl | rfl)
      · rfl
      · exact absurd hx (Nat.lt_irrefl k)
  · constructor
    · intro _
      right
      exact Fin.ext (by dsimp [vV]; omega)
    · intro _; rfl

private lemma eq_of_proj_eq_of_ne_w {a b : Fin (k + 1)} (h : proj w a = proj w b)
    (hne : proj w a ≠ w) : a = b := by
  have ha : a.val < k := by
    by_contra hna
    have hpa : proj w a = w := by dsimp [proj]; rw [dif_neg hna]
    exact hne hpa
  have hb : b.val < k := by
    by_contra hnb
    have hpb : proj w b = w := by dsimp [proj]; rw [dif_neg hnb]
    exact hne (h.trans hpb)
  have hval : a.val = b.val := by
    have h' := congrArg Fin.val h
    dsimp [proj] at h'
    rw [dif_pos ha, dif_pos hb] at h'
    exact h'
  exact Fin.ext hval

private lemma splitG_adj_proj {a b : Fin (k + 1)} (hab : (splitG H w p).Adj a b) :
    H.Adj (proj w a) (proj w b) := by
  rw [splitG_adj_iff] at hab
  dsimp [splitRel] at hab
  dsimp [proj]
  split_ifs at hab ⊢ with ha hb hb'
  · exact hab.1
  · exact hab.1
  · exact hab.1.symm

private lemma splitG_adj_p_of_uV {b : Fin (k + 1)} (hab : (splitG H w p).Adj (uV w) b) :
    p (proj w b) = true := by
  rw [splitG_adj_iff] at hab
  dsimp [splitRel, uV] at hab
  rw [if_pos w.isLt] at hab
  by_cases hb : b.val < k
  · rw [dif_pos hb] at hab
    have hp : p ⟨b.val, hb⟩ = true := by
      rcases hab.2.1 with hne | hp
      · exact absurd rfl hne
      · exact hp
    dsimp [proj]
    rw [dif_pos hb]
    exact hp
  · rw [dif_neg hb] at hab
    exact absurd hab.1 (H.loopless.irrefl w)

private lemma splitG_adj_p_of_vV {b : Fin (k + 1)} (hab : (splitG H w p).Adj (vV (k := k)) b) :
    p (proj w b) = false := by
  rw [splitG_adj_iff] at hab
  dsimp [splitRel, vV] at hab
  rw [dif_neg (Nat.lt_irrefl k)] at hab
  by_cases hb : b.val < k
  · rw [dif_pos hb] at hab
    dsimp [proj]
    rw [dif_pos hb]
    exact hab.2
  · rw [dif_neg hb] at hab
    exact hab.elim

private lemma phi_mem_edgeSet {e : Sym2 (Fin (k + 1))} (he : e ∈ (splitG H w p).edgeSet) :
    Sym2.map (proj w) e ∈ H.edgeSet := by
  induction e using Sym2.ind with
  | _ a b =>
    exact splitG_adj_proj H w p he

private lemma phi_injOn : Set.InjOn (Sym2.map (proj w)) (splitG H w p).edgeSet := by
  intro e₁ he₁ e₂ he₂ heq
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have hab1 : (splitG H w p).Adj a₁ b₁ := he₁
      have hab2 : (splitG H w p).Adj a₂ b₂ := he₂
      have hpair : ∀ x₁ y₁ x₂ y₂ : Fin (k + 1),
          (splitG H w p).Adj x₁ y₁ → (splitG H w p).Adj x₂ y₂ →
          proj w x₁ = proj w x₂ → proj w y₁ = proj w y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
        intro x₁ y₁ x₂ y₂ h1 h2 hx hy
        have hadjH : H.Adj (proj w x₁) (proj w y₁) := splitG_adj_proj H w p h1
        have hxy_ne : proj w x₁ ≠ proj w y₁ := hadjH.ne
        by_cases hxw : proj w x₁ = w
        · have hyw : proj w y₁ ≠ w := fun h => hxy_ne (hxw.trans h.symm)
          have hy_eq : y₁ = y₂ := eq_of_proj_eq_of_ne_w w hy hyw
          subst hy_eq
          have hx1 : x₁ = uV w ∨ x₁ = vV (k := k) := (proj_eq_w_iff w x₁).mp hxw
          have hx2 : x₂ = uV w ∨ x₂ = vV (k := k) := (proj_eq_w_iff w x₂).mp (hx.symm.trans hxw)
          rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
          · exact ⟨rfl, rfl⟩
          · have hpt := splitG_adj_p_of_uV H w p h1
            have hpf := splitG_adj_p_of_vV H w p h2
            rw [hpt] at hpf; cases hpf
          · have hpf := splitG_adj_p_of_vV H w p h1
            have hpt := splitG_adj_p_of_uV H w p h2
            rw [hpt] at hpf; cases hpf
          · exact ⟨rfl, rfl⟩
        · have hx_eq : x₁ = x₂ := eq_of_proj_eq_of_ne_w w hx hxw
          subst hx_eq
          by_cases hyw : proj w y₁ = w
          · have hy1 : y₁ = uV w ∨ y₁ = vV (k := k) := (proj_eq_w_iff w y₁).mp hyw
            have hy2 : y₂ = uV w ∨ y₂ = vV (k := k) := (proj_eq_w_iff w y₂).mp (hy.symm.trans hyw)
            rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl
            · exact ⟨rfl, rfl⟩
            · have hpt := splitG_adj_p_of_uV H w p h1.symm
              have hpf := splitG_adj_p_of_vV H w p h2.symm
              rw [hpt] at hpf; cases hpf
            · have hpf := splitG_adj_p_of_vV H w p h1.symm
              have hpt := splitG_adj_p_of_uV H w p h2.symm
              rw [hpt] at hpf; cases hpf
            · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, eq_of_proj_eq_of_ne_w w hy hyw⟩
      simp only [Sym2.map_pair_eq, Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨rfl, rfl⟩ := hpair a₁ b₁ a₂ b₂ hab1 hab2 ha hb
        rfl
      · obtain ⟨rfl, rfl⟩ := hpair a₁ b₁ b₂ a₂ hab1 hab2.symm ha hb
        exact Sym2.eq_swap

private lemma phi_surjOn : Set.SurjOn (Sym2.map (proj w)) (splitG H w p).edgeSet H.edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : H.Adj x y := he
    by_cases hxw : x = w
    · rcases hxw with rfl
      have hyw : y ≠ x := hxy.ne.symm
      cases hpy : p y
      · refine ⟨s(vV (k := k), ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩), ?_, ?_⟩
        · show (splitG H x p).Adj (vV (k := k)) ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
          rw [splitG_adj_iff]
          dsimp [splitRel, vV]
          simp [y.isLt, hxy.symm, hpy]
        · simp [proj_vV, proj_cast]
      · refine ⟨s(uV x, ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩), ?_, ?_⟩
        · show (splitG H x p).Adj (uV x) ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
          rw [splitG_adj_iff]
          dsimp [splitRel, uV]
          simp [x.isLt, y.isLt, hxy, hpy, hyw]
        · simp [proj_uV, proj_cast]
    · by_cases hyw : y = w
      · rcases hyw with rfl
        cases hpx : p x
        · refine ⟨s(⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, vV (k := k)), ?_, ?_⟩
          · show (splitG H y p).Adj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ (vV (k := k))
            rw [splitG_adj_iff]
            dsimp [splitRel, vV]
            simp [x.isLt, hxy, hpx]
          · simp [proj_vV, proj_cast]
        · refine ⟨s(⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, uV y), ?_, ?_⟩
          · show (splitG H y p).Adj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ (uV y)
            rw [splitG_adj_iff]
            dsimp [splitRel, uV]
            simp [x.isLt, y.isLt, hxy, hxw, hpx]
          · simp [proj_uV, proj_cast]
      · refine ⟨s(⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩), ?_, ?_⟩
        · show (splitG H w p).Adj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
          rw [splitG_adj_iff]
          dsimp [splitRel]
          simp [x.isLt, y.isLt, hxy, hxw, hyw]
        · simp [proj_cast]

private lemma walk_map_reachable {V W : Type*} {G : SimpleGraph V} {M : SimpleGraph W}
    (f : V → W) (hf : ∀ a b : V, G.Adj a b → f a = f b ∨ M.Adj (f a) (f b))
    {x y : V} (wk : G.Walk x y) : M.Reachable (f x) (f y) := by
  induction wk with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hf a b hab with heq | hadj
    · rw [heq]; exact ih
    · exact hadj.reachable.trans ih

private lemma fiber_reachable {F : Set (Sym2 (Fin (k + 1)))} {a b : Fin (k + 1)}
    (h : proj w a = proj w b) :
    (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).Reachable a b := by
  by_cases hne : proj w a = w
  · have ha := (proj_eq_w_iff w a).mp hne
    have hb := (proj_eq_w_iff w b).mp (h.symm.trans hne)
    have huv_adj : (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).Adj (uV w) (vV (k := k)) := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Set.mem_insert _ _, uV_ne_vV w⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact huv_adj.reachable
    · exact huv_adj.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  · rw [eq_of_proj_eq_of_ne_w w h hne]

private lemma connected_iff_of_subset {F : Set (Sym2 (Fin (k + 1)))}
    (hF : F ⊆ (splitG H w p).edgeSet) :
    (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).Connected ↔
    (SimpleGraph.fromEdgeSet (Sym2.map (proj w) '' F)).Connected := by
  constructor
  · intro hconn
    haveI : Nonempty (Fin k) := ⟨w⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨wk⟩ := hconn ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
    have hr := walk_map_reachable (M := SimpleGraph.fromEdgeSet (Sym2.map (proj w) '' F))
      (proj w) (fun a b hab => by
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      rcases hab.1 with heq | hmem
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (by rw [proj_uV, proj_vV])
        · exact Or.inl (by rw [proj_vV, proj_uV])
      · right
        rw [SimpleGraph.fromEdgeSet_adj]
        have habG : (splitG H w p).Adj a b := hF hmem
        exact ⟨⟨s(a, b), hmem, rfl⟩, (splitG_adj_proj H w p habG).ne⟩) wk
    simpa [proj_cast] using hr
  · intro hconn
    haveI : Nonempty (Fin (k + 1)) := ⟨vV⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨wk⟩ := hconn (proj w a) (proj w b)
    have hlift : ∀ {x y : Fin k},
        (SimpleGraph.fromEdgeSet (Sym2.map (proj w) '' F)).Walk x y →
        ∀ a' b' : Fin (k + 1), proj w a' = x → proj w b' = y →
          (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).Reachable a' b' := by
      intro x y wk'
      induction wk' with
      | nil =>
        intro a' b' ha' hb'
        exact fiber_reachable w (ha'.trans hb'.symm)
      | @cons x y z hxy _ ih =>
        intro a' b' ha' hb'
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        obtain ⟨e, heF, he_eq⟩ := hxy.1
        induction e using Sym2.ind with
        | _ c d =>
          have hcd_adj : (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).Adj c d := by
            rw [SimpleGraph.fromEdgeSet_adj]
            have hcdG : (splitG H w p).Adj c d := hF heF
            exact ⟨Set.mem_insert_of_mem _ heF, hcdG.ne⟩
          simp only [Sym2.map_pair_eq, Sym2.eq_iff] at he_eq
          rcases he_eq with ⟨hc, hd⟩ | ⟨hc, hd⟩
          · exact (fiber_reachable w (ha'.trans hc.symm)).trans
              (hcd_adj.reachable.trans (ih d b' hd hb'))
          · exact (fiber_reachable w (ha'.trans hd.symm)).trans
              (hcd_adj.symm.reachable.trans (ih c b' hc hb'))
    exact hlift wk a b rfl rfl

private lemma isTree_iff_of_subset {F : Set (Sym2 (Fin (k + 1)))}
    (hF : F ⊆ (splitG H w p).edgeSet) :
    (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).IsTree ↔
    (SimpleGraph.fromEdgeSet (Sym2.map (proj w) '' F)).IsTree := by
  classical
  haveI : Nonempty (Fin k) := ⟨w⟩
  haveI : Nonempty (Fin (k + 1)) := ⟨vV⟩
  rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.isTree_iff_connected_and_card]
  have hnot_mem : s(uV w, vV (k := k)) ∉ F := fun hc => splitG_not_adj_uv H w p (hF hc)
  have hedge1 : (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).edgeSet =
      insert s(uV w, vV (k := k)) F := by
    ext e
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rcases h with rfl | hmem
    · simp [uV_ne_vV w]
    · exact (splitG H w p).not_isDiag_of_mem_edgeSet (hF hmem)
  have hedge2 : (SimpleGraph.fromEdgeSet (Sym2.map (proj w) '' F)).edgeSet =
      Sym2.map (proj w) '' F := by
    ext e
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨e', he', rfl⟩ := h
    exact H.not_isDiag_of_mem_edgeSet (phi_mem_edgeSet H w p (hF he'))
  have hcard1 : Nat.card (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).edgeSet =
      F.ncard + 1 := by
    rw [hedge1, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot_mem (Set.toFinite F)]
  have hcard2 : Nat.card (SimpleGraph.fromEdgeSet (Sym2.map (proj w) '' F)).edgeSet =
      F.ncard := by
    rw [hedge2, Nat.card_coe_set_eq]
    exact Set.InjOn.ncard_image ((phi_injOn H w p).mono hF)
  have hcard_eq1 :
      Nat.card (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).edgeSet + 1 =
        Nat.card (Fin (k + 1)) ↔
      F.ncard + 1 = k := by
    rw [hcard1, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hcard_eq2 :
      Nat.card (SimpleGraph.fromEdgeSet (Sym2.map (proj w) '' F)).edgeSet + 1 =
        Nat.card (Fin k) ↔
      F.ncard + 1 = k := by
    rw [hcard2, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [connected_iff_of_subset H w p hF, hcard_eq1, hcard_eq2]

private lemma twoForests_eq_numSpanningTrees :
    {F : Set (Sym2 (Fin (k + 1))) | F ⊆ (splitG H w p).edgeSet ∧ s(uV w, vV (k := k)) ∉ F ∧
      (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).IsTree}.ncard =
    numSpanningTrees H := by
  classical
  unfold numSpanningTrees
  let S₁ : Set (Set (Sym2 (Fin (k + 1)))) :=
    {F | F ⊆ (splitG H w p).edgeSet ∧ s(uV w, vV (k := k)) ∉ F ∧
      (SimpleGraph.fromEdgeSet (insert s(uV w, vV (k := k)) F)).IsTree}
  let S₂ : Set (Set (Sym2 (Fin k))) :=
    {T | T ⊆ H.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  show S₁.ncard = S₂.ncard
  let f : Set (Sym2 (Fin (k + 1))) → Set (Sym2 (Fin k)) := fun F => Sym2.map (proj w) '' F
  have hf_img : f '' S₁ = S₂ := by
    ext T
    constructor
    · rintro ⟨F, ⟨hF, _, hTr⟩, rfl⟩
      refine ⟨?_, (isTree_iff_of_subset H w p hF).mp hTr⟩
      rintro _ ⟨e, he, rfl⟩
      exact phi_mem_edgeSet H w p (hF he)
    · rintro ⟨hT, hTr⟩
      let F : Set (Sym2 (Fin (k + 1))) := {e ∈ (splitG H w p).edgeSet | Sym2.map (proj w) e ∈ T}
      have hF_sub : F ⊆ (splitG H w p).edgeSet := fun _ he => he.1
      have hF_img : f F = T := by
        ext e
        constructor
        · rintro ⟨e', he', rfl⟩; exact he'.2
        · intro he
          obtain ⟨e', he'G, he'eq⟩ := phi_surjOn H w p (hT he)
          exact ⟨e', ⟨he'G, he'eq.symm ▸ he⟩, he'eq⟩
      refine ⟨F, ⟨hF_sub, fun hc => splitG_not_adj_uv H w p (hF_sub hc), ?_⟩, hF_img⟩
      rw [isTree_iff_of_subset H w p hF_sub]
      change (SimpleGraph.fromEdgeSet (f F)).IsTree
      rw [hF_img]
      exact hTr
  have hf_inj : Set.InjOn f S₁ := by
    intro F₁ hF₁ F₂ hF₂ heq
    ext e
    constructor
    · intro he1
      have hmem : Sym2.map (proj w) e ∈ f F₂ := heq ▸ ⟨e, he1, rfl⟩
      obtain ⟨e₂, he2, he2eq⟩ := hmem
      have : e₂ = e := phi_injOn H w p (hF₂.1 he2) (hF₁.1 he1) he2eq
      exact this ▸ he2
    · intro he2
      have hmem : Sym2.map (proj w) e ∈ f F₁ := heq.symm ▸ ⟨e, he2, rfl⟩
      obtain ⟨e₁, he1, he1eq⟩ := hmem
      have : e₁ = e := phi_injOn H w p (hF₁.1 he1) (hF₂.1 he2) he1eq
      exact this ▸ he1
  rw [← hf_img, Set.InjOn.ncard_image hf_inj]

end VertexSplit

end OMA.R6H2Proof

theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R6.H2 := by
  intro k H w p
  exact ⟨OMA.R6H2Proof.uV_ne_vV w, OMA.R6H2Proof.splitG_not_adj_uv H w p,
    OMA.R6H2Proof.twoForests_eq_numSpanningTrees H w p⟩
