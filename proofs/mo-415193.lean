import OMAStatements.S_mo_415193

namespace OMA.S_mo_415193.Aux

open SimpleGraph

variable {W : Type*} {K : SimpleGraph W}

theorem pu (hK : K.IsAcyclic) {u v : W} (p q : K.Path u v) : p = q :=
  (hK.subsingleton_path u v).elim p q

theorem path_len (hK : K.IsAcyclic) {u v : W} (p : K.Walk u v) (hp : p.IsPath) :
    p.length = K.dist u v := by
  obtain ⟨q, hq, hql⟩ := Reachable.exists_path_of_dist (⟨p⟩ : K.Reachable u v)
  have := pu hK ⟨p, hp⟩ ⟨q, hq⟩
  simp only [Subtype.mk.injEq] at this
  subst this; exact hql

theorem adj_dist (hK : K.IsAcyclic) {r a b : W} (hr : K.Reachable r a) (h : K.Adj a b) :
    K.dist r b = K.dist r a + 1 ∨ K.dist r a = K.dist r b + 1 := by
  have hrb : K.Reachable r b := hr.trans h.reachable
  obtain ⟨p, hp, hpl⟩ := hr.exists_path_of_dist
  obtain ⟨q, hq, hql⟩ := hrb.exists_path_of_dist
  by_cases ha : a ∈ q.support
  · have := hK.path_concat hp hq h ha
    left; rw [← hql, ← hpl, this, Walk.length_concat]
  by_cases hb : b ∈ p.support
  · have := hK.path_concat hq hp h.symm hb
    right; rw [← hql, ← hpl, this, Walk.length_concat]
  exfalso
  have hpc : (p.concat h).IsPath := hp.concat hb h
  have := pu hK ⟨p.concat h, hpc⟩ ⟨q, hq⟩
  simp only [Subtype.mk.injEq] at this
  apply ha; rw [← this]; simp

theorem parent_unique (hK : K.IsAcyclic) {r a b c : W} (hra : K.Reachable r a)
    (hrc : K.Reachable r c) (hab : K.Adj a b) (hcb : K.Adj c b)
    (h1 : K.dist r a + 1 = K.dist r b) (h2 : K.dist r c + 1 = K.dist r b) : a = c := by
  obtain ⟨p, hp, hpl⟩ := hra.exists_path_of_dist
  obtain ⟨q, hq, hql⟩ := hrc.exists_path_of_dist
  have e1 : (p.concat hab).IsPath := Walk.isPath_of_length_eq_dist _ (by simp [hpl, h1])
  have e2 : (q.concat hcb).IsPath := Walk.isPath_of_length_eq_dist _ (by simp [hql, h2])
  have := pu hK ⟨_, e1⟩ ⟨_, e2⟩
  simp only [Subtype.mk.injEq] at this
  obtain ⟨hv, _⟩ := Walk.concat_inj this
  exact hv

theorem child_dist (hK : K.IsAcyclic) {r a b c : W} (hra : K.Reachable r a)
    (hab : K.Adj a b) (hbc : K.Adj b c) (hca : c ≠ a)
    (h1 : K.dist r a + 1 = K.dist r b) : K.dist r c = K.dist r b + 1 := by
  have hrb := hra.trans hab.reachable
  rcases adj_dist hK hrb hbc with h | h
  · exact h
  · exact absurd (parent_unique hK (hrb.trans hbc.reachable) hra hbc.symm hab h.symm h1) hca

theorem no_triangle (hK : K.IsAcyclic) {a b c : W} (hab : K.Adj a b) (hbc : K.Adj b c)
    (hca : K.Adj c a) : False := by
  have h1 : K.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
  have h2 : K.dist a c = 1 := dist_eq_one_iff_adj.mpr hca.symm
  rcases adj_dist hK hab.reachable hbc with h | h <;> omega

theorem no_square (hK : K.IsAcyclic) {a b c d : W} (hab : K.Adj a b) (hbc : K.Adj b c)
    (hcd : K.Adj c d) (hda : K.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have h1 : K.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
  have h2 : K.dist a d = 1 := dist_eq_one_iff_adj.mpr hda.symm
  have h0 : K.dist a a = 0 := dist_self
  have hc : K.dist a c = K.dist a b + 1 :=
    child_dist hK (Reachable.refl a) hab hbc (Ne.symm hac) (by omega)
  exact hbd (parent_unique hK hab.reachable hda.symm.reachable hbc hcd.symm (by omega) (by omega))


theorem three_nbrs {v : W} [Finite W] (h : 2 < (K.neighborSet v).ncard) :
    ∃ a b c, K.Adj v a ∧ K.Adj v b ∧ K.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩ := (Set.two_lt_ncard_iff).mp h
  exact ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩

theorem nbrs_three {v a b c : W} [Finite W] (ha : K.Adj v a) (hb : K.Adj v b) (hc : K.Adj v c)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : 2 < (K.neighborSet v).ncard :=
  (Set.two_lt_ncard_iff).mpr ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩

theorem deg_of_pathShape [Finite W] (h : PathShape K) (v : W) : (K.neighborSet v).ncard ≤ 2 := by
  obtain ⟨m, ⟨e⟩⟩ := h
  by_contra hv
  obtain ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩ := three_nbrs (lt_of_not_ge hv)
  have ha' := e.symm.map_adj_iff.mpr ha
  have hb' := e.symm.map_adj_iff.mpr hb
  have hc' := e.symm.map_adj_iff.mpr hc
  rw [pathGraph_adj] at ha' hb' hc'
  have i1 : e.symm a ≠ e.symm b := fun h => h1 (e.symm.injective h)
  have i2 : e.symm a ≠ e.symm c := fun h => h2 (e.symm.injective h)
  have i3 : e.symm b ≠ e.symm c := fun h => h3 (e.symm.injective h)
  rw [Ne, Fin.ext_iff] at i1 i2 i3
  omega

theorem pathShape_of_deg [Fintype W] (hK : K.IsAcyclic) (hc : K.Preconnected)
    (hd : ∀ v, (K.neighborSet v).ncard ≤ 2) : PathShape K := by
  rcases isEmpty_or_nonempty W with hW | hW
  · refine ⟨0, ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _, map_rel_iff' := ?_ }⟩⟩
    intro a; exact a.elim0
  have hcon : K.Connected := ⟨hc⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length K
  have hdist : ∀ k ≤ p.length, K.dist u (p.getVert k) = k := by
    intro k hk
    rw [← path_len hK _ (hp.take k), Walk.take_length]; omega
  have hsupp : ∀ x, x ∈ p.support := by
    by_contra hx; push Not at hx; obtain ⟨x, hx⟩ := hx
    obtain ⟨q⟩ := hc u x
    obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart {y | y ∈ p.support} (p.start_mem_support) hx
    obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hd1
    have hadj := d.adj
    rw [← hk] at hadj
    by_cases hkm : k = p.length
    · rw [hkm, Walk.getVert_length] at hadj
      have := hmax _ _ (p.concat hadj) (hp.concat hd2 hadj)
      simp at this
    by_cases hk0 : k = 0
    · rw [hk0, Walk.getVert_zero] at hadj
      have := hmax _ _ (Walk.cons hadj.symm p) (by
        rw [Walk.cons_isPath_iff]; exact ⟨hp, hd2⟩)
      simp at this
    have a1 : K.Adj (p.getVert k) (p.getVert (k - 1)) := by
      have := p.adj_getVert_succ (i := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this; exact this.symm
    have a2 : K.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
    have n1 : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
      intro h
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) h
      omega
    have n2 : p.getVert (k - 1) ≠ d.snd := fun h => hd2 (h ▸ p.getVert_mem_support _)
    have n3 : p.getVert (k + 1) ≠ d.snd := fun h => hd2 (h ▸ p.getVert_mem_support _)
    have := nbrs_three a1 a2 hadj n1 n2 n3
    have := hd (p.getVert k)
    omega
  have hinj : Function.Injective (fun i : Fin (p.length + 1) => p.getVert i) := by
    intro i j h
    have := hp.getVert_injOn (by simp; omega) (by simp; omega) h
    exact Fin.ext this
  have hsurj : Function.Surjective (fun i : Fin (p.length + 1) => p.getVert i) := by
    intro x
    obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupp x)
    exact ⟨⟨k, by omega⟩, hk⟩
  refine ⟨p.length + 1, ⟨{ toEquiv := Equiv.ofBijective _ ⟨hinj, hsurj⟩, map_rel_iff' := ?_ }⟩⟩
  intro i j
  simp only [pathGraph_adj]
  constructor
  · intro h
    have hne : i ≠ j := fun e => h.ne (by rw [e])
    rw [Ne, Fin.ext_iff] at hne
    have d1 := hdist i (by omega)
    have d2 := hdist j (by omega)
    have e1 : K.dist (p.getVert i) (p.getVert j) = 1 := dist_eq_one_iff_adj.mpr h
    have t1 := hcon.dist_triangle (u := u) (v := p.getVert i) (w := p.getVert j)
    have t2 := hcon.dist_triangle (u := u) (v := p.getVert j) (w := p.getVert i)
    have e2 : K.dist (p.getVert j) (p.getVert i) = 1 := dist_eq_one_iff_adj.mpr h.symm
    omega
  · rintro (h | h)
    · have := p.adj_getVert_succ (i := i) (by omega)
      rw [h] at this; exact this
    · have := p.adj_getVert_succ (i := j) (by omega)
      rw [h] at this; exact this.symm


/-- leaf removal -/
def L (K : SimpleGraph W) : SimpleGraph {v : W // Nat.card (K.neighborSet v) ≠ 1} :=
  K.induce {v | Nat.card (K.neighborSet v) ≠ 1}

theorem L_pre (hc : K.Preconnected) : (L K).Preconnected := by
  apply hc.induce_of_degree_eq_one
  intro v hv
  simp only [Set.mem_ofPred_eq, not_not, Nat.card_coe_set_eq, Set.ncard_eq_one] at hv
  obtain ⟨a, ha⟩ := hv
  rw [ha]; exact Set.subsingleton_singleton

theorem L_acyc (hK : K.IsAcyclic) : (L K).IsAcyclic := hK.induce _

theorem compl_dco {V : Type*} (H : SimpleGraph V) : (deleteCodegreeOne H)ᶜ = L Hᶜ := by
  ext a b
  simp only [deleteCodegreeOne, L, compl_adj, comap_adj, Function.Embedding.coe_subtype, Ne,
    Subtype.ext_iff]
  rfl


theorem emb_of_hom {S : Type*} {GS : SimpleGraph S} (hK : K.IsAcyclic) (hS : GS.Preconnected)
    (f : GS →g K) (hf : Function.Injective f) : Nonempty (GS ↪g K) := by
  classical
  refine ⟨{ toFun := f, inj' := hf, map_rel_iff' := ?_ }⟩
  intro a b
  simp only [Function.Embedding.coeFn_mk]
  constructor
  · intro h
    have hab : a ≠ b := fun e => h.ne (by rw [e])
    obtain ⟨q⟩ := hS a b
    let q' := q.toPath
    have hq' : (q'.1.map f).IsPath := (Walk.isPath_map_iff_of_injective hf).mpr q'.2
    have hs : (Walk.cons h Walk.nil : K.Walk (f a) (f b)).IsPath := by
      rw [Walk.cons_isPath_iff]; simp [h.ne]
    have := pu hK ⟨_, hq'⟩ ⟨_, hs⟩
    simp only [Subtype.mk.injEq] at this
    have hl := congrArg Walk.length this
    simp only [Walk.length_map, Walk.length_cons, Walk.length_nil] at hl
    exact Walk.adj_of_length_eq_one hl
  · intro h; exact f.map_adj h

theorem spAdj0 {k : ℕ} (x : Fin 3 × Fin k) : (spider k).Adj none (some x) ↔ x.2.val = 0 := Iff.rfl
theorem spAdj1 {k : ℕ} (x y : Fin 3 × Fin k) : (spider k).Adj (some x) (some y) ↔
    x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) := Iff.rfl

theorem spider_pre (k : ℕ) : (spider k).Preconnected := by
  have key : ∀ x : Fin 3 × Fin k, (spider k).Reachable none (some x) := by
    rintro ⟨i, j, hj⟩
    induction j with
    | zero => exact Adj.reachable ((spAdj0 _).mpr rfl)
    | succ m ih =>
      exact (ih (by omega)).trans (Adj.reachable ((spAdj1 _ _).mpr ⟨rfl, Or.inl rfl⟩))
  intro a b
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exact key b
  · exact (key a).symm
  · exact (key a).symm.trans (key b)

theorem spider_emb {k : ℕ} (hK : K.IsAcyclic) (hc : K.Connected) (v : W) (g : Fin 3 → Fin k → W)
    (h0 : ∀ i (j : Fin k), j.val = 0 → K.Adj v (g i j))
    (hs : ∀ i (j j' : Fin k), j.val + 1 = j'.val → K.Adj (g i j) (g i j'))
    (hd : ∀ i j, K.dist v (g i j) = j.val + 1)
    (hb : ∀ i i' (j : Fin k), j.val = 0 → i ≠ i' → g i j ≠ g i' j) :
    Nonempty (spider k ↪g K) := by
  let f : spider k →g K :=
    { toFun := fun o => o.elim v (fun x => g x.1 x.2)
      map_rel' := by
        intro a b h
        rcases a with _ | ⟨i, j⟩ <;> rcases b with _ | ⟨i', j'⟩
        · exact absurd h id
        · exact h0 _ _ ((spAdj0 _).mp h)
        · exact (h0 _ _ ((spAdj0 _).mp h.symm)).symm
        · obtain ⟨e, h'⟩ := (spAdj1 _ _).mp h
          simp only at e h' ⊢
          subst e
          rcases h' with h' | h'
          · exact hs _ _ _ h'
          · exact (hs _ _ _ h').symm }
  apply emb_of_hom hK (spider_pre k) f
  have key : ∀ m (i i' : Fin 3) (j : Fin k), j.val = m → g i j = g i' j → i = i' := by
    intro m
    induction m with
    | zero =>
      intro i i' j hj he
      by_contra hne; exact hb i i' j hj hne he
    | succ m ih =>
      intro i i' j hj he
      let j0 : Fin k := ⟨m, by omega⟩
      apply ih i i' j0 rfl
      have a1 := hs i j0 j (by simp [j0, hj])
      have a2 := hs i' j0 j (by simp [j0, hj])
      rw [← he] at a2
      exact parent_unique hK (hc.preconnected _ _) (hc.preconnected _ _) a1 a2
        (by rw [hd, hd]; simp [j0, hj]) (by rw [hd, he, hd]; simp [j0, hj])
  intro a b he
  rcases a with _ | ⟨i, j⟩ <;> rcases b with _ | ⟨i', j'⟩
  · rfl
  · have := hd i' j'
    change v = g i' j' at he
    rw [← he, SimpleGraph.dist_self] at this; omega
  · have := hd i j
    change g i j = v at he
    rw [he, SimpleGraph.dist_self] at this; omega
  · change g i j = g i' j' at he
    have hjj : j = j' := by
      have h1 := hd i j; have h2 := hd i' j'
      rw [he] at h1; exact Fin.ext (by omega)
    subst hjj
    rw [key _ i i' j rfl he]


theorem deg_ne_one {U : Type*} [Finite U] {G : SimpleGraph U} {v a b : U} (ha : G.Adj v a) (hb : G.Adj v b)
    (hab : a ≠ b) : Nat.card (G.neighborSet v) ≠ 1 := by
  rw [Nat.card_coe_set_eq]
  have : 1 < (G.neighborSet v).ncard := (Set.one_lt_ncard_iff).mpr ⟨a, b, ha, hb, hab⟩
  omega

theorem other_nbr {U : Type*} {G : SimpleGraph U} {w v : U} (h : G.Adj w v)
    (hd : Nat.card (G.neighborSet w) ≠ 1) : ∃ x, G.Adj w x ∧ x ≠ v := by
  by_contra hx
  push Not at hx
  apply hd
  have : G.neighborSet w = {v} := by
    ext x; simp only [mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨hx x, fun e => e ▸ h⟩
  rw [this]; simp

theorem LAdj {U : Type*} {G : SimpleGraph U} (a b : {v : U // Nat.card (G.neighborSet v) ≠ 1}) :
    (L G).Adj a b ↔ G.Adj a.1 b.1 := Iff.rfl

theorem not_path_of_deg3 {U : Type*} [Finite U] {G : SimpleGraph U} {v a b c : U}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : ¬ PathShape G := by
  intro h
  have := deg_of_pathShape h v
  have := nbrs_three ha hb hc h1 h2 h3
  omega

theorem exists_deg3 {U : Type*} [Finite U] {G : SimpleGraph U} (hG : G.IsAcyclic)
    (hc : G.Preconnected) (h : ¬ PathShape G) :
    ∃ v a b c, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have := Fintype.ofFinite U
  by_contra hx
  apply h
  apply pathShape_of_deg hG hc
  intro v
  by_contra hv
  exact hx ⟨v, three_nbrs (lt_of_not_ge hv)⟩

theorem caterpillar [Finite W] (hK : K.IsAcyclic) (hc : K.Connected) :
    PathShape (L K) ↔ ¬ Nonempty (spider 2 ↪g K) := by
  constructor
  · rintro hp ⟨e⟩
    let w : Fin 3 → W := fun i => e (some (i, 0))
    have hcw : ∀ i, K.Adj (e none) (w i) := fun i => e.map_adj_iff.mpr ((spAdj0 _).mpr rfl)
    have hwx : ∀ i, K.Adj (w i) (e (some (i, 1))) :=
      fun i => e.map_adj_iff.mpr ((spAdj1 _ _).mpr ⟨rfl, Or.inl rfl⟩)
    have hwd : ∀ i, Nat.card (K.neighborSet (w i)) ≠ 1 := fun i =>
      deg_ne_one (hcw i).symm (hwx i) (fun h => by simpa using e.injective h)
    have hne : ∀ i j, i ≠ j → w i ≠ w j := fun i j hij h => hij (by simpa using e.injective h)
    have hcd : Nat.card (K.neighborSet (e none)) ≠ 1 :=
      deg_ne_one (hcw 0) (hcw 1) (hne 0 1 (by decide))
    exact not_path_of_deg3 (G := L K) (v := ⟨e none, hcd⟩) (a := ⟨w 0, hwd 0⟩) (b := ⟨w 1, hwd 1⟩)
      (c := ⟨w 2, hwd 2⟩) (hcw 0) (hcw 1) (hcw 2)
      (fun h => hne 0 1 (by decide) (congrArg Subtype.val h))
      (fun h => hne 0 2 (by decide) (congrArg Subtype.val h))
      (fun h => hne 1 2 (by decide) (congrArg Subtype.val h)) hp
  · intro hn
    by_contra hp
    apply hn
    obtain ⟨v, a, b, c, ha, hb, hc', h1, h2, h3⟩ :=
      exists_deg3 (L_acyc hK) (L_pre hc.preconnected) hp
    let w : Fin 3 → {v : W // Nat.card (K.neighborSet v) ≠ 1} := ![a, b, c]
    have hvw : ∀ i, K.Adj v.1 (w i).1 := by
      intro i; fin_cases i <;> assumption
    have hx : ∀ i, ∃ x, K.Adj (w i).1 x ∧ x ≠ v.1 := fun i => other_nbr (hvw i).symm (w i).2
    choose x hx1 hx2 using hx
    have hwne : ∀ i i', i ≠ i' → (w i).1 ≠ (w i').1 := by
      intro i i' hii h
      have h' := Subtype.ext h
      fin_cases i <;> fin_cases i' <;> simp [w] at h' hii ⊢ <;>
        first | exact h1 h' | exact h1 h'.symm | exact h2 h' | exact h2 h'.symm | exact h3 h' | exact h3 h'.symm
    have hdw : ∀ i, K.dist v.1 (w i).1 = 1 := fun i => dist_eq_one_iff_adj.mpr (hvw i)
    have hdx : ∀ i, K.dist v.1 (x i) = 2 := by
      intro i
      rw [child_dist hK (Reachable.refl _) (hvw i) (hx1 i) (hx2 i) (by rw [hdw, SimpleGraph.dist_self]),
        hdw]
    refine spider_emb hK hc v.1 (fun i j => if j.val = 0 then (w i).1 else x i) ?_ ?_ ?_ ?_
    · intro i j hj; simp [hj, hvw]
    · rintro i ⟨j, hj⟩ ⟨j', hj'⟩ h
      simp only at h ⊢
      have : j = 0 ∧ j' = 1 := by omega
      obtain ⟨rfl, rfl⟩ := this
      simpa using hx1 i
    · rintro i ⟨j, hj⟩
      simp only
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp [hdw]
      · simp [hdx]
    · intro i i' j hj hii
      simp only [hj, if_true]
      exact hwne i i' hii


theorem lobster [Finite W] (hK : K.IsAcyclic) (hc : K.Connected) :
    PathShape (L (L K)) ↔ ¬ Nonempty (spider 3 ↪g K) := by
  constructor
  · rintro hp ⟨e⟩
    let w : Fin 3 → W := fun i => e (some (i, 0))
    let x : Fin 3 → W := fun i => e (some (i, 1))
    let y : Fin 3 → W := fun i => e (some (i, 2))
    have hcw : ∀ i, K.Adj (e none) (w i) := fun i => e.map_adj_iff.mpr ((spAdj0 _).mpr rfl)
    have hwx : ∀ i, K.Adj (w i) (x i) :=
      fun i => e.map_adj_iff.mpr ((spAdj1 _ _).mpr ⟨rfl, Or.inl rfl⟩)
    have hxy : ∀ i, K.Adj (x i) (y i) :=
      fun i => e.map_adj_iff.mpr ((spAdj1 _ _).mpr ⟨rfl, Or.inl rfl⟩)
    have hxd : ∀ i, Nat.card (K.neighborSet (x i)) ≠ 1 := fun i =>
      deg_ne_one (hwx i).symm (hxy i) (fun h => by simpa [w, y] using e.injective h)
    have hwd : ∀ i, Nat.card (K.neighborSet (w i)) ≠ 1 := fun i =>
      deg_ne_one (hcw i).symm (hwx i) (fun h => by simpa [x] using e.injective h)
    have hne : ∀ i j, i ≠ j → w i ≠ w j := fun i j hij h => hij (by simpa using e.injective h)
    have hcd : Nat.card (K.neighborSet (e none)) ≠ 1 :=
      deg_ne_one (hcw 0) (hcw 1) (hne 0 1 (by decide))
    let c' : {v : W // Nat.card (K.neighborSet v) ≠ 1} := ⟨e none, hcd⟩
    let w' : Fin 3 → {v : W // Nat.card (K.neighborSet v) ≠ 1} := fun i => ⟨w i, hwd i⟩
    let x' : Fin 3 → {v : W // Nat.card (K.neighborSet v) ≠ 1} := fun i => ⟨x i, hxd i⟩
    have hw'd : ∀ i, Nat.card ((L K).neighborSet (w' i)) ≠ 1 := fun i =>
      deg_ne_one (G := L K) (a := c') (b := x' i) (hcw i).symm (hwx i)
        (fun h => by
          have := congrArg Subtype.val h
          simpa [c', x'] using e.injective this)
    have hc'd : Nat.card ((L K).neighborSet c') ≠ 1 :=
      deg_ne_one (G := L K) (a := w' 0) (b := w' 1) (hcw 0) (hcw 1)
        (fun h => hne 0 1 (by decide) (congrArg Subtype.val h))
    exact not_path_of_deg3 (G := L (L K)) (v := ⟨c', hc'd⟩) (a := ⟨w' 0, hw'd 0⟩)
      (b := ⟨w' 1, hw'd 1⟩) (c := ⟨w' 2, hw'd 2⟩) (hcw 0) (hcw 1) (hcw 2)
      (fun h => hne 0 1 (by decide) (congrArg (fun z => z.1.1) h))
      (fun h => hne 0 2 (by decide) (congrArg (fun z => z.1.1) h))
      (fun h => hne 1 2 (by decide) (congrArg (fun z => z.1.1) h)) hp
  · intro hn
    by_contra hp
    apply hn
    obtain ⟨v, a, b, c, ha, hb, hc', h1, h2, h3⟩ :=
      exists_deg3 (L_acyc (L_acyc hK)) (L_pre (L_pre hc.preconnected)) hp
    let w := ![a, b, c]
    have hvw : ∀ i, (L K).Adj v.1 (w i).1 := by
      intro i; fin_cases i <;> assumption
    have hx : ∀ i, ∃ x, (L K).Adj (w i).1 x ∧ x ≠ v.1 := fun i => other_nbr (hvw i).symm (w i).2
    choose x hx1 hx2 using hx
    have hy : ∀ i, ∃ y, K.Adj (x i).1 y ∧ y ≠ (w i).1.1 := fun i => other_nbr (hx1 i).symm (x i).2
    choose y hy1 hy2 using hy
    have hwne : ∀ i i', i ≠ i' → (w i).1.1 ≠ (w i').1.1 := by
      intro i i' hii h
      have h' := Subtype.ext (Subtype.ext h)
      fin_cases i <;> fin_cases i' <;> simp [w] at h' hii ⊢ <;>
        first | exact h1 h' | exact h1 h'.symm | exact h2 h' | exact h2 h'.symm | exact h3 h' | exact h3 h'.symm
    have hvw' : ∀ i, K.Adj v.1.1 (w i).1.1 := hvw
    have hx1' : ∀ i, K.Adj (w i).1.1 (x i).1 := hx1
    have hx2' : ∀ i, (x i).1 ≠ v.1.1 := fun i h => hx2 i (Subtype.ext h)
    have hdw : ∀ i, K.dist v.1.1 (w i).1.1 = 1 := fun i => dist_eq_one_iff_adj.mpr (hvw' i)
    have hdx : ∀ i, K.dist v.1.1 (x i).1 = 2 := by
      intro i
      rw [child_dist hK (Reachable.refl _) (hvw' i) (hx1' i) (hx2' i)
        (by rw [hdw, SimpleGraph.dist_self]), hdw]
    have hdy : ∀ i, K.dist v.1.1 (y i) = 3 := by
      intro i
      rw [child_dist hK (hvw' i).reachable (hx1' i) (hy1 i) (hy2 i) (by rw [hdw, hdx]), hdx]
    refine spider_emb hK hc v.1.1
      (fun i j => if j.val = 0 then (w i).1.1 else if j.val = 1 then (x i).1 else y i) ?_ ?_ ?_ ?_
    · intro i j hj; simp [hj, hvw']
    · rintro i ⟨j, hj⟩ ⟨j', hj'⟩ h
      simp only at h ⊢
      rcases (by omega : (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hx1' i
      · simpa using hy1 i
    · rintro i ⟨j, hj⟩
      simp only
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp [hdw]
      · simp [hdx]
      · simp [hdy]
    · intro i i' j hj hii
      simp only [hj, if_true]
      exact hwne i i' hii


theorem fin_sub_val {n : ℕ} (a b : Fin n) :
    ((a - b : Fin n) : ℕ) = if b.val ≤ a.val then a.val - b.val else n - b.val + a.val := by
  rw [Fin.sub_def]
  simp only
  split_ifs with h
  · rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem cyc {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) : (cycleGraph n).Adj a b ↔
    (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = n) ∨
      (b.val = 0 ∧ a.val + 1 = n)) := by
  rw [cycleGraph_adj', fin_sub_val, fin_sub_val]
  have := a.2; have := b.2
  split_ifs <;> constructor <;> intro h <;> omega


theorem gadj {V : Type*} {G : SimpleGraph V} {x y : V} (h : x ≠ y) (h' : ¬ Gᶜ.Adj x y) :
    G.Adj x y := by
  by_contra hg; exact h' ((compl_adj G x y).mpr ⟨h, hg⟩)

theorem cadj {V : Type*} {G : SimpleGraph V} {x y : V} (h : x ≠ y) (h' : ¬ G.Adj x y) :
    Gᶜ.Adj x y := (compl_adj _ _ _).mpr ⟨h, h'⟩

theorem nadj {V : Type*} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : ¬ Gᶜ.Adj x y :=
  fun h2 => ((compl_adj _ _ _).mp h2).2 h

theorem far {x y : W} (h : 2 ≤ K.dist x y) : x ≠ y ∧ ¬K.Adj x y := by
  constructor
  · rintro rfl; rw [SimpleGraph.dist_self] at h; omega
  · intro ha; rw [dist_eq_one_iff_adj.mpr ha] at h; omega

theorem near (hc : K.Connected) {x y : W} (h1 : x ≠ y) (h2 : ¬K.Adj x y) : 2 ≤ K.dist x y := by
  have a : K.dist x y ≠ 0 := dist_ne_zero_iff_ne_and_reachable.mpr ⟨h1, hc.preconnected x y⟩
  have b : K.dist x y ≠ 1 := fun e => h2 (dist_eq_one_iff_adj.mp e)
  omega

theorem twoK2_core (hK : K.IsAcyclic) (hc : K.Connected) {x x' y y' : W}
    (hx : K.Adj x x') (hy : K.Adj y y') (h1 : x' ≠ y')
    (d1 : K.dist x y ≤ K.dist x' y) (d2 : K.dist x y ≤ K.dist x y') :
    K.dist x y + 2 = K.dist x' y' := by
  obtain ⟨p, hp, hpl⟩ := hc.exists_path_of_dist x y
  have hy' : y' ∉ p.support := by
    intro h
    obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp h
    have hkn : k ≠ p.length := by
      rintro rfl; rw [Walk.getVert_length] at hk; exact hy.ne hk
    have := dist_le (p.take k)
    rw [Walk.take_length, hk] at this
    have : k ⊓ p.length = k := by omega
    omega
  have hx' : x' ∉ p.support := by
    intro h
    obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp h
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [Walk.getVert_zero] at hk; exact hx.ne hk
    have := dist_le (p.drop k)
    rw [Walk.drop_length, hk] at this
    omega
  have hW : (Walk.cons hx.symm (p.concat hy)).IsPath := by
    rw [Walk.cons_isPath_iff, Walk.support_concat]
    refine ⟨hp.concat hy' hy, ?_⟩
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hx', h1⟩
  have := path_len hK _ hW
  simp only [Walk.length_cons, Walk.length_concat] at this
  omega

theorem twoK2 (hK : K.IsAcyclic) (hc : K.Connected) {x x' y y' : W}
    (hx : K.Adj x x') (hy : K.Adj y y') (n1 : x ≠ y) (n2 : x ≠ y') (n3 : x' ≠ y) (n4 : x' ≠ y')
    (a1 : ¬K.Adj x y) (a2 : ¬K.Adj x y') (a3 : ¬K.Adj x' y) (a4 : ¬K.Adj x' y') :
    ∃ p q, 4 ≤ K.dist p q := by
  have m1 := near hc n1 a1
  have m2 := near hc n2 a2
  have m3 := near hc n3 a3
  have m4 := near hc n4 a4
  rcases (by omega : (K.dist x y ≤ K.dist x' y ∧ K.dist x y ≤ K.dist x y') ∨
      (K.dist x y' ≤ K.dist x' y' ∧ K.dist x y' ≤ K.dist x y) ∨
      (K.dist x' y ≤ K.dist x y ∧ K.dist x' y ≤ K.dist x' y') ∨
      (K.dist x' y' ≤ K.dist x y' ∧ K.dist x' y' ≤ K.dist x' y)) with h | h | h | h
  · exact ⟨x', y', by have := twoK2_core hK hc hx hy n4 h.1 h.2; omega⟩
  · exact ⟨x', y, by have := twoK2_core hK hc hx hy.symm n3 h.1 h.2; omega⟩
  · exact ⟨x, y', by have := twoK2_core hK hc hx.symm hy n2 h.1 h.2; omega⟩
  · exact ⟨x, y, by have := twoK2_core hK hc hx.symm hy.symm n1 h.1 h.2; omega⟩

theorem no_pentagon (hK : K.IsAcyclic) {a b c d e : W} (hab : K.Adj a b) (hbc : K.Adj b c)
    (hcd : K.Adj c d) (hde : K.Adj d e) (hea : K.Adj e a) (hca : c ≠ a) (hda : d ≠ a) : False := by
  have h1 : K.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
  have h2 : K.dist a e = 1 := dist_eq_one_iff_adj.mpr hea.symm
  have h0 : K.dist a a = 0 := SimpleGraph.dist_self
  have hc2 := child_dist hK (Reachable.refl a) hab hbc hca (by omega)
  have hd2 := child_dist hK (Reachable.refl a) hea.symm hde.symm hda (by omega)
  rcases adj_dist hK (hab.reachable.trans hbc.reachable) hcd with h | h <;> omega


theorem chordal_iff {V : Type*} [Finite V] {G : SimpleGraph V} (hT : Gᶜ.IsTree) :
    Chordal G ↔ Gᶜ.diam ≤ 3 := by
  have hK := hT.isAcyclic
  have hc := hT.connected
  have hne : Nonempty V := hc.nonempty
  have hed : Gᶜ.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hc
  constructor
  · intro hch
    by_contra hd
    obtain ⟨u, v, huv⟩ := exists_dist_eq_diam (G := Gᶜ)
    have huv' : u ≠ v := by rintro rfl; rw [SimpleGraph.dist_self] at huv; omega
    obtain ⟨q⟩ := hc.preconnected u v
    obtain ⟨a, hua, -, -⟩ := Walk.exists_eq_cons_of_ne huv' q
    obtain ⟨b, hvb, -, -⟩ := Walk.exists_eq_cons_of_ne huv'.symm q.reverse
    have t1 := hc.dist_triangle (u := u) (v := a) (w := v)
    have t2 := hc.dist_triangle (u := u) (v := b) (w := v)
    have t3 := hc.dist_triangle (u := a) (v := b) (w := v)
    have e1 : Gᶜ.dist u a = 1 := dist_eq_one_iff_adj.mpr hua
    have e2 : Gᶜ.dist b v = 1 := dist_eq_one_iff_adj.mpr hvb.symm
    obtain ⟨f1, f2⟩ := far (K := Gᶜ) (x := u) (y := b) (by omega)
    obtain ⟨f3, f4⟩ := far (K := Gᶜ) (x := a) (y := b) (by omega)
    obtain ⟨f5, f6⟩ := far (K := Gᶜ) (x := a) (y := v) (by omega)
    obtain ⟨f7, f8⟩ := far (K := Gᶜ) (x := u) (y := v) (by omega)
    have g1 := gadj f1 f2
    have g2 := gadj f3 f4
    have g3 := gadj f5 f6
    have g4 := gadj f7 f8
    have k1 : ¬ G.Adj u a := ((compl_adj _ _ _).mp hua).2
    have k2 : ¬ G.Adj v b := ((compl_adj _ _ _).mp hvb).2
    have n1 : u ≠ a := hua.ne
    have n2 : v ≠ b := hvb.ne
    let f : Fin 4 → V := ![u, b, a, v]
    have hinj : Function.Injective f := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> simp_all [eq_comm]
    apply hch 0
    refine ⟨{ toFun := f, inj' := hinj, map_rel_iff' := ?_ }⟩
    intro i j
    simp only [Function.Embedding.coeFn_mk]
    rw [cyc (by norm_num)]
    fin_cases i <;> fin_cases j <;> simp [f] <;> first | exact G.loopless _ | assumption | exact (‹_› : G.Adj _ _).symm | exact k1 | exact fun h => k1 h.symm | exact k2 | exact fun h => k2 h.symm
  · intro hd k ⟨f⟩
    have fa : ∀ i j (hi : i < k + 4) (hj : j < k + 4), G.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩) ↔
        (i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k + 4) ∨ (j = 0 ∧ i + 1 = k + 4)) := by
      intro i j hi hj
      rw [f.map_adj_iff, cyc (by omega)]
    have fn : ∀ i j (hi : i < k + 4) (hj : j < k + 4), i ≠ j → f ⟨i, hi⟩ ≠ f ⟨j, hj⟩ := by
      intro i j hi hj hij h
      exact hij (by simpa using f.injective h)
    have kadj : ∀ i j (hi : i < k + 4) (hj : j < k + 4), i ≠ j →
        ¬ (i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k + 4) ∨ (j = 0 ∧ i + 1 = k + 4)) →
        Gᶜ.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩) := by
      intro i j hi hj hij hn
      exact cadj (fn i j hi hj hij) (fun h => hn ((fa i j hi hj).mp h))
    have knadj : ∀ i j (hi : i < k + 4) (hj : j < k + 4),
        (i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = k + 4) ∨ (j = 0 ∧ i + 1 = k + 4)) →
        ¬ Gᶜ.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩) := by
      intro i j hi hj h
      exact nadj ((fa i j hi hj).mpr h)
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk
    · obtain ⟨p, q, hpq⟩ := twoK2 hK hc (x := f ⟨0, by omega⟩) (x' := f ⟨2, by omega⟩)
        (y := f ⟨1, by omega⟩) (y' := f ⟨3, by omega⟩)
        (kadj _ _ _ _ (by omega) (by omega)) (kadj _ _ _ _ (by omega) (by omega))
        (fn _ _ _ _ (by omega)) (fn _ _ _ _ (by omega)) (fn _ _ _ _ (by omega))
        (fn _ _ _ _ (by omega))
        (knadj _ _ _ _ (by omega)) (knadj _ _ _ _ (by omega)) (knadj _ _ _ _ (by omega))
        (knadj _ _ _ _ (by omega))
      have := dist_le_diam hed (u := p) (v := q)
      omega
    · exact no_pentagon hK (a := f ⟨0, by omega⟩) (b := f ⟨2, by omega⟩) (c := f ⟨4, by omega⟩)
        (d := f ⟨1, by omega⟩) (e := f ⟨3, by omega⟩)
        (kadj _ _ _ _ (by omega) (by omega)) (kadj _ _ _ _ (by omega) (by omega))
        (kadj _ _ _ _ (by omega) (by omega)) (kadj _ _ _ _ (by omega) (by omega))
        (kadj _ _ _ _ (by omega) (by omega)) (fn _ _ _ _ (by omega)) (fn _ _ _ _ (by omega))
    · exact no_triangle hK (a := f ⟨0, by omega⟩) (b := f ⟨2, by omega⟩) (c := f ⟨4, by omega⟩)
        (kadj _ _ _ _ (by omega) (by omega)) (kadj _ _ _ _ (by omega) (by omega))
        (kadj _ _ _ _ (by omega) (by omega))


theorem nsb_iff {V : Type*} [Nonempty V] (H : SimpleGraph V) :
    NoSpanningBiclique H ↔ Hᶜ.Connected := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    by_contra hab
    obtain ⟨u, hu, v, hv, huv⟩ := h {x | Hᶜ.Reachable a x} ⟨a, Reachable.refl a⟩ ⟨b, hab⟩
    have hne : u ≠ v := by rintro rfl; exact hv hu
    exact hv (Reachable.trans hu (cadj hne huv).reachable)
  · intro hc S ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨q⟩ := hc.preconnected u v
    obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart S hu hv
    exact ⟨d.fst, hd1, d.snd, hd2, ((compl_adj _ _ _).mp d.adj).2⟩

theorem bip {V : Type*} {G : SimpleGraph V} (hT : Gᶜ.IsTree) :
    ∃ c : V → Bool, ∀ u v, u ≠ v → c u = c v → G.Adj u v := by
  obtain ⟨r⟩ := hT.connected.nonempty
  refine ⟨fun x => decide (Even (Gᶜ.dist r x)), fun u v huv hc => ?_⟩
  by_contra hg
  have hk := cadj huv hg
  rcases adj_dist hT.isAcyclic (hT.connected.preconnected r u) hk with h | h <;>
    simp only [h, Nat.even_add_one, decide_eq_decide] at hc <;> tauto

theorem center_props {V : Type*} {G : SimpleGraph V} (hK : Gᶜ.IsAcyclic) {v : V}
    (hv : ∀ x, x ≠ v → Gᶜ.Adj v x) : (∀ w, ¬G.Adj v w) ∧
      ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w := by
  refine ⟨fun w hw => ?_, fun u w hu hw huw => ?_⟩
  · exact nadj hw (hv w (fun e => hw.ne e.symm))
  · exact gadj huw (fun h => no_triangle hK (hv u hu) h (hv w hw).symm)

theorem disc {V : Type*} {G : SimpleGraph V} (hT : Gᶜ.IsTree) (hnt : Nontrivial V) :
    ¬ G.Connected ↔ ∃ v, (∀ w, ¬ G.Adj v w) ∧
      ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w := by
  have hK := hT.isAcyclic
  constructor
  · intro hnc
    have hne : Nonempty V := hT.connected.nonempty
    have : ¬ G.Preconnected := fun h => hnc ⟨h⟩
    simp only [Preconnected, not_forall] at this
    obtain ⟨u, w, huw⟩ := this
    have hne' : u ≠ w := by rintro rfl; exact huw (Reachable.refl _)
    have kuw : Gᶜ.Adj u w := cadj hne' (fun h => huw h.reachable)
    have hcl : (∀ x, x ≠ u → Gᶜ.Adj u x) ∨ (∀ x, x ≠ w → Gᶜ.Adj w x) := by
      by_contra hcon
      simp only [not_or, not_forall] at hcon
      obtain ⟨⟨x, hxu, hx⟩, ⟨y, hyw, hy⟩⟩ := hcon
      have hxw : x ≠ w := by rintro rfl; exact hx kuw
      have hyu : y ≠ u := by rintro rfl; exact hy kuw.symm
      have kwx : Gᶜ.Adj w x := by
        by_contra h
        exact huw ((gadj (Ne.symm hxu) hx).reachable.trans (gadj hxw (fun h' => h h'.symm)).reachable)
      have kuy : Gᶜ.Adj u y := by
        by_contra h
        exact huw ((gadj (Ne.symm hyu) h).reachable.trans (gadj hyw (fun h' => hy h'.symm)).reachable)
      have hxy : x ≠ y := by rintro rfl; exact hx kuy
      by_cases kxy : Gᶜ.Adj x y
      · exact no_square hK kuy kxy.symm kwx.symm kuw.symm (Ne.symm hxu) hyw
      · exact huw ((gadj (Ne.symm hxu) hx).reachable.trans
          ((gadj hxy kxy).reachable.trans (gadj hyw (fun h' => hy h'.symm)).reachable))
    rcases hcl with h | h
    · exact ⟨u, center_props hK h⟩
    · exact ⟨w, center_props hK h⟩
  · rintro ⟨v, hv, -⟩ hcon
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨q⟩ := hcon.preconnected v w
    obtain ⟨a, hva, -, -⟩ := Walk.exists_eq_cons_of_ne hw.symm q
    exact hv a hva

def complEmb {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B} (f : GA ↪g GB) :
    GAᶜ ↪g GBᶜ :=
  { toEmbedding := f.toEmbedding
    map_rel_iff' := by
      intro a b
      simp only [compl_adj]
      rw [show f.toEmbedding a = f a from rfl, show f.toEmbedding b = f b from rfl,
        f.injective.ne_iff, f.map_adj_iff] }

theorem emb_compl {A B : Type*} (GA : SimpleGraph A) (GB : SimpleGraph B) :
    Nonempty (GAᶜ ↪g GB) ↔ Nonempty (GA ↪g GBᶜ) := by
  constructor
  · rintro ⟨f⟩
    have g := complEmb f
    rw [compl_compl] at g
    exact ⟨g⟩
  · rintro ⟨f⟩
    have g := complEmb f
    rw [compl_compl] at g
    exact ⟨g⟩


theorem ps_dco {V : Type*} (H : SimpleGraph V) :
    PathShape (deleteCodegreeOne H)ᶜ ↔ PathShape (L Hᶜ) :=
  Iff.of_eq (congrArg PathShape (compl_dco H))

theorem ps_L_congr {U : Type*} {K1 K2 : SimpleGraph U} (h : K1 = K2) :
    PathShape (L K1) ↔ PathShape (L K2) := by
  subst h; rfl

end OMA.S_mo_415193.Aux

open OMA.S_mo_415193 OMA.S_mo_415193.Aux SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_415193.main := by
  refine ⟨?_, ?_⟩
  · intro n G hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [isTree_iff_minimal_connected, minimal_iff, nsb_iff]
    constructor
    · rintro ⟨hc, hmin⟩
      refine ⟨hc, fun H hGH hH => ?_⟩
      rw [nsb_iff] at hH
      exact compl_injective (hmin hH (compl_le_compl hGH))
    · rintro ⟨hc, hmax⟩
      refine ⟨hc, fun y hy hyle => ?_⟩
      have := hmax yᶜ (le_compl_comm.mp hyle) (by rw [nsb_iff, compl_compl]; exact hy)
      rw [this, compl_compl]
  · intro n G hT
    have hK := hT.isAcyclic
    have hc := hT.connected
    refine ⟨bip hT, chordal_iff hT, fun h2 => disc hT (Fin.nontrivial_iff_two_le.mpr h2), ?_, ?_, ?_⟩
    · constructor
      · intro h v
        have := deg_of_pathShape h v
        simpa [codegree, Nat.card_coe_set_eq] using this
      · intro h
        apply pathShape_of_deg hK hc.preconnected
        intro v
        have := h v
        simpa [codegree, Nat.card_coe_set_eq] using this
    · rw [emb_compl, ← caterpillar hK hc]
      exact ps_dco G
    · rw [emb_compl, ← lobster hK hc]
      exact (ps_dco _).trans (ps_L_congr (compl_dco G))
