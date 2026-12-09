import OMAReductions.R_opg_coloring_and_immersion_R1_H1_R1

-- Step opg-coloring-and-immersion.R1.H1.R1.H1: hypothesis H1 of reduction opg-coloring-and-immersion.R1.H1.R1
-- Credit: @para1lel
-- H1 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V →     (∀ v, 3 ≤ ((univ : Finset V).filter (G.Adj v)).card) → ImmersesComplete G 4

open scoped Classical

private theorem immersion_path_configuration {V : Type} [Fintype V]
    (G : SimpleGraph V) (hV : Nonempty V)
    (hdeg : ∀ v, 3 ≤ ((Finset.univ : Finset V).filter (G.Adj v)).card) :
    ∃ (n : ℕ) (f : Fin (n+1) → V),
      Function.Injective f ∧ (∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) ∧
      ∃ x y z w : Fin (n+1), x < y ∧ y < z ∧ z < Fin.last n ∧
        z.val = y.val + 1 ∧ w ≤ x ∧ G.Adj (f x) (f (Fin.last n)) ∧
        G.Adj (f y) (f (Fin.last n)) ∧ G.Adj (f w) (f z) := by
  classical
  let IsPath (k : ℕ) (p : Fin (k + 1) → V) : Prop :=
    Function.Injective p ∧ ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)
  let P (k : ℕ) : Prop := ∃ p, IsPath k p
  have hzero : P 0 := by
    obtain ⟨v⟩ := hV
    refine ⟨fun _ => v, ?_, fun i => i.elim0⟩
    intro a b _
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    omega
  let n := Nat.findGreatest P (Fintype.card V)
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le _) hzero
  have hmax {k : ℕ} (hk : P k) : k ≤ n := by
    obtain ⟨p, hp⟩ := hk
    have hcard := Fintype.card_le_of_injective p hp.1
    rw [Fintype.card_fin] at hcard
    exact Nat.le_findGreatest (by omega) ⟨p, hp⟩
  have neighbor_on_path (p : Fin (n + 1) → V) (hp : IsPath n p) (u : V)
      (hu : G.Adj (p (Fin.last n)) u) : ∃ i, p i = u := by
    by_contra h
    let q : Fin (n + 1 + 1) → V := Fin.lastCases u p
    have hq : IsPath (n + 1) q := by
      constructor
      · intro a b
        refine Fin.lastCases ?_ (fun i => ?_) a
        · refine Fin.lastCases ?_ (fun j => ?_) b
          · intro _
            rfl
          · intro he
            exact (h ⟨j, by simpa [q] using he.symm⟩).elim
        · refine Fin.lastCases ?_ (fun j => ?_) b
          · intro he
            exact (h ⟨i, by simpa [q] using he⟩).elim
          · intro he
            exact congrArg Fin.castSucc (hp.1 (by simpa [q] using he))
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have he : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
          rw [he]
          simpa [q] using hu
        · have he : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
          rw [he]
          simpa only [q, Fin.lastCases_castSucc] using hp.2 j
    exact (Nat.not_succ_le_self n) (hmax ⟨q, hq⟩)
  let S (p : Fin (n + 1) → V) : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun i => G.Adj (p (Fin.last n)) (p i))
  have mem_S (p : Fin (n + 1) → V) (i : Fin (n + 1)) :
      i ∈ S p ↔ G.Adj (p (Fin.last n)) (p i) := by
    simp [S]
  have card_S (p : Fin (n + 1) → V) (hp : IsPath n p) : 3 ≤ (S p).card := by
    have hsub : (Finset.univ.filter (G.Adj (p (Fin.last n)))) ⊆ (S p).image p := by
      intro u hu
      have hadj := (Finset.mem_filter.mp hu).2
      obtain ⟨i, rfl⟩ := neighbor_on_path p hp u hadj
      exact Finset.mem_image.mpr ⟨i, (mem_S p i).mpr hadj, rfl⟩
    exact (hdeg _).trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have earliest (p : Fin (n + 1) → V) (hp : IsPath n p) :
      ∃ i ∈ S p, ∀ j ∈ S p, i ≤ j := by
    have hne : (S p).Nonempty := Finset.card_pos.mp ((by decide : 0 < 3).trans_le (card_S p hp))
    exact ⟨(S p).min' hne, (S p).min'_mem hne, fun j hj => (S p).min'_le j hj⟩
  let Q (k : ℕ) : Prop :=
    ∃ (p : Fin (n + 1) → V) (_ : IsPath n p) (i : Fin (n + 1)),
      i.val = k ∧ i ∈ S p ∧ ∀ j ∈ S p, i ≤ j
  obtain ⟨p, hp⟩ := hn
  obtain ⟨i, hi, himin⟩ := earliest p hp
  have hQ : Q (Nat.findGreatest Q n) :=
    Nat.findGreatest_spec (Nat.lt_succ_iff.mp i.isLt) ⟨p, hp, i, rfl, hi, himin⟩
  obtain ⟨f, hf, x, hxmax, hx, hxmin⟩ := hQ
  have hbest (q : Fin (n + 1) → V) (hq : IsPath n q)
      (j : Fin (n + 1)) (hj : j ∈ S q) (hjmin : ∀ k ∈ S q, j ≤ k) : j ≤ x := by
    change j.val ≤ x.val
    rw [hxmax]
    exact Nat.le_findGreatest (Nat.lt_succ_iff.mp j.isLt) ⟨q, hq, j, rfl, hj, hjmin⟩
  have htwo : 1 < ((S f).erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    have := card_S f hf
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
  have after_x {j : Fin (n + 1)} (hj : j ∈ (S f).erase x) : x < j :=
    lt_of_le_of_ne (hxmin j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm
  obtain ⟨y, t, hy, ht, hxy, hyt⟩ :
      ∃ y t, y ∈ S f ∧ t ∈ S f ∧ x < y ∧ y < t := by
    rcases lt_or_gt_of_ne hab with hab | hba
    · exact ⟨a, b, Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, after_x ha, hab⟩
    · exact ⟨b, a, Finset.mem_of_mem_erase hb, Finset.mem_of_mem_erase ha, after_x hb, hba⟩
  have htlast : t < Fin.last n := by
    refine lt_of_le_of_ne (Fin.le_last t) ?_
    intro he
    exact G.irrefl (he ▸ (mem_S f t).mp ht)
  have hyt' : y.val < t.val := hyt
  have htlast' : t.val < n := htlast
  let z : Fin (n + 1) := ⟨y.val + 1, by omega⟩
  have hyz : y < z := by change y.val < y.val + 1; omega
  have hzlast : z < Fin.last n := by change y.val + 1 < n; omega
  let r (j : Fin (n + 1)) : Fin (n + 1) :=
    if hj : j ≤ y then j else ⟨n + y.val + 1 - j.val, by
      have hlt : y.val < j.val := lt_of_not_ge hj
      omega⟩
  have r_prefix (j : Fin (n + 1)) (hj : j ≤ y) : r j = j := by simp [r, hj]
  have r_suffix (j : Fin (n + 1)) (hj : y < j) : (r j).val = n + y.val + 1 - j.val := by
    simp [r, not_le_of_gt hj]
  have r_after (j : Fin (n + 1)) (hj : y < j) : y < r j := by
    change y.val < (r j).val
    rw [r_suffix j hj]
    have := j.isLt
    omega
  have r_last : r (Fin.last n) = z := by
    apply Fin.ext
    rw [r_suffix _ (hyz.trans hzlast)]
    change n + y.val + 1 - n = y.val + 1
    omega
  have r_injective : Function.Injective r := by
    intro j k h
    by_cases hj : j ≤ y
    · by_cases hk : k ≤ y
      · simpa only [r_prefix j hj, r_prefix k hk] using h
      · have hlt := r_after k (lt_of_not_ge hk)
        rw [← h, r_prefix j hj] at hlt
        exact (not_lt_of_ge hj hlt).elim
    · by_cases hk : k ≤ y
      · have hlt := r_after j (lt_of_not_ge hj)
        rw [h, r_prefix k hk] at hlt
        exact (not_lt_of_ge hk hlt).elim
      · have he := congrArg Fin.val h
        rw [r_suffix j (lt_of_not_ge hj), r_suffix k (lt_of_not_ge hk)] at he
        apply Fin.ext
        have := j.isLt
        have := k.isLt
        omega
  have step {j k : Fin (n + 1)} (h : k.val = j.val + 1) : G.Adj (f j) (f k) := by
    let i : Fin n := ⟨j.val, by have := k.isLt; omega⟩
    have hj : i.castSucc = j := Fin.ext rfl
    have hk : i.succ = k := Fin.ext h.symm
    simpa only [hj, hk] using hf.2 i
  let q := f ∘ r
  have hq : IsPath n q := by
    refine ⟨hf.1.comp r_injective, ?_⟩
    intro i
    let j := i.castSucc
    let k := i.succ
    change G.Adj (f (r j)) (f (r k))
    have h : k.val = j.val + 1 := rfl
    by_cases hk : k ≤ y
    · have hj : j ≤ y := by
        change j.val ≤ y.val
        have : k.val ≤ y.val := hk
        omega
      rw [r_prefix j hj, r_prefix k hk]
      exact step h
    · have hyk : y < k := lt_of_not_ge hk
      by_cases hj : j ≤ y
      · have hjy : j = y := by
          apply Fin.ext
          have : j.val ≤ y.val := hj
          have : y.val < k.val := hyk
          omega
        have hklast : r k = Fin.last n := by
          apply Fin.ext
          rw [r_suffix k hyk]
          change n + y.val + 1 - k.val = n
          rw [h, hjy]
          omega
        rw [r_prefix j hj, hjy, hklast]
        exact ((mem_S f y).mp hy).symm
      · apply SimpleGraph.Adj.symm
        apply step
        rw [r_suffix j (lt_of_not_ge hj), r_suffix k hyk]
        have := k.isLt
        omega
  obtain ⟨w, hw, hwmin⟩ := earliest q hq
  have hwx := hbest q hq w hw hwmin
  have hw_adj := (mem_S q w).mp hw
  change G.Adj (f (r (Fin.last n))) (f (r w)) at hw_adj
  rw [r_last, r_prefix w (hwx.trans hxy.le)] at hw_adj
  exact ⟨n, f, hf.1, hf.2, x, y, z, w, hxy, hyz, hzlast, rfl, hwx,
    ((mem_S f x).mp hx).symm, ((mem_S f y).mp hy).symm, hw_adj.symm⟩

private def immersionSegment {V : Type} (G : SimpleGraph V) {n : ℕ}
    (f : Fin (n + 1) → V) (hf : Function.Injective f)
    (hs : ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ))
    (a b : Fin (n + 1)) (hab : a ≤ b) :
    {p : G.Walk (f a) (f b) //
      p.IsPath ∧
      (∀ u ∈ p.support, ∃ t : Fin (n + 1), a ≤ t ∧ t ≤ b ∧ u = f t) ∧
      (∀ e ∈ p.edges, ∃ k : Fin n, a.val ≤ k.val ∧ k.val < b.val ∧
        e = s(f k.castSucc, f k.succ))} := by
  by_cases heq : a = b
  · subst b
    refine ⟨.nil, by simp, ?_, by simp⟩
    intro u hu
    exact ⟨a, le_rfl, le_rfl, by simpa using hu⟩
  · have hab' : a.val < b.val := show a < b from lt_of_le_of_ne hab heq
    let k : Fin n := ⟨b.val - 1, by omega⟩
    have hk : k.val + 1 = b.val := by dsimp [k]; omega
    have hkb : k.succ = b := Fin.ext hk
    have hak : a ≤ k.castSucc := show a.val ≤ k.val by omega
    obtain ⟨p, hpPath, hpSupport, hpEdges⟩ := immersionSegment G f hf hs a k.castSucc hak
    have hadj : G.Adj (f k.castSucc) (f b) := by simpa only [hkb] using hs k
    have hfresh : f b ∉ p.support := by
      intro hmem
      obtain ⟨t, _, htk, ht⟩ := hpSupport (f b) hmem
      have hbt := hf ht
      have htk' : t.val ≤ k.val := htk
      omega
    refine ⟨p.concat hadj, hpPath.concat hfresh hadj, ?_, ?_⟩
    · intro u hu
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · obtain ⟨t, hat, htk, rfl⟩ := hpSupport u hu
        have htk' : t.val ≤ k.val := htk
        exact ⟨t, hat, show t.val ≤ b.val by omega, rfl⟩
      · exact ⟨b, hab, le_rfl, rfl⟩
    · intro e he
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at he
      rcases he with he | rfl
      · obtain ⟨t, hat, htk, ht⟩ := hpEdges e he
        have htk' : t.val < k.val := htk
        exact ⟨t, hat, lt_trans htk' (show k.val < b.val by omega), ht⟩
      · exact ⟨k, hak, by omega, by rw [hkb]⟩
termination_by b.val
decreasing_by
  change k.val < b.val
  omega

private theorem immersion_of_path_configuration {V : Type} (G : SimpleGraph V) {n : ℕ}
    (f : Fin (n + 1) → V) (hf : Function.Injective f)
    (hs : ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ))
    (x y z w : Fin (n + 1)) (hxy : x < y) (hyz : y < z) (hzn : z < Fin.last n)
    (hz : z.val = y.val + 1) (hwx : w ≤ x)
    (hxn : G.Adj (f x) (f (Fin.last n))) (hyn : G.Adj (f y) (f (Fin.last n)))
    (hwz : G.Adj (f w) (f z)) :
    ∃ φ : Fin 4 → V, Function.Injective φ ∧ ∃ P : ∀ i j : Fin 4, G.Walk (φ i) (φ j),
      (∀ i j, i < j → (P i j).IsPath) ∧
      ∀ i j i' j', i < j → i' < j' → (i, j) ≠ (i', j') →
        (P i j).edges.Disjoint (P i' j').edges := by
  let v : Fin 4 → Fin (n + 1) := ![x, y, z, Fin.last n]
  let φ : Fin 4 → V := f ∘ v
  have hv : StrictMono v := by
    intro i j hij
    change i.val < j.val at hij
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;>
      rcases j with ⟨_ | _ | _ | _ | j, hj⟩
    all_goals simp only at hij
    all_goals first | exact hxy | exact hyz | exact hzn | exact hxy.trans hyz |
      exact hyz.trans hzn | exact (hxy.trans hyz).trans hzn | omega
  have hxy' : x.val < y.val := hxy
  have hzn' : z.val < n := hzn
  have hwx' : w.val ≤ x.val := hwx
  have hwz' : w < z := hwx.trans_lt (hxy.trans hyz)
  have hxn' : x < Fin.last n := hxy.trans (hyz.trans hzn)
  have hyn' : y < Fin.last n := hyz.trans hzn
  let segment (a b : Fin (n + 1)) (hab : a ≤ b) := immersionSegment G f hf hs a b hab
  let xy := segment x y hxy.le
  let wx := segment w x hwx
  let zn := segment z (Fin.last n) hzn.le
  let k : Fin n := ⟨y.val, by omega⟩
  have hkc : k.castSucc = y := Fin.ext rfl
  have hks : k.succ = z := Fin.ext hz.symm
  have hyzAdj : G.Adj (f y) (f z) := by simpa only [hkc, hks] using hs k
  have hzFresh : f z ∉ wx.val.reverse.support := by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    intro hmem
    obtain ⟨t, _, htx, ht⟩ := wx.property.2.1 (f z) hmem
    exact (not_le_of_gt (hxy.trans hyz)) (hf ht ▸ htx)
  -- Label each edge by its ordered route, using increasing indices for the edge endpoints.
  let label (a b : ℕ) : Fin 4 × Fin 4 :=
    if b = a + 1 then
      if a < x.val then (0, 2)
      else if a < y.val then (0, 1)
      else if a < z.val then (1, 2)
      else (2, 3)
    else if b = z.val then (0, 2)
    else if a = x.val then (0, 3)
    else (1, 3)
  let Classified (ij : Fin 4 × Fin 4) (e : Sym2 V) : Prop :=
    ∃ a b : Fin (n + 1), a < b ∧ e = s(f a, f b) ∧ label a.val b.val = ij
  have along {a b : Fin (n + 1)} (hab : a ≤ b) (ij : Fin 4 × Fin 4)
      (hlabel : ∀ k : Fin n, a.val ≤ k.val → k.val < b.val →
        label k.val (k.val + 1) = ij) :
      ∀ e ∈ (segment a b hab).val.edges, Classified ij e := by
    intro e he
    obtain ⟨t, hat, htb, ht⟩ := (segment a b hab).property.2.2 e he
    exact ⟨t.castSucc, t.succ, show t.val < t.val + 1 by omega, ht, hlabel t hat htb⟩
  have single {a b : Fin (n + 1)} (hab : a < b) (ij : Fin 4 × Fin 4)
      (hlabel : label a.val b.val = ij) (hadj : G.Adj (f a) (f b)) :
      ∀ e ∈ hadj.toWalk.edges, Classified ij e := by
    intro e he
    exact ⟨a, b, hab, by simpa using he, hlabel⟩
  have hwzLabel : label w.val z.val = (0, 2) := by
    have h : z.val ≠ w.val + 1 := by omega
    simp [label, h]
  let Q (i j : Fin 4) (h : i < j) :
      {p : G.Walk (φ i) (φ j) // p.IsPath ∧ ∀ e ∈ p.edges, Classified (i, j) e} := by
    change i.val < j.val at h
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;>
      rcases j with ⟨_ | _ | _ | _ | j, hj⟩
    all_goals simp only at h
    all_goals try (exfalso; omega)
    · refine ⟨xy.val, xy.property.1, along hxy.le (0, 1) ?_⟩
      intro t hxt hty
      simp [label, not_lt_of_ge hxt, hty]
    · refine ⟨wx.val.reverse.concat hwz, wx.property.1.reverse.concat hzFresh hwz, ?_⟩
      intro e he
      change e ∈ (wx.val.reverse.concat hwz : G.Walk (f x) (f z)).edges at he
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, SimpleGraph.Walk.edges_reverse,
        List.mem_append, List.mem_reverse, List.mem_singleton] at he
      rcases he with he | rfl
      · refine along hwx (0, 2) ?_ e he
        intro t _ htx
        simp [label, htx]
      · exact ⟨w, z, hwz', rfl, hwzLabel⟩
    · refine ⟨hxn.toWalk, hxn.isPath_toWalk, single hxn' (0, 3) ?_ hxn⟩
      have h : n ≠ x.val + 1 := by omega
      have hnz : n ≠ z.val := by omega
      simp [label, h, hnz]
    · refine ⟨hyzAdj.toWalk, hyzAdj.isPath_toWalk, single hyz (1, 2) ?_ hyzAdj⟩
      simp [label, hz, not_lt_of_ge hxy'.le]
    · refine ⟨hyn.toWalk, hyn.isPath_toWalk, single hyn' (1, 3) ?_ hyn⟩
      have h : n ≠ y.val + 1 := by omega
      have hnz : n ≠ z.val := by omega
      have hyx : y.val ≠ x.val := by omega
      simp [label, h, hnz, hyx]
    · refine ⟨zn.val, zn.property.1, along hzn.le (2, 3) ?_⟩
      intro t hzt _
      have htx : ¬ t.val < x.val := by omega
      have hty : ¬ t.val < y.val := by omega
      simp [label, htx, hty, not_lt_of_ge hzt]
  let P (i j : Fin 4) : G.Walk (φ i) (φ j) :=
    if hij : i < j then (Q i j hij).val
    else if hji : j < i then (Q j i hji).val.reverse
    else (SimpleGraph.Walk.nil : G.Walk (φ i) (φ i)).copy rfl
      (congrArg φ (le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)))
  refine ⟨φ, hf.comp hv.injective, P, ?_, ?_⟩
  · intro i j hij
    simpa only [P, dif_pos hij] using (Q i j hij).property.1
  · intro i j i' j' hij hi'j' hne
    rw [List.disjoint_left]
    intro e he he'
    obtain ⟨a, b, hab, h₁, hlabel⟩ :=
      (Q i j hij).property.2 e (by simpa only [P, dif_pos hij] using he)
    obtain ⟨c, d, hcd, h₂, hlabel'⟩ :=
      (Q i' j' hi'j').property.2 e (by simpa only [P, dif_pos hi'j'] using he')
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · rw [hf hac, hf hbd] at hlabel
      exact hne (hlabel.symm.trans hlabel')
    · rw [hf had, hf hbc] at hab
      exact (not_lt_of_gt hcd) hab

theorem OMA.solution : OMA.R_opg_coloring_and_immersion_R1_H1_R1.H1 := by
  intro V _ G hV hdeg
  obtain ⟨n, f, hf, hs, x, y, z, w, hxy, hyz, hzn, hz, hwx, hxn, hyn, hwz⟩ :=
    immersion_path_configuration G hV hdeg
  exact immersion_of_path_configuration G f hf hs x y z w hxy hyz hzn hz hwx hxn hyn hwz

