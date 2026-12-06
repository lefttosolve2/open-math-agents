import OMAReductions.R_Erdos917_erdos_917_parts_ii_R2

/-!
# Lower bound `f_6(n) ≥ (1/4 - ε) n^2` for 6-critical graphs (`Erdos917.erdos_917.parts.ii.R2.H2`)

Reuses Dirac's 6-critical graph `dg` and criticality proof from
`proofs/Erdos917.erdos_917.variants.dirac.lean` and extends it to all large `n` (all residue
classes mod 4) via iterated Hajos join with `K_6`.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d4e69c79389b5c1aada1fe45c597ee3c2c07c40/proofs/Erdos917.erdos_917.variants.dirac.lean (via LTS Wiki)

open SimpleGraph Filter

namespace Erdos917R2H2

private def dg (n : ℕ) : SimpleGraph (Fin (4*n+2)) :=
  .fromRel fun i j => i.1%2 ≠ j.1%2 ∨ i.1/2+1 = j.1/2 ∨ i.1/2+2*n = j.1/2

private def g (n u v i : ℕ) : ℕ :=
  if i%2 = u%2 then
    if u%2 = v%2 then (i/2 + min 1 (i/2+2+min (u/2) (v/2) - 2*max (u/2) (v/2)))%2
    else if i/2 = u/2 then 4 else (i/2 + min 1 (i/2-u/2))%2
  else if u%2 = v%2 then (if i/2 = 2*n then 4 else 2+i/2%2)
  else if i/2 = v/2 then 4 else 2+(i/2 + min 1 (i/2-v/2))%2

private lemma glt {n u v i} : g n u v i < 5 := by unfold g; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
private lemma gp {n} (hn : 0 < n) {u v a b : Fin (4*n+2)} (huv : (dg n).Adj u v)
    (h : (dg n).Adj a b) (e : s(a,b) ∉ ({s(u,v)} : Set _)) : g n u v a ≠ g n u v b := by
  simp [dg, Fin.ext_iff] at huv h e
  rcases h with ⟨-, h | h⟩ <;> by_cases hs : u.1%2 = v.1%2 <;> simp only [g, hs, ↓reduceIte] <;>
    split_ifs <;> omega

private lemma col {V : Type*} {H : SimpleGraph V} {k : ℕ} (f : V → ℕ) (hlt : ∀ v, f v < k)
    (hne : ∀ {a b}, H.Adj a b → f a ≠ f b) : H.Colorable k :=
  ⟨⟨fun v => ⟨f v, hlt v⟩, fun h e => hne h (congrArg Fin.val e)⟩⟩

private lemma nc {n} (hn : 0 < n) (f : ℕ → Fin 5) (hf : ∀ i j, i < 4*n+2 ∧ j < 4*n+2 ∧ i ≠ j ∧
    (i%2 ≠ j%2 ∨ i/2+1 = j/2 ∨ i/2+2*n = j/2) → f i ≠ f j) : False := by
  have two : ∀ s < 2, ¬ ∀ a ≤ 2*n, f (2*a+s) = f (2*0+s) ∨ f (2*a+s) = f (2*1+s) := by
    intro s hs h
    have : ∀ k ≤ n, f (2*(2*k)+s) = f (2*0+s) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have := ih (by omega)
        have := h (2*k) (by omega)
        have := h (2*k+1) (by omega)
        have := h (2*(k+1)) (by omega)
        have := hf (2*(2*k)+s) (2*(2*k+1)+s) (by omega)
        have := hf (2*(2*k+1)+s) (2*(2*(k+1))+s) (by omega)
        omega
    exact hf (2*0+s) (2*(2*n)+s) (by omega) (this n le_rfl).symm
  have h0 := two 0 (by omega)
  have h1 := two 1 (by omega)
  push Not at h0 h1
  obtain ⟨a, ha, h0⟩ := h0
  obtain ⟨b, hb, h1⟩ := h1
  have X : ∀ a b, a ≤ 2*n ∧ b ≤ 2*n → f (2*a+0) ≠ f (2*b+1) := fun a b _ => hf _ _ (by omega)
  have := X 0 0; have := X 0 1; have := X 1 0; have := X 1 1
  have := X a 0; have := X a 1; have := X 0 b; have := X 1 b; have := X a b
  have := hf (2*0+0) (2*1+0); have := hf (2*0+1) (2*1+1)
  omega

private lemma dg_crit {n} (hn : 0 < n) : Erdos917.IsKCritical (dg n) 6 := by
  have hc : (dg n).chromaticNumber = (6 : ℕ) :=
    (chromaticNumber_eq_iff_colorable_not_colorable (n := 5)).2
      ⟨col (fun x => 3*(x.1%2) + if x.1/2 = 2*n then 2 else x.1/2%2) (fun _ => by split_ifs <;> omega)
        fun h => by simp [dg, Fin.ext_iff] at h; split_ifs <;> omega,
       fun ⟨c⟩ => nc hn (fun k => if h : k < 4*n+2 then c ⟨k,h⟩ else 0) fun i j ⟨hi, hj, hij, h⟩ => by
        simp only [dif_pos hi, dif_pos hj]
        exact c.valid (by simp [dg, Fin.ext_iff]; omega)⟩
  have L : ∀ {V : Type} {H : SimpleGraph V}, H.Colorable 5 → H.chromaticNumber < (dg n).chromaticNumber :=
    fun h => h.chromaticNumber_le.trans_lt (by rw [hc]; norm_num)
  refine ⟨⟨hc, fun v => ?_⟩, fun e he => ?_⟩
  · have hvw : (dg n).Adj v ⟨1 - v%2, by omega⟩ := by simp [dg, Fin.ext_iff]; omega
    exact (L (col (fun x => g n v _ x.1) (fun _ => glt) fun h => by
      exact gp hn hvw h.2.2 (by simp_all))).trans_eq (chromaticNumber_congr Subgraph.topIso).symm
  · induction e using Sym2.ind
    exact L (col (fun x => g n _ _ x) (fun _ => glt) fun h => (deleteEdges_adj.1 h).elim (gp hn he))

private lemma dg_edges {n} (hn : 0 < n) : (2*n+1)*(2*n+3) ≤ (dg n).edgeSet.ncard := by
  refine (?_ : _ = Nat.card (Fin (2*n+1) × Fin (2*n+3))).trans_le
    (Nat.card_le_card_of_injective (β := (dg n).edgeSet) (fun p => ⟨s(⟨2*p.1+(p.2-2*n-1), by omega⟩,
      ⟨if p.2.1 ≤ 2*n then 2*p.2+1 else if p.1.1 < 2*n then 2*p.1+(p.2-2*n-1)+2 else p.2-2*n-1,
        by split_ifs <;> omega⟩), by simp [dg, Fin.ext_iff]; split_ifs <;> omega⟩) ?_)
  · simp
  · rintro p q h
    simp [Fin.ext_iff, Prod.ext_iff] at h ⊢
    split_ifs at h <;> omega

/-- Hajos join of a graph `G` on `Fin m` (with edge `u - v`) with `K_6`, adding 5 vertices
`m` (adjacent to `v` and `{m+1..m+4}`) and `m+1..m+4` (adjacent to `u` and pairwise). -/
private def hajosK6 {m : ℕ} (G : SimpleGraph (Fin m)) (u v : Fin m) : SimpleGraph (Fin (m + 5)) :=
  SimpleGraph.fromRel fun a b =>
    if ha : a.1 < m then
      if hb : b.1 < m then
        G.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ ∧ s((⟨a.1, ha⟩ : Fin m), ⟨b.1, hb⟩) ≠ s(u, v)
      else if b.1 = m then a.1 = v.1
      else a.1 = u.1
    else
      if _hb : b.1 < m then False
      else a.1 ≠ b.1

private lemma hajosK6_adj_iff {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (a b : Fin (m + 5)) :
    (hajosK6 G u v).Adj a b ↔
      (∃ (ha : a.1 < m) (hb : b.1 < m),
        G.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ ∧ s((⟨a.1, ha⟩ : Fin m), ⟨b.1, hb⟩) ≠ s(u, v)) ∨
      (a.1 = v.1 ∧ b.1 = m) ∨ (b.1 = v.1 ∧ a.1 = m) ∨
      (a.1 = u.1 ∧ m < b.1) ∨ (b.1 = u.1 ∧ m < a.1) ∨
      (m ≤ a.1 ∧ m ≤ b.1 ∧ a.1 ≠ b.1) := by
  simp only [hajosK6, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
      · simp only [ha, hb, ↓reduceDIte] at h
        exact Or.inl ⟨ha, hb, h⟩
      · simp only [ha, hb, ↓reduceDIte] at h
        by_cases hbm : b.1 = m
        · simp only [hbm, ↓reduceIte] at h
          exact Or.inr (Or.inl ⟨h, hbm⟩)
        · simp only [hbm, ↓reduceIte] at h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩)))
      · simp only [ha, hb, ↓reduceDIte] at h
      · simp only [ha, hb, ↓reduceDIte] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h⟩))))
    · by_cases hb : b.1 < m <;> by_cases ha : a.1 < m
      · simp only [hb, ha, ↓reduceDIte] at h
        refine Or.inl ⟨ha, hb, h.1.symm, ?_⟩
        rw [Sym2.eq_swap]; exact h.2
      · simp only [hb, ha, ↓reduceDIte] at h
        by_cases ham : a.1 = m
        · simp only [ham, ↓reduceIte] at h
          exact Or.inr (Or.inr (Or.inl ⟨h, ham⟩))
        · simp only [ham, ↓reduceIte] at h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))))
      · simp only [hb, ha, ↓reduceDIte] at h
      · simp only [hb, ha, ↓reduceDIte] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h.symm⟩))))
  · rintro (⟨ha, hb, hadj, hneq⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb, hne⟩)
    · refine ⟨fun heq => hadj.ne (Fin.ext (by simpa [Fin.ext_iff] using heq)), Or.inl ?_⟩
      simp only [ha, hb, ↓reduceDIte]; exact ⟨hadj, hneq⟩
    · refine ⟨fun heq => by have := v.2; have := congrArg Fin.val heq; omega, Or.inl ?_⟩
      have ha' : a.1 < m := by have := v.2; omega
      have hb' : ¬ b.1 < m := by omega
      simp only [ha', hb, lt_irrefl, ↓reduceDIte, ↓reduceIte]; exact ha
    · refine ⟨fun heq => by have := v.2; have := congrArg Fin.val heq; omega, Or.inr ?_⟩
      have hb' : b.1 < m := by have := v.2; omega
      have ha' : ¬ a.1 < m := by omega
      simp only [hb', ha, lt_irrefl, ↓reduceDIte, ↓reduceIte]; exact hb
    · refine ⟨fun heq => by have := u.2; have := congrArg Fin.val heq; omega, Or.inl ?_⟩
      have ha' : a.1 < m := by have := u.2; omega
      have hb' : ¬ b.1 < m := by omega
      have hbm : b.1 ≠ m := by omega
      simp only [ha', hb', hbm, ↓reduceDIte, ↓reduceIte]; exact ha
    · refine ⟨fun heq => by have := u.2; have := congrArg Fin.val heq; omega, Or.inr ?_⟩
      have hb' : b.1 < m := by have := u.2; omega
      have ha' : ¬ a.1 < m := by omega
      have ham : a.1 ≠ m := by omega
      simp only [hb', ha', ham, ↓reduceDIte, ↓reduceIte]; exact hb
    · refine ⟨fun heq => hne (congrArg Fin.val heq), Or.inl ?_⟩
      have ha' : ¬ a.1 < m := by omega
      have hb' : ¬ b.1 < m := by omega
      simp only [ha', hb', ↓reduceDIte]; exact hne

private lemma colorable5_of_lt_6 {V : Type} {H : SimpleGraph V}
    (h : H.chromaticNumber < (6 : ℕ)) : H.Colorable 5 := by
  cases hχ : H.chromaticNumber with
  | top => simp [hχ] at h
  | coe k =>
    rw [hχ] at h
    have hk : k < 6 := Nat.cast_lt.mp h
    have hle : H.chromaticNumber ≤ (5 : ℕ) := by
      rw [hχ]; exact Nat.cast_le.mpr (by omega)
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle

private lemma hajosK6_not_colorable5 {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (hG6 : G.chromaticNumber = (6 : ℕ)) : ¬ (hajosK6 G u v).Colorable 5 := by
  rintro ⟨c⟩
  have hnotG : ¬ G.Colorable 5 := fun h => by
    have := h.chromaticNumber_le; rw [hG6] at this; norm_num at this
  have hne_uw : ∀ j : Fin 4,
      c ⟨u.1, by omega⟩ ≠ c ⟨m + 1 + j.1, by omega⟩ := fun j =>
    c.valid ((hajosK6_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)))))
  have hne_ww : ∀ j1 j2 : Fin 4, j1 ≠ j2 →
      c ⟨m + 1 + j1.1, by omega⟩ ≠ c ⟨m + 1 + j2.1, by omega⟩ := fun j1 j2 h =>
    c.valid ((hajosK6_adj_iff _ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; intro he; exact h (Fin.ext (by omega))⟩))))))
  have hne_0w : ∀ j : Fin 4,
      c ⟨m, by omega⟩ ≠ c ⟨m + 1 + j.1, by omega⟩ := fun j =>
    c.valid ((hajosK6_adj_iff _ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩))))))
  have h0u : c ⟨m, by omega⟩ = c ⟨u.1, by omega⟩ := by
    have h1 := hne_uw 0; have h2 := hne_uw 1; have h3 := hne_uw 2; have h4 := hne_uw 3
    have h12 := hne_ww 0 1 (by decide); have h13 := hne_ww 0 2 (by decide); have h14 := hne_ww 0 3 (by decide)
    have h23 := hne_ww 1 2 (by decide); have h24 := hne_ww 1 3 (by decide); have h34 := hne_ww 2 3 (by decide)
    have k1 := hne_0w 0; have k2 := hne_0w 1; have k3 := hne_0w 2; have k4 := hne_0w 3
    simp only [Fin.ext_iff] at *
    omega
  have hvu : c ⟨v.1, by omega⟩ ≠ c ⟨u.1, by omega⟩ := by
    rw [← h0u]
    exact c.valid ((hajosK6_adj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  apply hnotG
  refine col (fun x : Fin m => (c ⟨x.1, by omega⟩).1) (fun x => (c ⟨x.1, by omega⟩).2) ?_
  intro a b hab
  by_cases he : s(a, b) = s(u, v)
  · rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun heq => hvu (Fin.ext heq.symm)
    · exact fun heq => hvu (Fin.ext heq)
  · have hadj : (hajosK6 G u v).Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ :=
      (hajosK6_adj_iff _ _).mpr (Or.inl ⟨a.2, b.2, hab, he⟩)
    exact fun heq => c.valid hadj (Fin.ext heq)

private lemma hajosK6_colorable6 {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (hcrit : Erdos917.IsKCritical G 6) (huv : G.Adj u v) : (hajosK6 G u v).Colorable 6 := by
  have hlt : (G.deleteEdges {s(u, v)}).chromaticNumber < (6 : ℕ) := by
    rw [← hcrit.1.1]; exact hcrit.2 s(u, v) huv
  obtain ⟨c⟩ := colorable5_of_lt_6 hlt
  let c0 := (c u).1
  refine col (fun x : Fin (m + 5) =>
    if hx : x.1 < m then (c ⟨x.1, hx⟩).1
    else if x.1 = m then 5
    else (c0 + (x.1 - m)) % 5) ?_ ?_
  · intro x; split_ifs <;> [exact lt_trans (c _).2 (by decide); omega; omega]
  · intro a b hab
    rcases (hajosK6_adj_iff a b).mp hab with
      ⟨ha, hb, hadj, hneq⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb, hne⟩
    · simp only [ha, hb, ↓reduceDIte]
      have hvalid := c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hneq⟩)
      exact fun h => hvalid (Fin.ext h)
    · have ha' : a.1 < m := by omega
      have hb' : ¬ b.1 < m := by omega
      simp only [ha', hb, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      have := (c ⟨a.1, ha'⟩).2; omega
    · have hb' : b.1 < m := by omega
      have ha' : ¬ a.1 < m := by omega
      simp only [hb', ha, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      have := (c ⟨b.1, hb'⟩).2; omega
    · have ha' : a.1 < m := by omega
      have hb' : ¬ b.1 < m := by omega
      have hbm : b.1 ≠ m := by omega
      simp only [ha', hb', hbm, ↓reduceDIte, ↓reduceIte]
      have hcu : (c ⟨a.1, ha'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext ha)
      rw [hcu]; have := (c u).2; have := b.2; omega
    · have hb' : b.1 < m := by omega
      have ha' : ¬ a.1 < m := by omega
      have ham : a.1 ≠ m := by omega
      simp only [hb', ha', ham, ↓reduceDIte, ↓reduceIte]
      have hcu : (c ⟨b.1, hb'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext hb)
      rw [hcu]; have := (c u).2; have := a.2; omega
    · have ha' : ¬ a.1 < m := by omega
      have hb' : ¬ b.1 < m := by omega
      simp only [ha', hb', ↓reduceDIte]
      have := a.2; have := b.2; split_ifs <;> omega

private lemma hajosK6_deleteEdge_colorable5 {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (hcrit : Erdos917.IsKCritical G 6) (huv : G.Adj u v)
    (e : Sym2 (Fin (m + 5))) (he : e ∈ (hajosK6 G u v).edgeSet) :
    ((hajosK6 G u v).deleteEdges {e}).Colorable 5 := by
  have hnotG : ¬ G.Colorable 5 := fun h => by
    have := h.chromaticNumber_le; rw [hcrit.1.1] at this; norm_num at this
  induction e using Sym2.ind with | _ p q =>
  have hpq : (hajosK6 G u v).Adj p q := he
  by_cases hpm : p.1 < m ∧ q.1 < m
  · obtain ⟨hp, hq⟩ := hpm
    have hGpq : G.Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩ ∧ s((⟨p.1, hp⟩ : Fin m), ⟨q.1, hq⟩) ≠ s(u, v) := by
      rcases (hajosK6_adj_iff p q).mp hpq with ⟨_, _, h1, h2⟩ | h | h | h | h | h
      · exact ⟨h1, h2⟩
      all_goals omega
    have hlt : (G.deleteEdges {s(⟨p.1, hp⟩, ⟨q.1, hq⟩)}).chromaticNumber < (6 : ℕ) := by
      rw [← hcrit.1.1]; exact hcrit.2 _ hGpq.1
    obtain ⟨c⟩ := colorable5_of_lt_6 hlt
    have hcu_ne_cv : (c u).1 ≠ (c v).1 := by
      have hadj : (G.deleteEdges {s(⟨p.1, hp⟩, ⟨q.1, hq⟩)}).Adj u v :=
        SimpleGraph.deleteEdges_adj.mpr ⟨huv, hGpq.2.symm⟩
      exact fun heq => c.valid hadj (Fin.ext heq)
    let c0 := (c u).1
    refine col (fun x : Fin (m + 5) =>
      if hx : x.1 < m then (c ⟨x.1, hx⟩).1
      else (c0 + (x.1 - m)) % 5) ?_ ?_
    · intro x; split_ifs <;> [exact (c _).2; omega]
    · intro a b hab
      obtain ⟨habH, habne⟩ := SimpleGraph.deleteEdges_adj.mp hab
      rcases (hajosK6_adj_iff a b).mp habH with
        ⟨ha, hb, hadj, _⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb, hne⟩
      · simp only [ha, hb, ↓reduceDIte]
        have hneG : s((⟨a.1, ha⟩ : Fin m), ⟨b.1, hb⟩) ≠ s(⟨p.1, hp⟩, ⟨q.1, hq⟩) := by
          intro h; apply habne
          rw [Sym2.eq_iff] at h
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext (by simpa [Fin.ext_iff] using h1), Fin.ext (by simpa [Fin.ext_iff] using h2)⟩
          · exact Or.inr ⟨Fin.ext (by simpa [Fin.ext_iff] using h1), Fin.ext (by simpa [Fin.ext_iff] using h2)⟩
        exact fun heq => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hneG⟩) (Fin.ext heq)
      · have ha' : a.1 < m := by omega
        have hb' : ¬ b.1 < m := by omega
        simp only [ha', hb, lt_irrefl, ↓reduceDIte]
        have hcv : (c ⟨a.1, ha'⟩).1 = (c v).1 := congrArg (fun z => (c z).1) (Fin.ext ha)
        rw [hcv]; have := (c u).2; omega
      · have hb' : b.1 < m := by omega
        have ha' : ¬ a.1 < m := by omega
        simp only [hb', ha, lt_irrefl, ↓reduceDIte]
        have hcv : (c ⟨b.1, hb'⟩).1 = (c v).1 := congrArg (fun z => (c z).1) (Fin.ext hb)
        rw [hcv]; have := (c u).2; omega
      · have ha' : a.1 < m := by omega
        have hb' : ¬ b.1 < m := by omega
        simp only [ha', hb', ↓reduceDIte]
        have hcu : (c ⟨a.1, ha'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext ha)
        rw [hcu]; have := (c u).2; have := b.2; omega
      · have hb' : b.1 < m := by omega
        have ha' : ¬ a.1 < m := by omega
        simp only [hb', ha', ↓reduceDIte]
        have hcu : (c ⟨b.1, hb'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext hb)
        rw [hcu]; have := (c u).2; have := a.2; omega
      · have ha' : ¬ a.1 < m := by omega
        have hb' : ¬ b.1 < m := by omega
        simp only [ha', hb', ↓reduceDIte]
        have := a.2; have := b.2; omega
  · have hlt : (G.deleteEdges {s(u, v)}).chromaticNumber < (6 : ℕ) := by
      rw [← hcrit.1.1]; exact hcrit.2 s(u, v) huv
    obtain ⟨c⟩ := colorable5_of_lt_6 hlt
    have hcuv : (c u).1 = (c v).1 := by
      by_contra hne
      apply hnotG
      refine col (fun x : Fin m => (c x).1) (fun x => (c x).2) ?_
      intro a b hab
      by_cases he' : s(a, b) = s(u, v)
      · rw [Sym2.eq_iff] at he'
        rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact Ne.symm hne]
      · exact fun heq => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hab, he'⟩) (Fin.ext heq)
    let c0 := (c u).1
    have hc0 : c0 < 5 := (c u).2
    rcases (hajosK6_adj_iff p q).mp hpq with
      ⟨hp, hq, _, _⟩ | ⟨hpv, hqm⟩ | ⟨hqv, hpm'⟩ | ⟨hpu, hqm⟩ | ⟨hqu, hpm'⟩ | ⟨hpm', hqm', hpqne⟩
    · exact absurd ⟨hp, hq⟩ hpm
    · refine col (fun x : Fin (m + 5) =>
        if hx : x.1 < m then (c ⟨x.1, hx⟩).1 else (c0 + (x.1 - m)) % 5) ?_ ?_
      · intro x; split_ifs <;> [exact (c _).2; omega]
      · intro a b hab
        obtain ⟨habH, habne⟩ := SimpleGraph.deleteEdges_adj.mp hab
        rcases (hajosK6_adj_iff a b).mp habH with
          ⟨ha, hb, hadj, hne⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb, hne⟩
        · simp only [ha, hb, ↓reduceDIte]
          exact fun heq => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩) (Fin.ext heq)
        · exact absurd (by rw [Set.mem_singleton_iff, Sym2.eq_iff]; left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩) habne
        · exact absurd (by rw [Set.mem_singleton_iff, Sym2.eq_iff]; right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩) habne
        · have ha' : a.1 < m := by omega
          have hb' : ¬ b.1 < m := by omega
          simp only [ha', hb', ↓reduceDIte]
          have hcu : (c ⟨a.1, ha'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext ha)
          rw [hcu]; have := b.2; omega
        · have hb' : b.1 < m := by omega
          have ha' : ¬ a.1 < m := by omega
          simp only [hb', ha', ↓reduceDIte]
          have hcu : (c ⟨b.1, hb'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext hb)
          rw [hcu]; have := a.2; omega
        · have ha' : ¬ a.1 < m := by omega
          have hb' : ¬ b.1 < m := by omega
          simp only [ha', hb', ↓reduceDIte]
          have := a.2; have := b.2; omega
    · refine col (fun x : Fin (m + 5) =>
        if hx : x.1 < m then (c ⟨x.1, hx⟩).1 else (c0 + (x.1 - m)) % 5) ?_ ?_
      · intro x; split_ifs <;> [exact (c _).2; omega]
      · intro a b hab
        obtain ⟨habH, habne⟩ := SimpleGraph.deleteEdges_adj.mp hab
        rcases (hajosK6_adj_iff a b).mp habH with
          ⟨ha, hb, hadj, hne⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb, hne⟩
        · simp only [ha, hb, ↓reduceDIte]
          exact fun heq => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩) (Fin.ext heq)
        · exact absurd (by rw [Set.mem_singleton_iff, Sym2.eq_iff]; right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩) habne
        · exact absurd (by rw [Set.mem_singleton_iff, Sym2.eq_iff]; left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩) habne
        · have ha' : a.1 < m := by omega
          have hb' : ¬ b.1 < m := by omega
          simp only [ha', hb', ↓reduceDIte]
          have hcu : (c ⟨a.1, ha'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext ha)
          rw [hcu]; have := b.2; omega
        · have hb' : b.1 < m := by omega
          have ha' : ¬ a.1 < m := by omega
          simp only [hb', ha', ↓reduceDIte]
          have hcu : (c ⟨b.1, hb'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext hb)
          rw [hcu]; have := a.2; omega
        · have ha' : ¬ a.1 < m := by omega
          have hb' : ¬ b.1 < m := by omega
          simp only [ha', hb', ↓reduceDIte]
          have := a.2; have := b.2; omega
    · let k := q.1 - m
      have hk : 1 ≤ k ∧ k ≤ 4 := by have := q.2; omega
      refine col (fun x : Fin (m + 5) =>
        if hx : x.1 < m then (c ⟨x.1, hx⟩).1
        else if x.1 = m then (c0 + k) % 5
        else if x.1 = m + k then c0
        else (c0 + (x.1 - m)) % 5) ?_ ?_
      · intro x; split_ifs <;> [exact (c _).2; omega; omega; omega]
      · intro a b hab
        obtain ⟨habH, habne⟩ := SimpleGraph.deleteEdges_adj.mp hab
        rcases (hajosK6_adj_iff a b).mp habH with
          ⟨ha, hb, hadj, hne⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb, hne⟩
        · simp only [ha, hb, ↓reduceDIte]
          exact fun heq => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩) (Fin.ext heq)
        · have ha' : a.1 < m := by omega
          have hb' : ¬ b.1 < m := by omega
          simp only [ha', hb, lt_irrefl, ↓reduceDIte, ↓reduceIte]
          have hcv : (c ⟨a.1, ha'⟩).1 = c0 := (congrArg (fun z => (c z).1) (Fin.ext ha)).trans hcuv.symm
          rw [hcv]; omega
        · have hb' : b.1 < m := by omega
          have ha' : ¬ a.1 < m := by omega
          simp only [hb', ha, lt_irrefl, ↓reduceDIte, ↓reduceIte]
          have hcv : (c ⟨b.1, hb'⟩).1 = c0 := (congrArg (fun z => (c z).1) (Fin.ext hb)).trans hcuv.symm
          rw [hcv]; omega
        · have ha' : a.1 < m := by omega
          have hb' : ¬ b.1 < m := by omega
          have hbm : b.1 ≠ m := by omega
          have hbk : b.1 ≠ m + k := by
            intro h; apply habne; rw [Set.mem_singleton_iff, Sym2.eq_iff]; left
            exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          simp only [ha', hb', hbm, hbk, ↓reduceDIte, ↓reduceIte]
          have hcu : (c ⟨a.1, ha'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext ha)
          rw [hcu]; have := b.2; omega
        · have hb' : b.1 < m := by omega
          have ha' : ¬ a.1 < m := by omega
          have ham : a.1 ≠ m := by omega
          have hak : a.1 ≠ m + k := by
            intro h; apply habne; rw [Set.mem_singleton_iff, Sym2.eq_iff]; right
            exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          simp only [hb', ha', ham, hak, ↓reduceDIte, ↓reduceIte]
          have hcu : (c ⟨b.1, hb'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext hb)
          rw [hcu]; have := a.2; omega
        · have ha' : ¬ a.1 < m := by omega
          have hb' : ¬ b.1 < m := by omega
          simp only [ha', hb', ↓reduceDIte]
          have := a.2; have := b.2; split_ifs <;> omega
    · let k := p.1 - m
      have hk : 1 ≤ k ∧ k ≤ 4 := by have := p.2; omega
      refine col (fun x : Fin (m + 5) =>
        if hx : x.1 < m then (c ⟨x.1, hx⟩).1
        else if x.1 = m then (c0 + k) % 5
        else if x.1 = m + k then c0
        else (c0 + (x.1 - m)) % 5) ?_ ?_
      · intro x; split_ifs <;> [exact (c _).2; omega; omega; omega]
      · intro a b hab
        obtain ⟨habH, habne⟩ := SimpleGraph.deleteEdges_adj.mp hab
        rcases (hajosK6_adj_iff a b).mp habH with
          ⟨ha, hb, hadj, hne⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb, hne⟩
        · simp only [ha, hb, ↓reduceDIte]
          exact fun heq => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩) (Fin.ext heq)
        · have ha' : a.1 < m := by omega
          have hb' : ¬ b.1 < m := by omega
          simp only [ha', hb, lt_irrefl, ↓reduceDIte, ↓reduceIte]
          have hcv : (c ⟨a.1, ha'⟩).1 = c0 := (congrArg (fun z => (c z).1) (Fin.ext ha)).trans hcuv.symm
          rw [hcv]; omega
        · have hb' : b.1 < m := by omega
          have ha' : ¬ a.1 < m := by omega
          simp only [hb', ha, lt_irrefl, ↓reduceDIte, ↓reduceIte]
          have hcv : (c ⟨b.1, hb'⟩).1 = c0 := (congrArg (fun z => (c z).1) (Fin.ext hb)).trans hcuv.symm
          rw [hcv]; omega
        · have ha' : a.1 < m := by omega
          have hb' : ¬ b.1 < m := by omega
          have hbm : b.1 ≠ m := by omega
          have hbk : b.1 ≠ m + k := by
            intro h; apply habne; rw [Set.mem_singleton_iff, Sym2.eq_iff]; right
            exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          simp only [ha', hb', hbm, hbk, ↓reduceDIte, ↓reduceIte]
          have hcu : (c ⟨a.1, ha'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext ha)
          rw [hcu]; have := b.2; omega
        · have hb' : b.1 < m := by omega
          have ha' : ¬ a.1 < m := by omega
          have ham : a.1 ≠ m := by omega
          have hak : a.1 ≠ m + k := by
            intro h; apply habne; rw [Set.mem_singleton_iff, Sym2.eq_iff]; left
            exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          simp only [hb', ha', ham, hak, ↓reduceDIte, ↓reduceIte]
          have hcu : (c ⟨b.1, hb'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext hb)
          rw [hcu]; have := a.2; omega
        · have ha' : ¬ a.1 < m := by omega
          have hb' : ¬ b.1 < m := by omega
          simp only [ha', hb', ↓reduceDIte]
          have := a.2; have := b.2; split_ifs <;> omega
    · by_cases hp0 : p.1 = m ∨ q.1 = m
      · let k := if p.1 = m then q.1 - m else p.1 - m
        have hkdef : (p.1 = m ∧ k = q.1 - m) ∨ (q.1 = m ∧ k = p.1 - m) := by
          dsimp [k]
          rcases hp0 with h | h
          · exact Or.inl ⟨h, by simp [h]⟩
          · exact Or.inr ⟨h, by simp [show p.1 ≠ m by omega]⟩
        have hk : 1 ≤ k ∧ k ≤ 4 := by
          have := p.2; have := q.2
          rcases hkdef with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        refine col (fun x : Fin (m + 5) =>
          if hx : x.1 < m then (c ⟨x.1, hx⟩).1
          else if x.1 = m then (c0 + k) % 5
          else (c0 + (x.1 - m)) % 5) ?_ ?_
        · intro x; split_ifs <;> [exact (c _).2; omega; omega]
        · intro a b hab
          obtain ⟨habH, habne⟩ := SimpleGraph.deleteEdges_adj.mp hab
          rcases (hajosK6_adj_iff a b).mp habH with
            ⟨ha, hb, hadj, hne⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb, hne⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact fun heq => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩) (Fin.ext heq)
          · have ha' : a.1 < m := by omega
            have hb' : ¬ b.1 < m := by omega
            simp only [ha', hb, lt_irrefl, ↓reduceDIte, ↓reduceIte]
            have hcv : (c ⟨a.1, ha'⟩).1 = c0 := (congrArg (fun z => (c z).1) (Fin.ext ha)).trans hcuv.symm
            rw [hcv]; omega
          · have hb' : b.1 < m := by omega
            have ha' : ¬ a.1 < m := by omega
            simp only [hb', ha, lt_irrefl, ↓reduceDIte, ↓reduceIte]
            have hcv : (c ⟨b.1, hb'⟩).1 = c0 := (congrArg (fun z => (c z).1) (Fin.ext hb)).trans hcuv.symm
            rw [hcv]; omega
          · have ha' : a.1 < m := by omega
            have hb' : ¬ b.1 < m := by omega
            have hbm : b.1 ≠ m := by omega
            simp only [ha', hb', hbm, ↓reduceDIte, ↓reduceIte]
            have hcu : (c ⟨a.1, ha'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext ha)
            rw [hcu]; have := b.2; omega
          · have hb' : b.1 < m := by omega
            have ha' : ¬ a.1 < m := by omega
            have ham : a.1 ≠ m := by omega
            simp only [hb', ha', ham, ↓reduceDIte, ↓reduceIte]
            have hcu : (c ⟨b.1, hb'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext hb)
            rw [hcu]; have := a.2; omega
          · have ha' : ¬ a.1 < m := by omega
            have hb' : ¬ b.1 < m := by omega
            simp only [ha', hb', ↓reduceDIte]
            have hne_mk : ¬ ((a.1 = m ∧ b.1 = m + k) ∨ (b.1 = m ∧ a.1 = m + k)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply habne <;> rw [Set.mem_singleton_iff, Sym2.eq_iff]
              · rcases hkdef with ⟨hp0', hk'⟩ | ⟨hq0', hk'⟩
                · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
                · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
              · rcases hkdef with ⟨hp0', hk'⟩ | ⟨hq0', hk'⟩
                · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
                · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            have := a.2; have := b.2; split_ifs <;> omega
      · let k1 := p.1 - m
        let k2 := q.1 - m
        have hk : 1 ≤ k1 ∧ k1 ≤ 4 ∧ 1 ≤ k2 ∧ k2 ≤ 4 ∧ k1 ≠ k2 := by
          have := p.2; have := q.2; omega
        refine col (fun x : Fin (m + 5) =>
          if hx : x.1 < m then (c ⟨x.1, hx⟩).1
          else if x.1 = m then (c0 + k1) % 5
          else if x.1 = m + k1 then (c0 + k2) % 5
          else (c0 + (x.1 - m)) % 5) ?_ ?_
        · intro x; split_ifs <;> [exact (c _).2; omega; omega; omega]
        · intro a b hab
          obtain ⟨habH, habne⟩ := SimpleGraph.deleteEdges_adj.mp hab
          rcases (hajosK6_adj_iff a b).mp habH with
            ⟨ha, hb, hadj, hne⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb, hne⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact fun heq => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩) (Fin.ext heq)
          · have ha' : a.1 < m := by omega
            have hb' : ¬ b.1 < m := by omega
            simp only [ha', hb, lt_irrefl, ↓reduceDIte, ↓reduceIte]
            have hcv : (c ⟨a.1, ha'⟩).1 = c0 := (congrArg (fun z => (c z).1) (Fin.ext ha)).trans hcuv.symm
            rw [hcv]; omega
          · have hb' : b.1 < m := by omega
            have ha' : ¬ a.1 < m := by omega
            simp only [hb', ha, lt_irrefl, ↓reduceDIte, ↓reduceIte]
            have hcv : (c ⟨b.1, hb'⟩).1 = c0 := (congrArg (fun z => (c z).1) (Fin.ext hb)).trans hcuv.symm
            rw [hcv]; omega
          · have ha' : a.1 < m := by omega
            have hb' : ¬ b.1 < m := by omega
            have hbm : b.1 ≠ m := by omega
            simp only [ha', hb', hbm, ↓reduceDIte, ↓reduceIte]
            have hcu : (c ⟨a.1, ha'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext ha)
            rw [hcu]; have := b.2; split_ifs <;> omega
          · have hb' : b.1 < m := by omega
            have ha' : ¬ a.1 < m := by omega
            have ham : a.1 ≠ m := by omega
            simp only [hb', ha', ham, ↓reduceDIte, ↓reduceIte]
            have hcu : (c ⟨b.1, hb'⟩).1 = c0 := congrArg (fun z => (c z).1) (Fin.ext hb)
            rw [hcu]; have := a.2; split_ifs <;> omega
          · have ha' : ¬ a.1 < m := by omega
            have hb' : ¬ b.1 < m := by omega
            simp only [ha', hb', ↓reduceDIte]
            have hne_pair : ¬ ((a.1 = m + k1 ∧ b.1 = m + k2) ∨ (b.1 = m + k1 ∧ a.1 = m + k2)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply habne <;> rw [Set.mem_singleton_iff, Sym2.eq_iff]
              · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
              · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            have := a.2; have := b.2; split_ifs <;> omega

private lemma hajosK6_crit {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (hcrit : Erdos917.IsKCritical G 6) (huv : G.Adj u v) :
    Erdos917.IsKCritical (hajosK6 G u v) 6 := by
  have hc : (hajosK6 G u v).chromaticNumber = (6 : ℕ) :=
    (chromaticNumber_eq_iff_colorable_not_colorable (n := 5)).2
      ⟨hajosK6_colorable6 hcrit huv, hajosK6_not_colorable5 hcrit.1.1⟩
  have L : ∀ {V : Type} {H : SimpleGraph V}, H.Colorable 5 →
      H.chromaticNumber < (hajosK6 G u v).chromaticNumber :=
    fun h => h.chromaticNumber_le.trans_lt (by rw [hc]; norm_num)
  have hEdge : ∀ e ∈ (hajosK6 G u v).edgeSet, ((hajosK6 G u v).deleteEdges {e}).Colorable 5 :=
    hajosK6_deleteEdge_colorable5 hcrit huv
  refine ⟨⟨hc, fun x => ?_⟩, fun e he => L (hEdge e he)⟩
  have hex : ∃ y : Fin (m + 5), (hajosK6 G u v).Adj x y := by
    by_cases hxm : x.1 < m
    · by_cases hxu : x.1 = u.1
      · exact ⟨⟨m + 1, by omega⟩, (hajosK6_adj_iff _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxu, by dsimp; omega⟩))))⟩
      · by_cases hxv : x.1 = v.1
        · exact ⟨⟨m, by omega⟩, (hajosK6_adj_iff _ _).mpr (Or.inr (Or.inl ⟨hxv, rfl⟩))⟩
        · by_contra hno
          push Not at hno
          have hnoG : ∀ y : Fin m, ¬ G.Adj ⟨x.1, hxm⟩ y := by
            intro y hy
            have hneq : s((⟨x.1, hxm⟩ : Fin m), y) ≠ s(u, v) := by
              intro heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxu (congrArg Fin.val h1)
              · exact hxv (congrArg Fin.val h1)
            exact hno ⟨y.1, by omega⟩ ((hajosK6_adj_iff _ _).mpr (Or.inl ⟨hxm, y.2, hy, hneq⟩))
          have hlt : ((⊤ : G.Subgraph).deleteVerts {⟨x.1, hxm⟩}).coe.chromaticNumber < (6 : ℕ) := by
            have hcv := hcrit.1.2 ⟨x.1, hxm⟩
            change ((⊤ : G.Subgraph).deleteVerts {⟨x.1, hxm⟩}).coe.chromaticNumber <
              (⊤ : G.Subgraph).coe.chromaticNumber at hcv
            rw [chromaticNumber_congr Subgraph.topIso, hcrit.1.1] at hcv
            exact hcv
          obtain ⟨c⟩ := colorable5_of_lt_6 hlt
          have hG5 : G.Colorable 5 := by
            refine col (fun z : Fin m =>
              if hz : z = ⟨x.1, hxm⟩ then 0
              else (c ⟨z, by simp [hz]⟩).1) ?_ ?_
            · intro z; split_ifs <;> [omega; exact (c _).2]
            · intro a b hab
              have ha : a ≠ ⟨x.1, hxm⟩ := fun h => hnoG b (h ▸ hab)
              have hb : b ≠ ⟨x.1, hxm⟩ := fun h => hnoG a (h ▸ hab.symm)
              simp only [ha, hb, ↓reduceDIte]
              have hsub : ((⊤ : G.Subgraph).deleteVerts {⟨x.1, hxm⟩}).coe.Adj
                  ⟨a, by simp [ha]⟩ ⟨b, by simp [hb]⟩ := ⟨by simp [ha], by simp [hb], hab⟩
              exact fun heq => c.valid hsub (Fin.ext heq)
          have := hG5.chromaticNumber_le; rw [hcrit.1.1] at this; norm_num at this
    · by_cases hxm0 : x.1 = m
      · exact ⟨⟨m + 1, by omega⟩, (hajosK6_adj_iff _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; omega, by dsimp; omega⟩)))))⟩
      · exact ⟨⟨m, by omega⟩, (hajosK6_adj_iff _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; omega, by dsimp; omega⟩)))))⟩
  obtain ⟨y, hxy⟩ := hex
  obtain ⟨c⟩ := hEdge s(x, y) hxy
  refine (L (col (fun z => (c z.1).1) (fun z => (c z.1).2) ?_)).trans_eq
    (chromaticNumber_congr Subgraph.topIso).symm
  intro a b hab
  have ha : a.1 ≠ x := by simpa using a.2
  have hb : b.1 ≠ x := by simpa using b.2
  have hne : s(a.1, b.1) ≠ s(x, y) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact ha h1; exact hb h2]
  exact fun heq => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hab.2.2, hne⟩) (Fin.ext heq)

private lemma hajosK6_edges_le {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m} :
    G.edgeSet.ncard ≤ (hajosK6 G u v).edgeSet.ncard := by
  let liftE : Sym2 (Fin m) → Sym2 (Fin (m + 5)) :=
    Sym2.map (fun x : Fin m => ⟨x.1, by omega⟩)
  let f : G.edgeSet → (hajosK6 G u v).edgeSet := fun e =>
    if he : e.1 = s(u, v) then
      ⟨s(⟨v.1, by omega⟩, ⟨m, by omega⟩),
        (hajosK6_adj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    else
      ⟨liftE e.1, by
        rcases e with ⟨e, hmem⟩
        induction e using Sym2.ind with | _ a b =>
        exact (hajosK6_adj_iff _ _).mpr (Or.inl ⟨a.2, b.2, hmem, he⟩)⟩
  have hinj : Function.Injective f := by
    intro e1 e2 heq
    have heq' : (f e1).1 = (f e2).1 := congrArg Subtype.val heq
    by_cases h1 : e1.1 = s(u, v) <;> by_cases h2 : e2.1 = s(u, v)
    · exact Subtype.ext (h1.trans h2.symm)
    · simp only [f, h1, h2, ↓reduceDIte] at heq'
      rcases e2 with ⟨e2, _⟩
      induction e2 using Sym2.ind with | _ a b =>
      simp only [liftE, Sym2.map_mk, Sym2.eq_iff, Fin.ext_iff] at heq'
      have := a.2; have := b.2; omega
    · simp only [f, h1, h2, ↓reduceDIte] at heq'
      rcases e1 with ⟨e1, _⟩
      induction e1 using Sym2.ind with | _ a b =>
      simp only [liftE, Sym2.map_mk, Sym2.eq_iff, Fin.ext_iff] at heq'
      have := a.2; have := b.2; omega
    · simp only [f, h1, h2, ↓reduceDIte] at heq'
      apply Subtype.ext
      have hinjMap : Function.Injective (fun x : Fin m => (⟨x.1, by omega⟩ : Fin (m + 5))) := by
        intro x y h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
      exact Sym2.map.injective hinjMap heq'
  have hcard := Nat.card_le_card_of_injective f hinj
  simpa only [Nat.card_coe_set_eq] using hcard

private lemma iter_hajosK6 {m : ℕ} (r : ℕ) (G : SimpleGraph (Fin m))
    (hcrit : Erdos917.IsKCritical G 6) :
    ∃ H : SimpleGraph (Fin (m + 5 * r)),
      Erdos917.IsKCritical H 6 ∧ G.edgeSet.ncard ≤ H.edgeSet.ncard := by
  induction r with
  | zero => exact ⟨G, hcrit, le_rfl⟩
  | succ r ih =>
    obtain ⟨H, hHcrit, hHedges⟩ := ih
    have hexEdge : ∃ a b : Fin (m + 5 * r), H.Adj a b := by
      by_contra hno
      push Not at hno
      have hH5 : H.Colorable 5 := col (fun _ => 0) (fun _ => by omega) (fun h => (hno _ _ h).elim)
      have := hH5.chromaticNumber_le; rw [hHcrit.1.1] at this; norm_num at this
    obtain ⟨a, b, hab⟩ := hexEdge
    rw [show m + 5 * (r + 1) = m + 5 * r + 5 by ring]
    exact ⟨hajosK6 H a b, hajosK6_crit hHcrit hab, hHedges.trans hajosK6_edges_le⟩

private lemma f6_lower {n : ℕ} (hn : 21 ≤ n) :
    (n - 15) * (n - 11) ≤ 4 * Erdos917.f 6 n := by
  let r := (n + 2) % 4
  have hr : r ≤ 3 := by omega
  let k := (n - 5 * r - 2) / 4
  have hkpos : 0 < k := by omega
  have hnk : n = (4 * k + 2) + 5 * r := by omega
  obtain ⟨H, hHcrit, hHedges⟩ := iter_hajosK6 r (dg k) (dg_crit hkpos)
  have hf : H.edgeSet.ncard ≤ Erdos917.f 6 n := by
    have h1 : H.edgeSet.ncard ≤ Erdos917.f 6 ((4 * k + 2) + 5 * r) :=
      Erdos917.edgeSet_ncard_le_f hHcrit
    rwa [congrArg (Erdos917.f 6) hnk]
  have hedge : (2 * k + 1) * (2 * k + 3) ≤ Erdos917.f 6 n :=
    (dg_edges hkpos).trans (hHedges.trans hf)
  have h4 : (4 * k + 2) * (4 * k + 6) = 4 * ((2 * k + 1) * (2 * k + 3)) := by ring
  have hle1 : n - 15 ≤ 4 * k + 2 := by omega
  have hle2 : n - 11 ≤ 4 * k + 6 := by omega
  calc (n - 15) * (n - 11) ≤ (4 * k + 2) * (4 * k + 6) := Nat.mul_le_mul hle1 hle2
    _ = 4 * ((2 * k + 1) * (2 * k + 3)) := h4
    _ ≤ 4 * Erdos917.f 6 n := Nat.mul_le_mul_left 4 hedge

theorem H2_proof : OMA.R_Erdos917_erdos_917_parts_ii_R2.H2 := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (7 / ε)
  refine Filter.eventually_atTop.mpr ⟨max 21 M, fun n hn => ?_⟩
  have hn21 : 21 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_right _ _) hn
  have hlow : ((n - 15 : ℕ) : ℝ) * ((n - 11 : ℕ) : ℝ) ≤ 4 * (Erdos917.f 6 n : ℝ) := by
    exact_mod_cast f6_lower hn21
  have h15 : ((n - 15 : ℕ) : ℝ) = (n : ℝ) - 15 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h11 : ((n - 11 : ℕ) : ℝ) = (n : ℝ) - 11 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [h15, h11] at hlow
  have h7lt : (7 : ℝ) < ε * (n : ℝ) := by
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
    have h7div : 7 / ε < (n : ℝ) := lt_of_lt_of_le hM hMn
    linarith [(div_lt_iff₀ hε).mp h7div]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

end Erdos917R2H2

theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R2.H2 :=
  Erdos917R2H2.H2_proof
