import OMAStatements.S_mo_511411

namespace OMA.P_mo_511411

private abbrev PetVert := {s : Finset (Fin 5) // s.card = 2}

private abbrev PetAdj (u v : PetVert) : Prop := Disjoint u.1 v.1

private lemma petAdj_symm {u v : PetVert} (h : PetAdj u v) : PetAdj v u := h.symm

private lemma petAdj_irrefl (u : PetVert) : ¬ PetAdj u u := by
  intro h
  have h0 : u.1 = ∅ := Disjoint.eq_bot_of_self h
  have := u.2; rw [h0] at this; simp at this

private lemma pet_no_four_cycle {a b c d : PetVert} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : PetAdj a b) (hbc : PetAdj b c) (hcd : PetAdj c d) (hda : PetAdj d a) : False := by
  have ha_sub : a.1 ⊆ b.1ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hab
  have hc_sub : c.1 ⊆ b.1ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hbc.symm
  have hac_sub : a.1 ∪ c.1 ⊆ b.1ᶜ := Finset.union_subset ha_sub hc_sub
  have hbc_card : b.1ᶜ.card = 3 := by
    rw [Finset.card_compl, Fintype.card_fin, b.2]
  have hac_lt : a.1.card < (a.1 ∪ c.1).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_union_left, fun heq => hac (Subtype.ext ?_)⟩
    have hc_le : c.1 ⊆ a.1 := heq ▸ Finset.subset_union_right
    exact (Finset.eq_of_subset_of_card_le hc_le (by rw [a.2, c.2])).symm
  have hac_eq : a.1 ∪ c.1 = b.1ᶜ :=
    Finset.eq_of_subset_of_card_le hac_sub (by rw [hbc_card]; have := a.2; omega)
  have hd_disj : Disjoint d.1 b.1ᶜ := by
    rw [← hac_eq, Finset.disjoint_union_right]
    exact ⟨hda, hcd.symm⟩
  have hd_sub : d.1 ⊆ b.1 := by
    have := Finset.subset_compl_iff_disjoint_right.mpr hd_disj
    simpa using this
  exact hbd (Subtype.ext (Finset.eq_of_subset_of_card_le hd_sub (by rw [b.2, d.2])).symm)

private lemma pet_unique_common_neighbor {u v : PetVert} (huv : u ≠ v) (hnadj : ¬ PetAdj u v) :
    ∃! w : PetVert, PetAdj u w ∧ PetAdj v w := by
  have hinter_pos : 0 < (u.1 ∩ v.1).card := by
    rw [Finset.card_pos]
    exact Finset.not_disjoint_iff_nonempty_inter.mp hnadj
  have hinter_lt : (u.1 ∩ v.1).card < 2 := by
    by_contra hge
    have hsub : u.1 ∩ v.1 ⊆ u.1 := Finset.inter_subset_left
    have heq1 : u.1 ∩ v.1 = u.1 := Finset.eq_of_subset_of_card_le hsub (by rw [u.2]; omega)
    have hsub2 : u.1 ⊆ v.1 := heq1 ▸ Finset.inter_subset_right
    exact huv (Subtype.ext (Finset.eq_of_subset_of_card_le hsub2 (by rw [u.2, v.2])))
  have hun_card : (u.1 ∪ v.1).card = 3 := by
    have := Finset.card_union_add_card_inter u.1 v.1
    rw [u.2, v.2] at this; omega
  have hcomp_card : (u.1 ∪ v.1)ᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hun_card]
  refine ⟨⟨(u.1 ∪ v.1)ᶜ, hcomp_card⟩, ?_, ?_⟩
  · have hdisj : Disjoint (u.1 ∪ v.1) (u.1 ∪ v.1)ᶜ := disjoint_compl_right
    rw [Finset.disjoint_union_left] at hdisj
    exact hdisj
  · intro w ⟨hw1, hw2⟩
    apply Subtype.ext
    have hdisj : Disjoint w.1 (u.1 ∪ v.1) :=
      Finset.disjoint_union_right.mpr ⟨hw1.symm, hw2.symm⟩
    have hsub : w.1 ⊆ (u.1 ∪ v.1)ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
    exact Finset.eq_of_subset_of_card_le hsub (by rw [w.2, hcomp_card])

private lemma pet_three_neighbors (u : PetVert) :
    ∃ q₁ q₂ q₃ : PetVert, q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      PetAdj u q₁ ∧ PetAdj u q₂ ∧ PetAdj u q₃ := by
  have hcard : u.1ᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, u.2]
  obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Finset.card_eq_three.mp hcard
  let q₁ : PetVert := ⟨{a, b}, Finset.card_pair hab⟩
  let q₂ : PetVert := ⟨{a, c}, Finset.card_pair hac⟩
  let q₃ : PetVert := ⟨{b, c}, Finset.card_pair hbc⟩
  have hsub : ∀ s : Finset (Fin 5), s ⊆ u.1ᶜ → Disjoint u.1 s :=
    fun s hs => (Finset.subset_compl_iff_disjoint_right.mp hs).symm
  refine ⟨q₁, q₂, q₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have : b ∈ ({a, c} : Finset (Fin 5)) := by
      have := congrArg Subtype.val h; dsimp [q₁, q₂] at this; rw [← this]; simp
    simp [hab.symm, hbc] at this
  · intro h; have : a ∈ ({b, c} : Finset (Fin 5)) := by
      have := congrArg Subtype.val h; dsimp [q₁, q₃] at this; rw [← this]; simp
    simp [hab, hac] at this
  · intro h; have : a ∈ ({b, c} : Finset (Fin 5)) := by
      have := congrArg Subtype.val h; dsimp [q₂, q₃] at this; rw [← this]; simp
    simp [hab, hac] at this
  · exact hsub _ (by rw [heq]; intro x hx; simp [q₁] at hx ⊢; tauto)
  · exact hsub _ (by rw [heq]; intro x hx; simp [q₂] at hx ⊢; tauto)
  · exact hsub _ (by rw [heq]; intro x hx; simp [q₃] at hx ⊢; tauto)

private lemma pet_card : Fintype.card PetVert = 10 := by
  have h : (Finset.univ : Finset PetVert).card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin 5))).card := by
    apply Finset.card_bij (fun (u : PetVert) _ => u.1)
    · intro u _; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, u.2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro s hs; rw [Finset.mem_powersetCard] at hs; exact ⟨⟨s, hs.2⟩, Finset.mem_univ _, rfl⟩
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  decide

private lemma pet_transitive (u v : PetVert) :
    ∃ σ : Equiv.Perm PetVert, (∀ a b, PetAdj (σ a) (σ b) ↔ PetAdj a b) ∧ σ u = v := by
  classical
  have h1 : Fintype.card {x : Fin 5 // x ∈ u.1} = Fintype.card {x : Fin 5 // x ∈ v.1} := by
    simp [u.2, v.2]
  have h2 : Fintype.card {x : Fin 5 // x ∉ u.1} = Fintype.card {x : Fin 5 // x ∉ v.1} := by
    have hu : (Finset.univ.filter (fun x : Fin 5 => x ∉ u.1)).card = 3 := by
      have := Finset.card_compl u.1; rw [Fintype.card_fin, u.2] at this
      convert this using 2; ext x; simp
    have hv : (Finset.univ.filter (fun x : Fin 5 => x ∉ v.1)).card = 3 := by
      have := Finset.card_compl v.1; rw [Fintype.card_fin, v.2] at this
      convert this using 2; ext x; simp
    simp [Fintype.card_subtype, hu, hv]
  obtain ⟨e1⟩ := Fintype.card_eq.mp h1
  obtain ⟨e2⟩ := Fintype.card_eq.mp h2
  let π : Equiv.Perm (Fin 5) :=
    (Equiv.sumCompl (· ∈ u.1)).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl (· ∈ v.1)))
  have hπ_img : u.1.map π.toEmbedding = v.1 := by
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [π, hx]
    · intro hy
      refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
      simp [π, (e1.symm ⟨y, hy⟩).2]
  let σ : Equiv.Perm PetVert :=
    { toFun := fun s => ⟨s.1.map π.toEmbedding, by simp [s.2]⟩
      invFun := fun s => ⟨s.1.map π.symm.toEmbedding, by simp [s.2]⟩
      left_inv := fun s => Subtype.ext (by ext x; simp)
      right_inv := fun s => Subtype.ext (by ext x; simp) }
  refine ⟨σ, fun a b => ?_, Subtype.ext hπ_img⟩
  change Disjoint (a.1.map π.toEmbedding) (b.1.map π.toEmbedding) ↔ Disjoint a.1 b.1
  simp only [Finset.disjoint_left, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h x hxa hxb
    exact @h (π x) ⟨x, hxa, rfl⟩ ⟨x, hxb, rfl⟩
  · intro h y hy1 hy2
    rcases hy1 with ⟨x₁, hx1, rfl⟩
    rcases hy2 with ⟨x₂, hx2, heq⟩
    have := π.injective heq
    subst this
    exact h hx1 hx2

private lemma pet_involution_has_fixed (σ : Equiv.Perm PetVert)
    (hpres : ∀ a b, PetAdj (σ a) (σ b) ↔ PetAdj a b) (hne : σ ≠ 1) (hsq : σ * σ = 1) :
    ∃ p : PetVert, σ p = p := by
  by_contra hnofix
  push_neg at hnofix
  have hinv : ∀ p, σ (σ p) = p := fun p => by
    have := congrArg (fun f : Equiv.Perm PetVert => f p) hsq
    simpa using this
  by_cases hadj_all : ∀ v : PetVert, PetAdj v (σ v)
  · let v0 : PetVert := ⟨{0, 1}, by decide⟩
    obtain ⟨q₁, q₂, q₃, h12, _, _, hq1, hq2, _⟩ := pet_three_neighbors v0
    have hex_u : ∃ u : PetVert, PetAdj v0 u ∧ u ≠ σ v0 := by
      by_cases h1 : q₁ = σ v0
      · exact ⟨q₂, hq2, h1 ▸ h12.symm⟩
      · exact ⟨q₁, hq1, h1⟩
    obtain ⟨u, hvu, hu_ne⟩ := hex_u
    have hv_ne_su : v0 ≠ σ u := fun h => hu_ne (by rw [h, hinv])
    have hu_su : PetAdj u (σ u) := hadj_all u
    have hsu_sv : PetAdj (σ u) (σ v0) := (hpres u v0).mpr hvu.symm
    have hsv_v : PetAdj (σ v0) v0 := (hadj_all v0).symm
    exact pet_no_four_cycle hv_ne_su hu_ne hvu hu_su hsu_sv hsv_v
  · push_neg at hadj_all
    obtain ⟨v, hnv⟩ := hadj_all
    obtain ⟨w, ⟨hw1, hw2⟩, huniq⟩ := pet_unique_common_neighbor (hnofix v).symm hnv
    have hsw1 : PetAdj v (σ w) := by
      rw [← hinv v]; exact (hpres (σ v) w).mpr hw2
    have hsw2 : PetAdj (σ v) (σ w) := (hpres v w).mpr hw1
    have hfix : σ w = w := huniq (σ w) ⟨hsw1, hsw2⟩
    exact hnofix w hfix

private def prodGraph : SimpleGraph (PetVert × ℤ) where
  Adj x y := (PetAdj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1))
  symm := ⟨fun x y h => by
    rcases h with ⟨hp, hz⟩ | ⟨hp, hz⟩
    · exact Or.inl ⟨hp.symm, hz.symm⟩
    · exact Or.inr ⟨hp.symm, hz.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨hp, _⟩ | ⟨_, hz⟩
    · exact petAdj_irrefl x.1 hp
    · omega⟩

private def petDist (p q : PetVert) : ℕ :=
  if p = q then 0 else if PetAdj p q then 1 else 2

private lemma petDist_le_two (p q : PetVert) : petDist p q ≤ 2 := by
  dsimp [petDist]; split_ifs <;> omega

private lemma petDist_step {p q r : PetVert} (h : PetAdj p q) :
    petDist p r ≤ 1 + petDist q r := by
  dsimp [petDist]
  by_cases hpq : p = q
  · subst hpq; exact absurd h (petAdj_irrefl p)
  · by_cases hpr : p = r
    · subst hpr; simp
    · by_cases hqr : q = r
      · subst hqr; simp [hpr, h]
      · split_ifs <;> omega

private lemma walk_dist_ge {x y : PetVert × ℤ} (w : prodGraph.Walk x y) :
    petDist x.1 y.1 + (x.2 - y.2).natAbs ≤ w.length := by
  induction w with
  | nil => simp [petDist]
  | @cons u v z h rest ih =>
    simp only [SimpleGraph.Walk.length_cons]
    rcases h with ⟨hp, hz⟩ | ⟨hp, hz⟩
    · have hps := petDist_step (r := z.1) hp
      rw [hz]
      omega
    · rw [hp]
      omega

private lemma exists_pet_walk (p q : PetVert) (n : ℤ) :
    ∃ w : prodGraph.Walk (p, n) (q, n), w.length = petDist p q := by
  by_cases hpq : p = q
  · subst hpq; exact ⟨SimpleGraph.Walk.nil, by simp [petDist]⟩
  · by_cases hadj : PetAdj p q
    · have h1 : prodGraph.Adj (p, n) (q, n) := Or.inl ⟨hadj, rfl⟩
      refine ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil, ?_⟩
      simp [petDist, hpq, hadj]
    · obtain ⟨r, ⟨hr1, hr2⟩, _⟩ := pet_unique_common_neighbor hpq hadj
      have h1 : prodGraph.Adj (p, n) (r, n) := Or.inl ⟨hr1, rfl⟩
      have h2 : prodGraph.Adj (r, n) (q, n) := Or.inl ⟨hr2.symm, rfl⟩
      refine ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), ?_⟩
      simp [petDist, hpq, hadj]

private lemma exists_int_walk (p : PetVert) :
    ∀ (d : ℕ) (n m : ℤ), (n - m).natAbs = d →
      ∃ w : prodGraph.Walk (p, n) (p, m), w.length = d
  | 0, n, m, h => by
    have : n = m := by omega
    subst this; exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | d + 1, n, m, h => by
    by_cases hlt : n < m
    · obtain ⟨w, hw⟩ := exists_int_walk p d (n + 1) m (by omega)
      have hadj : prodGraph.Adj (p, n) (p, n + 1) := Or.inr ⟨rfl, Or.inl rfl⟩
      exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩
    · obtain ⟨w, hw⟩ := exists_int_walk p d (n - 1) m (by omega)
      have hadj : prodGraph.Adj (p, n) (p, n - 1) := Or.inr ⟨rfl, Or.inr (by omega)⟩
      exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩

private lemma prodGraph_connected : prodGraph.Connected where
  preconnected x y := by
    obtain ⟨w1, _⟩ := exists_pet_walk x.1 y.1 x.2
    obtain ⟨w2, _⟩ := exists_int_walk y.1 (x.2 - y.2).natAbs x.2 y.2 rfl
    exact ⟨w1.append w2⟩
  nonempty := ⟨(⟨{0, 1}, by decide⟩, 0)⟩

private lemma prodGraph_dist (x y : PetVert × ℤ) :
    prodGraph.dist x y = petDist x.1 y.1 + (x.2 - y.2).natAbs := by
  apply le_antisymm
  · obtain ⟨w1, hw1⟩ := exists_pet_walk x.1 y.1 x.2
    obtain ⟨w2, hw2⟩ := exists_int_walk y.1 (x.2 - y.2).natAbs x.2 y.2 rfl
    calc prodGraph.dist x y ≤ (w1.append w2).length := SimpleGraph.dist_le _
      _ = w1.length + w2.length := SimpleGraph.Walk.length_append w1 w2
      _ = petDist x.1 y.1 + (x.2 - y.2).natAbs := by rw [hw1, hw2]
  · obtain ⟨w, hw⟩ := (prodGraph_connected.preconnected x y).exists_walk_length_eq_dist
    rw [← hw]; exact walk_dist_ge w

private def hasThreeSquares (u v : PetVert × ℤ) : Prop :=
  ∃ a₁ a₂ a₃ b₁ b₂ b₃ : PetVert × ℤ,
    a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
    a₁ ≠ v ∧ b₁ ≠ u ∧ prodGraph.Adj u a₁ ∧ prodGraph.Adj a₁ b₁ ∧ prodGraph.Adj b₁ v ∧
    a₂ ≠ v ∧ b₂ ≠ u ∧ prodGraph.Adj u a₂ ∧ prodGraph.Adj a₂ b₂ ∧ prodGraph.Adj b₂ v ∧
    a₃ ≠ v ∧ b₃ ≠ u ∧ prodGraph.Adj u a₃ ∧ prodGraph.Adj a₃ b₃ ∧ prodGraph.Adj b₃ v

private lemma vertical_hasThreeSquares {p : PetVert} {n m : ℤ} (h : m = n + 1 ∨ n = m + 1) :
    hasThreeSquares (p, n) (p, m) := by
  obtain ⟨q₁, q₂, q₃, h12, h13, h23, hq1, hq2, hq3⟩ := pet_three_neighbors p
  have hqp : ∀ q, PetAdj p q → q ≠ p := fun q hq heq => petAdj_irrefl p (heq ▸ hq)
  refine ⟨(q₁, n), (q₂, n), (q₃, n), (q₁, m), (q₂, m), (q₃, m),
    fun heq => h12 (congrArg Prod.fst heq),
    fun heq => h13 (congrArg Prod.fst heq),
    fun heq => h23 (congrArg Prod.fst heq),
    fun heq => hqp q₁ hq1 (congrArg Prod.fst heq),
    fun heq => hqp q₁ hq1 (congrArg Prod.fst heq),
    Or.inl ⟨hq1, rfl⟩, Or.inr ⟨rfl, h⟩, Or.inl ⟨hq1.symm, rfl⟩,
    fun heq => hqp q₂ hq2 (congrArg Prod.fst heq),
    fun heq => hqp q₂ hq2 (congrArg Prod.fst heq),
    Or.inl ⟨hq2, rfl⟩, Or.inr ⟨rfl, h⟩, Or.inl ⟨hq2.symm, rfl⟩,
    fun heq => hqp q₃ hq3 (congrArg Prod.fst heq),
    fun heq => hqp q₃ hq3 (congrArg Prod.fst heq),
    Or.inl ⟨hq3, rfl⟩, Or.inr ⟨rfl, h⟩, Or.inl ⟨hq3.symm, rfl⟩⟩

private lemma horizontal_not_hasThreeSquares {p q : PetVert} {n : ℤ} (hpq : PetAdj p q) :
    ¬ hasThreeSquares (p, n) (q, n) := by
  rintro ⟨a₁, a₂, a₃, b₁, b₂, b₃, h12, h13, h23,
    ha1v, hb1u, hua1, ha1b1, hb1v,
    ha2v, hb2u, hua2, ha2b2, hb2v,
    ha3v, hb3u, hua3, ha3b3, hb3v⟩
  have honly2 : ∀ a b : PetVert × ℤ, a ≠ (q, n) → b ≠ (p, n) →
      prodGraph.Adj (p, n) a → prodGraph.Adj a b → prodGraph.Adj b (q, n) →
      a = (p, n + 1) ∨ a = (p, n - 1) := by
    intro a b hav hbu hua hab hbv
    rcases hua with ⟨hpa, han⟩ | ⟨hpa, han⟩
    · exfalso
      have ha_ne_q : a.1 ≠ q := fun h => hav (Prod.ext h han.symm)
      rcases hab with ⟨habp, habn⟩ | ⟨habp, habn⟩
      · rcases hbv with ⟨hbqp, hbqn⟩ | ⟨hbqp, hbqn⟩
        · have hb_ne_p : b.1 ≠ p := fun h => hbu (Prod.ext h (by linarith))
          exact pet_no_four_cycle hb_ne_p.symm ha_ne_q hpa habp hbqp hpq.symm
        · omega
      · rcases hbv with ⟨_, hbqn⟩ | ⟨hbqp, _⟩
        · omega
        · exact ha_ne_q (habp.trans hbqp)
    · rcases han with h1 | h2
      · left; exact Prod.ext hpa.symm h1
      · right; exact Prod.ext hpa.symm (by omega)
  have c1 := honly2 a₁ b₁ ha1v hb1u hua1 ha1b1 hb1v
  have c2 := honly2 a₂ b₂ ha2v hb2u hua2 ha2b2 hb2v
  have c3 := honly2 a₃ b₃ ha3v hb3u hua3 ha3b3 hb3v
  rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> rcases c3 with rfl | rfl <;>
    first | exact h12 rfl | exact h13 rfl | exact h23 rfl

private lemma aut_decomp (g : Equiv.Perm (PetVert × ℤ))
    (hg : ∀ x y, prodGraph.Adj (g x) (g y) ↔ prodGraph.Adj x y) :
    ∃ (σ : Equiv.Perm PetVert) (τ : Equiv.Perm ℤ),
      (∀ a b, PetAdj (σ a) (σ b) ↔ PetAdj a b) ∧
      (∀ n : ℤ, τ (n + 1) = τ n + 1 ∨ τ n = τ (n + 1) + 1) ∧
      ∀ p n, g (p, n) = (σ p, τ n) := by
  have hsq_pres : ∀ u v, hasThreeSquares (g u) (g v) ↔ hasThreeSquares u v := by
    intro u v
    constructor
    · rintro ⟨a₁, a₂, a₃, b₁, b₂, b₃, h12, h13, h23,
        ha1v, hb1u, hua1, ha1b1, hb1v,
        ha2v, hb2u, hua2, ha2b2, hb2v,
        ha3v, hb3u, hua3, ha3b3, hb3v⟩
      refine ⟨g.symm a₁, g.symm a₂, g.symm a₃, g.symm b₁, g.symm b₂, g.symm b₃,
        fun h => h12 (g.symm.injective h),
        fun h => h13 (g.symm.injective h),
        fun h => h23 (g.symm.injective h),
        fun h => ha1v (by rw [← g.apply_symm_apply a₁, h]),
        fun h => hb1u (by rw [← g.apply_symm_apply b₁, h]),
        (hg _ _).mp (by simpa using hua1),
        (hg _ _).mp (by simpa using ha1b1),
        (hg _ _).mp (by simpa using hb1v),
        fun h => ha2v (by rw [← g.apply_symm_apply a₂, h]),
        fun h => hb2u (by rw [← g.apply_symm_apply b₂, h]),
        (hg _ _).mp (by simpa using hua2),
        (hg _ _).mp (by simpa using ha2b2),
        (hg _ _).mp (by simpa using hb2v),
        fun h => ha3v (by rw [← g.apply_symm_apply a₃, h]),
        fun h => hb3u (by rw [← g.apply_symm_apply b₃, h]),
        (hg _ _).mp (by simpa using hua3),
        (hg _ _).mp (by simpa using ha3b3),
        (hg _ _).mp (by simpa using hb3v)⟩
    · rintro ⟨a₁, a₂, a₃, b₁, b₂, b₃, h12, h13, h23,
        ha1v, hb1u, hua1, ha1b1, hb1v,
        ha2v, hb2u, hua2, ha2b2, hb2v,
        ha3v, hb3u, hua3, ha3b3, hb3v⟩
      refine ⟨g a₁, g a₂, g a₃, g b₁, g b₂, g b₃,
        fun h => h12 (g.injective h),
        fun h => h13 (g.injective h),
        fun h => h23 (g.injective h),
        fun h => ha1v (g.injective h),
        fun h => hb1u (g.injective h),
        (hg _ _).mpr hua1, (hg _ _).mpr ha1b1, (hg _ _).mpr hb1v,
        fun h => ha2v (g.injective h),
        fun h => hb2u (g.injective h),
        (hg _ _).mpr hua2, (hg _ _).mpr ha2b2, (hg _ _).mpr hb2v,
        fun h => ha3v (g.injective h),
        fun h => hb3u (g.injective h),
        (hg _ _).mpr hua3, (hg _ _).mpr ha3b3, (hg _ _).mpr hb3v⟩
  have hvert : ∀ p n m, (m = n + 1 ∨ n = m + 1) →
      (g (p, n)).1 = (g (p, m)).1 ∧ ((g (p, m)).2 = (g (p, n)).2 + 1 ∨ (g (p, n)).2 = (g (p, m)).2 + 1) := by
    intro p n m hnm
    have hadj : prodGraph.Adj (g (p, n)) (g (p, m)) := (hg _ _).mpr (Or.inr ⟨rfl, hnm⟩)
    have h3 : hasThreeSquares (g (p, n)) (g (p, m)) := (hsq_pres _ _).mpr (vertical_hasThreeSquares hnm)
    rcases hadj with ⟨hp, hz⟩ | hok
    · exfalso
      have hnot := horizontal_not_hasThreeSquares hp (n := (g (p, n)).2)
      have heq1 : g (p, n) = ((g (p, n)).1, (g (p, n)).2) := rfl
      have heq2 : g (p, m) = ((g (p, m)).1, (g (p, n)).2) := Prod.ext rfl hz.symm
      rw [heq1, heq2] at h3
      exact hnot h3
    · exact hok
  have hhoriz : ∀ p q n, PetAdj p q →
      PetAdj (g (p, n)).1 (g (q, n)).1 ∧ (g (p, n)).2 = (g (q, n)).2 := by
    intro p q n hpq
    have hadj : prodGraph.Adj (g (p, n)) (g (q, n)) := (hg _ _).mpr (Or.inl ⟨hpq, rfl⟩)
    have hnot3 : ¬ hasThreeSquares (g (p, n)) (g (q, n)) := by
      rw [hsq_pres]; exact horizontal_not_hasThreeSquares hpq
    rcases hadj with hok | ⟨hp, hz⟩
    · exact hok
    · exfalso
      have h3 := vertical_hasThreeSquares (p := (g (p, n)).1) hz
      have heq1 : g (p, n) = ((g (p, n)).1, (g (p, n)).2) := rfl
      have heq2 : g (q, n) = ((g (p, n)).1, (g (q, n)).2) := Prod.ext hp.symm rfl
      rw [heq1, heq2] at hnot3
      exact hnot3 h3
  have hindep_z : ∀ p q n, (g (p, n)).2 = (g (q, n)).2 := by
    intro p q n
    by_cases hpq : p = q
    · subst hpq; rfl
    · by_cases hadj : PetAdj p q
      · exact (hhoriz p q n hadj).2
      · obtain ⟨r, ⟨hr1, hr2⟩, _⟩ := pet_unique_common_neighbor hpq hadj
        exact (hhoriz p r n hr1).2.trans (hhoriz r q n hr2.symm).2
  have hindep_p : ∀ p n m, (g (p, n)).1 = (g (p, m)).1 := by
    intro p n m
    have hstep : ∀ k : ℤ, (g (p, k)).1 = (g (p, k + 1)).1 := fun k =>
      (hvert p k (k + 1) (Or.inl rfl)).1
    have hnat : ∀ d : ℕ, ∀ k : ℤ, (g (p, k)).1 = (g (p, k + d)).1 := by
      intro d
      induction d with
      | zero => intro k; simp
      | succ d ih => intro k; rw [ih k, hstep (k + d), Nat.cast_succ, add_assoc]
    rcases le_total n m with hle | hle
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
      have : m = n + d := by omega
      rw [this]; exact hnat d n
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
      have : n = m + d := by omega
      rw [this]; exact (hnat d m).symm
  let p0 : PetVert := ⟨{0, 1}, by decide⟩
  let σf : PetVert → PetVert := fun p => (g (p, 0)).1
  let τf : ℤ → ℤ := fun n => (g (p0, n)).2
  have hg_eq : ∀ p n, g (p, n) = (σf p, τf n) := fun p n =>
    Prod.ext (hindep_p p n 0) (hindep_z p p0 n)
  have hσ_bij : Function.Bijective σf := by
    constructor
    · intro p₁ p₂ heq
      have h1 : g (p₁, 0) = g (p₂, 0) := by rw [hg_eq, hg_eq, heq]
      exact congrArg Prod.fst (g.injective h1)
    · intro q
      obtain ⟨⟨p, n⟩, hpn⟩ := g.surjective (q, τf 0)
      rw [hg_eq] at hpn
      exact ⟨p, congrArg Prod.fst hpn⟩
  have hτ_bij : Function.Bijective τf := by
    constructor
    · intro n₁ n₂ heq
      have h1 : g (p0, n₁) = g (p0, n₂) := by rw [hg_eq, hg_eq, heq]
      exact congrArg Prod.snd (g.injective h1)
    · intro m
      obtain ⟨⟨p, n⟩, hpn⟩ := g.surjective (σf p0, m)
      rw [hg_eq] at hpn
      exact ⟨n, congrArg Prod.snd hpn⟩
  refine ⟨Equiv.ofBijective σf hσ_bij, Equiv.ofBijective τf hτ_bij, ?_, ?_, hg_eq⟩
  · intro a b
    have h1 := hg (a, 0) (b, 0)
    rw [hg_eq, hg_eq] at h1
    simp only [prodGraph, Equiv.ofBijective_apply] at h1 ⊢
    constructor
    · intro h
      have := h1.mp (Or.inl ⟨h, trivial⟩)
      rcases this with ⟨hp, _⟩ | ⟨_, hz⟩
      · exact hp
      · omega
    · intro h
      have := h1.mpr (Or.inl ⟨h, trivial⟩)
      rcases this with ⟨hp, _⟩ | ⟨_, hz⟩
      · exact hp
      · omega
  · intro n
    have h := (hvert p0 n (n + 1) (Or.inl rfl)).2
    simpa [τf] using h

private lemma int_isom_pos (τ : Equiv.Perm ℤ)
    (hstep : ∀ n : ℤ, τ (n + 1) = τ n + 1 ∨ τ n = τ (n + 1) + 1) (h0 : τ 0 = 0) (h1 : τ 1 = 1) :
    ∀ n : ℤ, τ n = n := by
  have hnat : ∀ k : ℕ, τ (k : ℤ) = (k : ℤ) ∧ τ ((k : ℤ) + 1) = (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero => simpa using And.intro h0 h1
    | succ k ih =>
      refine ⟨by simpa [Nat.cast_succ] using ih.2, ?_⟩
      have hst := hstep ((k : ℤ) + 1)
      rw [ih.2] at hst
      rcases hst with hok | hbad
      · simpa [Nat.cast_succ, add_assoc] using hok
      · exfalso
        have heq : τ ((k : ℤ) + 1 + 1) = τ (k : ℤ) := by linarith [ih.1]
        have := τ.injective heq
        omega
  have hneg : ∀ k : ℕ, τ (-(k : ℤ)) = -(k : ℤ) ∧ τ (-((k : ℤ) + 1)) = -((k : ℤ) + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using h0, ?_⟩
      have hst := hstep (-1)
      have hsum : (-1 : ℤ) + 1 = 0 := by omega
      rw [hsum, h0] at hst
      rcases hst with hok | hbad
      · simpa using (show τ (-1) = -1 by omega)
      · exfalso
        have heq : τ (-1) = τ 1 := by linarith
        have := τ.injective heq
        omega
    | succ k ih =>
      refine ⟨by simpa [Nat.cast_succ] using ih.2, ?_⟩
      have hst := hstep (-((k : ℤ) + 1 + 1))
      have hsum : -((k : ℤ) + 1 + 1) + 1 = -((k : ℤ) + 1) := by ring
      rw [hsum, ih.2] at hst
      rcases hst with hok | hbad
      · have : τ (-((k : ℤ) + 1 + 1)) = -((k : ℤ) + 1 + 1) := by omega
        simpa [Nat.cast_succ, add_assoc] using this
      · exfalso
        have heq : τ (-((k : ℤ) + 1 + 1)) = τ (-(k : ℤ)) := by linarith [ih.1]
        have := τ.injective heq
        omega
  intro n
  cases n with
  | ofNat k => exact (hnat k).1
  | negSucc k =>
    have heq : Int.negSucc k = -((k : ℤ) + 1) := by omega
    rw [heq]; exact (hneg k).2

private lemma int_isom_zero (τ : Equiv.Perm ℤ)
    (hstep : ∀ n : ℤ, τ (n + 1) = τ n + 1 ∨ τ n = τ (n + 1) + 1) (h0 : τ 0 = 0) :
    (∀ n, τ n = n) ∨ (∀ n, τ n = -n) := by
  have h1 : τ 1 = 1 ∨ τ 1 = -1 := by
    have := hstep 0; simp only [zero_add, h0] at this; omega
  rcases h1 with hpos | hneg
  · exact Or.inl (int_isom_pos τ hstep h0 hpos)
  · right
    let τ' : Equiv.Perm ℤ := τ.trans (Equiv.neg ℤ)
    have hstep' : ∀ n : ℤ, τ' (n + 1) = τ' n + 1 ∨ τ' n = τ' (n + 1) + 1 := by
      intro n
      have := hstep n
      simp only [τ', Equiv.trans_apply, Equiv.neg_apply]
      omega
    have h0' : τ' 0 = 0 := by simp [τ', h0]
    have h1' : τ' 1 = 1 := by simp [τ', hneg]
    have hall := int_isom_pos τ' hstep' h0' h1'
    intro n
    have := hall n
    simp only [τ', Equiv.trans_apply, Equiv.neg_apply] at this
    omega

private lemma exists_fixed_in_ker (Γ : Subgroup (Equiv.Perm (PetVert × ℤ)))
    (hΓ_aut : ∀ g ∈ Γ, ∀ x y, prodGraph.Adj (g x) (g y) ↔ prodGraph.Adj x y)
    (hΓ_trans : ∀ x y : PetVert × ℤ, ∃ g ∈ Γ, g x = y) :
    ∃ g ∈ Γ, ∃ (σ : Equiv.Perm PetVert), (∀ p n, g (p, n) = (σ p, n)) ∧
      σ ≠ 1 ∧ ∃ p₀ : PetVert, σ p₀ = p₀ := by
  classical
  let H : Subgroup (Equiv.Perm PetVert) :=
    { carrier := {σ | (∀ a b, PetAdj (σ a) (σ b) ↔ PetAdj a b) ∧
        ∃ g ∈ Γ, (∀ p n, (g (p, n)).1 = σ p) ∧ (∀ p, (g (p, 0)).2 = 0)}
      mul_mem' := by
        rintro σ₁ σ₂ ⟨hp1, g₁, hg₁, hf1, hz1⟩ ⟨hp2, g₂, hg₂, hf2, hz2⟩
        refine ⟨fun a b => (hp1 _ _).trans (hp2 _ _), g₁ * g₂, Γ.mul_mem hg₁ hg₂, ?_, ?_⟩
        · intro p n
          change (g₁ (g₂ (p, n))).1 = σ₁ (σ₂ p)
          have h2 : g₂ (p, n) = (σ₂ p, (g₂ (p, n)).2) := Prod.ext (hf2 p n) rfl
          rw [h2, hf1]
        · intro p
          change (g₁ (g₂ (p, 0))).2 = 0
          have h2 : g₂ (p, 0) = (σ₂ p, 0) := Prod.ext (hf2 p 0) (hz2 p)
          rw [h2, hz1]
      one_mem' := ⟨fun _ _ => Iff.rfl, 1, Γ.one_mem, fun _ _ => rfl, fun _ => rfl⟩
      inv_mem' := by
        rintro σ ⟨hp, g, hg, hf, hz⟩
        refine ⟨fun a b => ?_, g⁻¹, Γ.inv_mem hg, ?_, ?_⟩
        · have := hp (σ⁻¹ a) (σ⁻¹ b); simpa using this.symm
        · intro p n
          have hinv : g (g⁻¹ (p, n)) = (p, n) := by simp
          have h1 := hf (g⁻¹ (p, n)).1 (g⁻¹ (p, n)).2
          rw [Prod.mk.eta, hinv] at h1
          have : σ⁻¹ (σ (g⁻¹ (p, n)).1) = σ⁻¹ p := congrArg (fun x => σ⁻¹ x) h1.symm
          simpa using this
        · intro p
          obtain ⟨σ', τ', _, hstep, hdec⟩ := aut_decomp g (hΓ_aut g hg)
          have hτ0 : τ' 0 = 0 := by
            have := hz p; rw [hdec] at this; exact this
          have hinv : g (g⁻¹ (p, 0)) = (p, 0) := by simp
          have h2 := hdec (g⁻¹ (p, 0)).1 (g⁻¹ (p, 0)).2
          rw [Prod.mk.eta, hinv] at h2
          have hτ : τ' (g⁻¹ (p, 0)).2 = 0 := (congrArg Prod.snd h2).symm
          exact τ'.injective (hτ.trans hτ0.symm) }
  let K : Subgroup (Equiv.Perm PetVert) :=
    { carrier := {σ | (∀ a b, PetAdj (σ a) (σ b) ↔ PetAdj a b) ∧
        ∃ g ∈ Γ, ∀ p n, g (p, n) = (σ p, n)}
      mul_mem' := by
        rintro σ₁ σ₂ ⟨hp1, g₁, hg₁, h1⟩ ⟨hp2, g₂, hg₂, h2⟩
        refine ⟨fun a b => (hp1 _ _).trans (hp2 _ _), g₁ * g₂, Γ.mul_mem hg₁ hg₂, fun p n => ?_⟩
        change g₁ (g₂ (p, n)) = (σ₁ (σ₂ p), n)
        rw [h2, h1]
      one_mem' := ⟨fun _ _ => Iff.rfl, 1, Γ.one_mem, fun _ _ => rfl⟩
      inv_mem' := by
        rintro σ ⟨hp, g, hg, h⟩
        refine ⟨fun a b => by have := hp (σ⁻¹ a) (σ⁻¹ b); simpa using this.symm,
          g⁻¹, Γ.inv_mem hg, fun p n => ?_⟩
        apply g.injective
        change g (g⁻¹ (p, n)) = g (σ⁻¹ p, n)
        rw [show g (g⁻¹ (p, n)) = (p, n) by simp, h]
        simp }
  have hKH : K ≤ H := by
    rintro σ ⟨hp, g, hg, h⟩
    exact ⟨hp, g, hg, fun p n => by rw [h], fun p => by rw [h]⟩
  have hH_index : Fintype.card H ≤ 2 * Fintype.card K := by
    by_cases hneg : ∃ σ₀ ∈ H, σ₀ ∉ K
    · obtain ⟨σ₀, hσ₀H, hσ₀nK⟩ := hneg
      have hσ₀_neg : ∃ g₀ ∈ Γ, ∀ p n, g₀ (p, n) = (σ₀ p, -n) := by
        rcases hσ₀H with ⟨hp0, g₀, hg₀, hf0, hz0⟩
        obtain ⟨σ', τ', _, hstep, hdec⟩ := aut_decomp g₀ (hΓ_aut g₀ hg₀)
        have hσ' : σ' = σ₀ := Equiv.ext fun p => by have := hf0 p 0; rw [hdec] at this; exact this
        rw [hσ'] at hdec
        have hτ0 : τ' 0 = 0 := by have := hz0 ⟨{0, 1}, by decide⟩; rw [hdec] at this; exact this
        rcases int_isom_zero τ' hstep hτ0 with hid | hmn
        · exfalso; exact hσ₀nK ⟨hp0, g₀, hg₀, fun p n => by rw [hdec, hid]⟩
        · exact ⟨g₀, hg₀, fun p n => by rw [hdec, hmn]⟩
      obtain ⟨g₀, hg₀, hg₀_eq⟩ := hσ₀_neg
      have hcoset : ∀ σ ∈ H, σ ∈ K ∨ σ₀⁻¹ * σ ∈ K := by
        intro σ hσH
        by_cases hK : σ ∈ K
        · exact Or.inl hK
        · right
          rcases hσH with ⟨hp, g, hg, hf, hz⟩
          obtain ⟨σ', τ', _, hstep, hdec⟩ := aut_decomp g (hΓ_aut g hg)
          have hσ' : σ' = σ := Equiv.ext fun p => by have := hf p 0; rw [hdec] at this; exact this
          rw [hσ'] at hdec
          have hτ0 : τ' 0 = 0 := by have := hz ⟨{0, 1}, by decide⟩; rw [hdec] at this; exact this
          rcases int_isom_zero τ' hstep hτ0 with hid | hmn
          · exact absurd ⟨hp, g, hg, fun p n => by rw [hdec, hid]⟩ hK
          · refine ⟨fun a b => ?_, g₀⁻¹ * g, Γ.mul_mem (Γ.inv_mem hg₀) hg, fun p n => ?_⟩
            · have hp0 := hσ₀H.1
              have hinv0 : ∀ x y, PetAdj (σ₀⁻¹ x) (σ₀⁻¹ y) ↔ PetAdj x y := fun x y => by
                have := hp0 (σ₀⁻¹ x) (σ₀⁻¹ y); simpa using this.symm
              exact (hinv0 _ _).trans (hp a b)
            · change g₀⁻¹ (g (p, n)) = (σ₀⁻¹ (σ p), n)
              rw [hdec, hmn]
              apply g₀.injective
              change g₀ (g₀⁻¹ (σ p, -n)) = g₀ (σ₀⁻¹ (σ p), n)
              rw [show g₀ (g₀⁻¹ (σ p, -n)) = (σ p, -n) by simp, hg₀_eq]; simp
      have hcard_le : (Finset.univ : Finset H).card ≤
          (Finset.univ : Finset K).card + (Finset.univ : Finset K).card := by
        let f : H → K ⊕ K := fun σ =>
          if h : σ.1 ∈ K then Sum.inl ⟨σ.1, h⟩
          else Sum.inr ⟨σ₀⁻¹ * σ.1, (hcoset σ.1 σ.2).resolve_left h⟩
        have hinj : Function.Injective f := by
          intro a b hab
          dsimp [f] at hab
          by_cases ha : a.1 ∈ K <;> by_cases hb : b.1 ∈ K <;> simp only [ha, hb, ↓reduceDIte] at hab
          · exact Subtype.ext (congrArg (fun x : K => x.1) (Sum.inl.inj hab))
          · exact absurd hab (by simp)
          · exact absurd hab (by simp)
          · have := congrArg (fun x : K => x.1) (Sum.inr.inj hab)
            exact Subtype.ext (mul_left_cancel this)
        have := Fintype.card_le_of_injective f hinj
        rw [Fintype.card_sum] at this
        simpa using this
      simpa [two_mul] using hcard_le
    · push_neg at hneg
      have hinj : Function.Injective (fun σ : H => (⟨σ.1, hneg σ.1 σ.2⟩ : K)) :=
        fun _ _ h => Subtype.ext (congrArg (fun x : K => x.1) h)
      have := Fintype.card_le_of_injective _ hinj
      omega
  have hH_trans : ∀ p q : PetVert, ∃ σ ∈ H, σ p = q := by
    intro p q
    obtain ⟨g, hg, hgp⟩ := hΓ_trans (p, 0) (q, 0)
    obtain ⟨σ, τ, hpres, _, hdec⟩ := aut_decomp g (hΓ_aut g hg)
    have hpq : σ p = q := by rw [hdec] at hgp; exact congrArg Prod.fst hgp
    have hτ0 : τ 0 = 0 := by rw [hdec] at hgp; exact congrArg Prod.snd hgp
    exact ⟨σ, ⟨hpres, g, hg, fun a n => by rw [hdec], fun a => by rw [hdec, hτ0]⟩, hpq⟩
  -- Suppose for contradiction every non-identity element of K has no fixed point!
  by_contra hno
  push_neg at hno
  have hK_free : ∀ σ ∈ K, σ ≠ 1 → ∀ p : PetVert, σ p ≠ p := by
    intro σ hσ hne p hfix
    obtain ⟨_, g, hg, hgeq⟩ := hσ
    exact hno g hg σ hgeq hne p hfix
  let p0 : PetVert := ⟨{0, 1}, by decide⟩
  have hK_le10 : Fintype.card K ≤ 10 := by
    have hinj : Function.Injective (fun σ : K => σ.1 p0) := by
      intro a b hab
      by_contra hne
      have hne' : a.1⁻¹ * b.1 ≠ 1 := fun h => hne (Subtype.ext (by
        have := congrArg (a.1 * ·) h; simpa using this.symm))
      have hfix : (a.1⁻¹ * b.1) p0 = p0 := by
        dsimp only at hab
        change a.1⁻¹ (b.1 p0) = p0; rw [← hab]; simp
      exact hK_free (a.1⁻¹ * b.1) (K.mul_mem (K.inv_mem a.2) b.2) hne' p0 hfix
    have := Fintype.card_le_of_injective _ hinj
    rwa [pet_card] at this
  have hK_odd : ¬ 2 ∣ Fintype.card K := by
    intro hdvd
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨σ, hord⟩ := exists_prime_orderOf_dvd_card 2 hdvd
    have hne : σ.1 ≠ 1 := by
      intro h1
      have : σ = 1 := Subtype.ext h1
      rw [this, orderOf_one] at hord
      omega
    have hsq : σ.1 * σ.1 = 1 := by
      have : σ ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
      rw [sq] at this
      exact congrArg Subtype.val this
    obtain ⟨p, hp⟩ := pet_involution_has_fixed σ.1 σ.2.1 hne hsq
    exact hK_free σ.1 σ.2 hne p hp
  -- Orbit-stabilizer on H: |H| = 10 * |Stab_H(p0)|!
  let Stab : Subgroup H :=
    { carrier := {σ | σ.1 p0 = p0}
      mul_mem' := fun {a b} ha hb => by change a.1 (b.1 p0) = p0; rw [hb, ha]
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        change a.1 p0 = p0 at ha
        change a.1⁻¹ p0 = p0
        conv_lhs => rw [← ha]
        simp }
  have hH_card_eq : Fintype.card H = 10 * Fintype.card Stab := by
    let cosetMap : H ⧸ Stab → PetVert := Quotient.lift (fun σ : H => σ.1 p0) (by
      intro a b hab
      have hfix : (a⁻¹ * b).1 p0 = p0 := QuotientGroup.leftRel_apply.mp hab
      change a.1⁻¹ (b.1 p0) = p0 at hfix
      have := congrArg a.1 hfix
      simpa using this.symm)
    have hbij : Function.Bijective cosetMap := by
      constructor
      · intro x y hxy
        induction x using Quotient.inductionOn with
        | _ a =>
          induction y using Quotient.inductionOn with
          | _ b =>
            apply QuotientGroup.eq.mpr
            change a.1⁻¹ (b.1 p0) = p0
            have h1 : a.1 p0 = b.1 p0 := hxy
            rw [← h1]; simp
      · intro q
        obtain ⟨σ, hσH, hσq⟩ := hH_trans p0 q
        exact ⟨QuotientGroup.mk ⟨σ, hσH⟩, hσq⟩
    have hq_card : Fintype.card (H ⧸ Stab) = 10 := by
      rw [Fintype.card_of_bijective hbij, pet_card]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Stab
    simp only [Nat.card_eq_fintype_card] at hlag
    rw [hq_card] at hlag
    exact hlag
  have hStab_pos : 1 ≤ Fintype.card Stab := Fintype.card_pos
  have hStab_eq1 : Fintype.card Stab = 1 := by omega
  have hH_eq10 : Fintype.card H = 10 := by omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨σ, hord⟩ := exists_prime_orderOf_dvd_card 2 (show 2 ∣ Fintype.card H by omega)
  have hne : σ.1 ≠ 1 := by
    intro h1
    have : σ = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hord
    omega
  have hsq : σ.1 * σ.1 = 1 := by
    have : σ ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
    rw [sq] at this
    exact congrArg Subtype.val this
  obtain ⟨p₁, hp₁⟩ := pet_involution_has_fixed σ.1 σ.2.1 hne hsq
  obtain ⟨τ, hτH, hτp⟩ := hH_trans p0 p₁
  let conj : H := ⟨τ, hτH⟩⁻¹ * σ * ⟨τ, hτH⟩
  have hconj_stab : conj ∈ Stab := by
    change τ⁻¹ (σ.1 (τ p0)) = p0
    rw [hτp, hp₁]
    exact τ.symm_apply_eq.mpr hτp.symm
  have hconj_eq1 : conj = 1 := by
    haveI : Subsingleton Stab := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : (⟨conj, hconj_stab⟩ : Stab) = 1 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  have hσ_eq1 : σ = 1 := by
    have h1 : ⟨τ, hτH⟩ * conj * ⟨τ, hτH⟩⁻¹ = σ := by dsimp [conj]; group
    rw [hconj_eq1, mul_one, mul_inv_cancel] at h1
    exact h1.symm
  exact hne (congrArg Subtype.val hσ_eq1)

end OMA.P_mo_511411

theorem OMA.solution : type_of% @OMA.S_mo_511411.main := by
  intro hall
  let V := ULift.{_} (OMA.P_mo_511411.PetVert × ℤ)
  let G : SimpleGraph V := OMA.P_mo_511411.prodGraph.comap ULift.down
  haveI : Infinite V := Infinite.of_injective (fun n : ℤ => ULift.up (⟨{0, 1}, by decide⟩, n))
    (fun a b h => congrArg (fun x => x.down.2) h)
  let iso : G ≃g OMA.P_mo_511411.prodGraph :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hconn : G.Connected := iso.connected_iff.mpr OMA.P_mo_511411.prodGraph_connected
  have hfin : ∀ x : V, (G.neighborSet x).Finite := by
    intro ⟨⟨p, n⟩⟩
    have hsub : G.neighborSet (ULift.up (p, n)) ⊆
        (Set.univ : Set OMA.P_mo_511411.PetVert).image (fun q => ULift.up (q, n)) ∪
        {ULift.up (p, n + 1), ULift.up (p, n - 1)} := by
      rintro ⟨⟨q, m⟩⟩ hadj
      rw [SimpleGraph.mem_neighborSet] at hadj
      simp only [G, SimpleGraph.comap_adj, OMA.P_mo_511411.prodGraph] at hadj
      rcases hadj with ⟨_, hm⟩ | ⟨hq, hm⟩
      · left; exact ⟨q, trivial, by subst hm; rfl⟩
      · right; subst hq; rcases hm with rfl | h2
        · left; rfl
        · right; have : m = n - 1 := by omega
          subst this; rfl
    exact ((Set.toFinite _).image _ |>.union (Set.toFinite _)).subset hsub
  have htrans : ∀ x y : V, ∃ g : G ≃g G, g x = y := by
    intro ⟨⟨p, n⟩⟩ ⟨⟨q, m⟩⟩
    obtain ⟨σ, hpres, hσpq⟩ := OMA.P_mo_511411.pet_transitive p q
    refine ⟨{
      toFun := fun ⟨⟨a, k⟩⟩ => ULift.up (σ a, k + (m - n))
      invFun := fun ⟨⟨a, k⟩⟩ => ULift.up (σ.symm a, k - (m - n))
      left_inv := fun ⟨⟨a, k⟩⟩ => by simp
      right_inv := fun ⟨⟨a, k⟩⟩ => by simp
      map_rel_iff' := by
        intro ⟨⟨a₁, k₁⟩⟩ ⟨⟨a₂, k₂⟩⟩
        simp only [G, SimpleGraph.comap_adj, OMA.P_mo_511411.prodGraph, Equiv.coe_fn_mk,
          hpres, Equiv.apply_eq_iff_eq]
        constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, by omega⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, by omega⟩ }, ?_⟩
    simp [hσpq]
  obtain ⟨Γ, hΓ_aut, hΓ_trans, c, hc, hprop⟩ := hall V G hconn hfin htrans
  let conjEquiv : Equiv.Perm V ≃* Equiv.Perm (OMA.P_mo_511411.PetVert × ℤ) :=
    { toEquiv := Equiv.permCongr Equiv.ulift
      map_mul' := fun _ _ => Equiv.ext fun _ => rfl }
  let Γ0 : Subgroup (Equiv.Perm (OMA.P_mo_511411.PetVert × ℤ)) := Γ.map conjEquiv.toMonoidHom
  have hΓ0_aut : ∀ g ∈ Γ0, ∀ x y, OMA.P_mo_511411.prodGraph.Adj (g x) (g y) ↔
      OMA.P_mo_511411.prodGraph.Adj x y := by
    rintro _ ⟨g, hg, rfl⟩ x y
    exact hΓ_aut g hg (ULift.up x) (ULift.up y)
  have hΓ0_trans : ∀ x y : OMA.P_mo_511411.PetVert × ℤ, ∃ g ∈ Γ0, g x = y := by
    intro x y
    obtain ⟨g, hg, hgx⟩ := hΓ_trans (ULift.up x) (ULift.up y)
    refine ⟨conjEquiv g, ⟨g, hg, rfl⟩, ?_⟩
    change (g (ULift.up x)).down = y
    rw [hgx]
  obtain ⟨g0, ⟨g, hgΓ, rfl⟩, σ, hgeq, hσne, p₀, hp₀⟩ :=
    OMA.P_mo_511411.exists_fixed_in_ker Γ0 hΓ0_aut hΓ0_trans
  have hg_down : ∀ p n, g (ULift.up (p, n)) = ULift.up (σ p, n) := by
    intro p n
    have := hgeq p n
    change (g (ULift.up (p, n))).down = (σ p, n) at this
    exact ULift.ext _ _ this
  let Z : Set V := {z | ∃ k : ℤ, z = ULift.up (p₀, 6 * k)}
  have hdist_eq : ∀ x y : V, G.dist x y =
      OMA.P_mo_511411.petDist x.down.1 y.down.1 + (x.down.2 - y.down.2).natAbs := by
    intro x y
    have hdist_iso : G.dist x y = OMA.P_mo_511411.prodGraph.dist x.down y.down := by
      apply le_antisymm
      · obtain ⟨w, hw⟩ := (OMA.P_mo_511411.prodGraph_connected.preconnected x.down y.down).exists_walk_length_eq_dist
        calc G.dist x y ≤ (w.map iso.symm.toHom).length := SimpleGraph.dist_le _
          _ = w.length := SimpleGraph.Walk.length_map _ _
          _ = OMA.P_mo_511411.prodGraph.dist x.down y.down := hw
      · obtain ⟨w, hw⟩ := (hconn.preconnected x y).exists_walk_length_eq_dist
        calc OMA.P_mo_511411.prodGraph.dist x.down y.down ≤ (w.map iso.toHom).length := SimpleGraph.dist_le _
          _ = w.length := SimpleGraph.Walk.length_map _ _
          _ = G.dist x y := hw
    rw [hdist_iso]
    exact OMA.P_mo_511411.prodGraph_dist x.down y.down
  have hZ_max : Maximal (fun S : Set V =>
      S.Pairwise (fun v w => (6 : ℝ) ≤ (G.dist v w : ℝ))) Z := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
      rw [hdist_eq]
      have hk : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
      have h6 : 6 ≤ (6 * k₁ - 6 * k₂).natAbs := by omega
      have : 6 ≤ OMA.P_mo_511411.petDist p₀ p₀ + (6 * k₁ - 6 * k₂).natAbs := by omega
      exact_mod_cast this
    · intro S hS hZS z hzS
      by_contra hzZ
      let p := z.down.1
      let n := z.down.2
      let k : ℤ := (n + 3) / 6
      have hzk : ULift.up (p₀, 6 * k) ∈ S := hZS ⟨k, rfl⟩
      have hne : z ≠ ULift.up (p₀, 6 * k) := fun h => hzZ ⟨k, h⟩
      have hge := hS hzS hzk hne
      dsimp only at hge
      rw [hdist_eq] at hge
      have hge_nat : 6 ≤ OMA.P_mo_511411.petDist p p₀ + (n - 6 * k).natAbs := by
        exact_mod_cast hge
      have hp2 := OMA.P_mo_511411.petDist_le_two p p₀
      have hn3 : (n - 6 * k).natAbs ≤ 3 := by dsimp [k]; omega
      omega
  have hex_move : ∃ p₁ : OMA.P_mo_511411.PetVert, σ p₁ ≠ p₁ := by
    by_contra h; push_neg at h; exact hσne (Equiv.ext h)
  obtain ⟨p₁, hp₁⟩ := hex_move
  have hx_move : g (ULift.up (p₁, 0)) ≠ ULift.up (p₁, 0) := by
    rw [hg_down]; intro h
    exact hp₁ (congrArg (fun x => x.down.1) h)
  obtain ⟨z, ⟨k, rfl⟩, _, hgz⟩ := hprop 6 (by norm_num) Z hZ_max g hgΓ (ULift.up (p₁, 0)) hx_move
  rw [hg_down, hp₀] at hgz
  exact hgz rfl

