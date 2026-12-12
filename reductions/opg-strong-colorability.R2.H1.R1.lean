import OMAReductions.R_opg_strong_colorability_R2

namespace OMA.R_opg_strong_colorability_R2_H1_R1

-- Two matching colorings give four colors for an induced core once a matching
-- covers every degree-two vertex. This allows both color classes to be treated
-- using the degree-one theorem.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddd8b8bc0d07fee29f72a2d32f641b12f38a7c36/reductions/opg-strong-colorability.R1.lean#L24-L228
open OMA.S_opg_strong_colorability SimpleGraph

/-- Any graph with `|V| ≤ r` is strongly `r`-colorable by assigning distinct colors to all vertices. -/
private lemma exists_walk_dist {V : Type} (H : SimpleGraph V) {r v : V} (hr : H.Reachable r v) :
    ∃ p : H.Walk r v, p.length = H.dist r v := by
  classical
  obtain ⟨p⟩ := hr
  have hne : (Set.range (Walk.length : H.Walk r v → ℕ)).Nonempty := ⟨p.length, p, rfl⟩
  have hmem := Nat.sInf_mem hne
  rw [← H.dist_eq_sInf] at hmem
  exact hmem

private lemma walk_cons_snoc {V : Type} {H : SimpleGraph V} :
    ∀ {a b : V} (w : H.Walk a b), 2 ≤ w.length →
      ∃ (c d : V) (h₁ : H.Adj a c) (mid : H.Walk c d) (h₂ : H.Adj d b),
        w = Walk.cons h₁ (mid.append (Walk.cons h₂ Walk.nil))
  | _, _, .nil, hlen => by simp at hlen
  | _, _, .cons _ .nil, hlen => by simp at hlen
  | _, _, .cons h₁ (.cons h₂ .nil), _ => ⟨_, _, h₁, Walk.nil, h₂, rfl⟩
  | _, _, .cons h₁ (.cons h₂ (.cons h₃ rest)), _ => by
      have hlen' : 2 ≤ (Walk.cons h₂ (Walk.cons h₃ rest)).length := by simp
      obtain ⟨c', d', hc, mid, hd, heq⟩ := walk_cons_snoc (Walk.cons h₂ (Walk.cons h₃ rest)) hlen'
      rw [heq]
      exact ⟨_, d', h₁, Walk.cons hc mid, hd, rfl⟩

private lemma walk_append_cons_nil {V : Type} {H : SimpleGraph V} {a b c d : V}
    (p : H.Walk a b) (h : H.Adj b c) (q : H.Walk c d) :
    p.append (Walk.cons h q) = (p.append (Walk.cons h Walk.nil)).append q := by
  induction p with
  | nil => rfl
  | cons hp p' ih => exact congrArg (Walk.cons hp) (ih h)

private lemma no_odd_closed_walk_of_two_matchings {V : Type}
    (M₁ M₂ : SimpleGraph V)
    (hM₁ : ∀ x y z, M₁.Adj x y → M₁.Adj x z → y = z)
    (hM₂ : ∀ x y z, M₂.Adj x y → M₂.Adj x z → y = z) :
    ¬ ∃ (x : V) (w : (M₁ ⊔ M₂).Walk x x), w.length % 2 = 1 := by
  classical
  let H := M₁ ⊔ M₂
  intro hex
  have hexL : ∃ L : ℕ, L % 2 = 1 ∧ ∃ (x : V) (w : H.Walk x x), w.length = L := by
    rcases hex with ⟨x, w, hw⟩
    exact ⟨w.length, hw, x, w, rfl⟩
  let L₀ := Nat.find hexL
  have hL₀ := Nat.find_spec hexL
  rcases hL₀ with ⟨hL₀_odd, x₀, w₀, hw₀⟩
  have hmin : ∀ {y : V} (w : H.Walk y y), w.length % 2 = 1 → L₀ ≤ w.length := by
    intro y w hw
    exact Nat.find_min' hexL ⟨hw, y, w, rfl⟩
  have h_no_bt_mid : ∀ {a : V} (pre : H.Walk x₀ a) {b c : V}
      (h₁ : H.Adj a b) (h₂ : H.Adj b c) (post : H.Walk c x₀),
      w₀ = pre.append (Walk.cons h₁ (Walk.cons h₂ post)) → a ≠ c := by
    intro a pre b c h₁ h₂ post heq hac
    subst hac
    let w' : H.Walk x₀ x₀ := pre.append post
    have hlen : w'.length + 2 = w₀.length := by
      rw [heq]
      simp [Walk.length_append, w']
      omega
    have hodd' : w'.length % 2 = 1 := by omega
    have hle := hmin w' hodd'
    omega
  have hw₀_ge2 : 2 ≤ w₀.length := by
    cases w₀ with
    | nil => simp at hw₀; omega
    | @cons _ b _ h₁ rest =>
      cases rest with
      | nil => exact absurd h₁ (H.loopless.irrefl x₀)
      | @cons _ c _ h₂ rest2 => simp [Walk.length_cons]
  obtain ⟨b₀, d₀, h_first, mid₀, h_last, hw₀_eq⟩ := walk_cons_snoc w₀ hw₀_ge2
  have h_first_last : b₀ ≠ d₀ := by
    intro hbd
    subst hbd
    have hlen : mid₀.length + 2 = w₀.length := by
      rw [hw₀_eq]
      simp [Walk.length_append]
    have hodd' : mid₀.length % 2 = 1 := by omega
    have hle := hmin mid₀ hodd'
    omega
  have h_alt : ∀ {c d : V} (mid : H.Walk c d) {a : V} (pre : H.Walk x₀ a)
      (h₁ : H.Adj a c) (h₂ : H.Adj d x₀),
      w₀ = pre.append (Walk.cons h₁ (mid.append (Walk.cons h₂ Walk.nil))) →
      ∀ (t₁ : Bool), (if t₁ then M₁.Adj a c else M₂.Adj a c) →
        let t₂ := xor t₁ (mid.length % 2 == 0)
        (if t₂ then M₁.Adj d x₀ else M₂.Adj d x₀) := by
    intro c d mid
    induction mid with
    | nil =>
      intro a pre h₁ h₂ heq t₁ ht₁
      have hne : a ≠ x₀ := h_no_bt_mid pre h₁ h₂ Walk.nil heq
      cases t₁
      · simp only [Bool.false_eq_true, ↓reduceIte, Walk.length_nil, Nat.zero_mod,
          beq_self_eq_true, Bool.false_xor] at ht₁ ⊢
        rcases h₂ with hm1 | hm2
        · exact hm1
        · exact absurd (hM₂ _ a x₀ (SimpleGraph.Adj.symm ht₁) hm2) hne
      · simp only [↓reduceIte, Walk.length_nil, Nat.zero_mod, beq_self_eq_true,
          Bool.true_xor] at ht₁ ⊢
        rcases h₂ with hm1 | hm2
        · exact absurd (hM₁ _ a x₀ (SimpleGraph.Adj.symm ht₁) hm1) hne
        · exact hm2
    | @cons c c' d hm rest ih =>
      intro a pre h₁ h₂ heq t₁ ht₁
      have hne : a ≠ c' := h_no_bt_mid pre h₁ hm (rest.append (Walk.cons h₂ Walk.nil)) heq
      have htm : if !t₁ then M₁.Adj c c' else M₂.Adj c c' := by
        cases t₁
        · simp only [Bool.not_false, ↓reduceIte] at ht₁ ⊢
          rcases hm with hm1 | hm2
          · exact hm1
          · exact absurd (hM₂ c a c' (SimpleGraph.Adj.symm ht₁) hm2) hne
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht₁ ⊢
          rcases hm with hm1 | hm2
          · exact absurd (hM₁ c a c' (SimpleGraph.Adj.symm ht₁) hm1) hne
          · exact hm2
      have heq' : w₀ = (pre.append (Walk.cons h₁ Walk.nil)).append
          (Walk.cons hm (rest.append (Walk.cons h₂ Walk.nil))) := by
        rw [heq]
        exact walk_append_cons_nil pre h₁ (Walk.cons hm (rest.append (Walk.cons h₂ Walk.nil)))
      have h_ih := ih (pre.append (Walk.cons h₁ Walk.nil)) hm h₂ heq' (!t₁) htm
      have h_xor : xor (!t₁) (rest.length % 2 == 0) = xor t₁ ((Walk.cons hm rest).length % 2 == 0) := by
        simp only [Walk.length_cons]
        rcases Nat.mod_two_eq_zero_or_one rest.length with hmod | hmod <;>
          cases t₁ <;> simp [Nat.add_mod, hmod]
      rwa [← h_xor]
  have hmid_odd : mid₀.length % 2 = 1 := by
    have hlen : w₀.length = mid₀.length + 2 := by
      rw [hw₀_eq]
      simp [Walk.length_append]
    omega
  have h_even_false : (mid₀.length % 2 == 0) = false := by
    rw [hmid_odd]
    rfl
  have h_first' := h_first
  rcases h_first' with hm1 | hm2
  · have h_last_m1 := h_alt mid₀ Walk.nil h_first h_last hw₀_eq true hm1
    simp only [h_even_false, Bool.true_xor] at h_last_m1
    exact h_first_last (hM₁ x₀ b₀ d₀ hm1 (SimpleGraph.Adj.symm h_last_m1))
  · have h_last_m2 := h_alt mid₀ Walk.nil h_first h_last hw₀_eq false hm2
    simp only [h_even_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte] at h_last_m2
    exact h_first_last (hM₂ x₀ b₀ d₀ hm2 (SimpleGraph.Adj.symm h_last_m2))

/-- Aharoni–Alon–Haxell theorem for `Δ = 1`: every graph of max degree `1` is strongly `2`-colorable. -/
lemma maxDegree_one_strongly_colorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : G.maxDegree = 1) :
    IsStronglyColorable G 2 := by
  intro part hpart
  have hM₁ : ∀ x y z, G.Adj x y → G.Adj x z → y = z := by
    intro x y z hxy hxz
    have hle : (G.neighborFinset x).card ≤ 1 := by
      rw [G.card_neighborFinset_eq_degree]
      have := G.degree_le_maxDegree x
      omega
    have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    have hz : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hxz
    exact Finset.card_le_one.mp hle y hy z hz
  let M₂ : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ part u = part v
      symm := ⟨fun _ _ ⟨hne, hp⟩ => ⟨hne.symm, hp.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hM₂ : ∀ x y z, M₂.Adj x y → M₂.Adj x z → y = z := by
    intro x y z ⟨hxy, hpxy⟩ ⟨hxz, hpxz⟩
    by_contra hyz
    let S := Finset.univ.filter (fun v => part v = part x)
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpxy.symm⟩
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hpxz.symm⟩
    have h3 : ({x, y, z} : Finset V).card ≤ S.card := by
      apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hcard3 : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
      simp [hxy, hxz]
    have hS2 := hpart (part x)
    dsimp only [S] at h3
    omega
  let H := G ⊔ M₂
  have h_no_odd := no_odd_closed_walk_of_two_matchings G M₂ hM₁ hM₂
  let r : V → V := fun v => Classical.choose (H.connectedComponentMk v).exists_rep
  let c : V → Fin 2 := fun v => ⟨H.dist (r v) v % 2, Nat.mod_lt _ (by decide)⟩
  have hc_adj : ∀ u v, H.Adj u v → c u ≠ c v := by
    intro u v huv heq
    have hr_eq : r u = r v := by
      have hcc : H.connectedComponentMk u = H.connectedComponentMk v :=
        ConnectedComponent.eq.mpr (Adj.reachable huv)
      simp only [r, hcc]
    have hru : H.Reachable (r u) u :=
      ConnectedComponent.eq.mp (Classical.choose_spec (H.connectedComponentMk u).exists_rep)
    have hrv : H.Reachable (r u) v := hru.trans (Adj.reachable huv)
    obtain ⟨p, hp⟩ := exists_walk_dist H hru
    obtain ⟨q, hq⟩ := exists_walk_dist H hrv
    let w : H.Walk (r u) (r u) := p.append (Walk.cons huv q.reverse)
    have hmod : H.dist (r u) u % 2 = H.dist (r v) v % 2 := by
      simpa [c] using congrArg Fin.val heq
    rw [← hr_eq] at hmod
    have hlen : w.length = H.dist (r u) u + 1 + H.dist (r u) v := by
      simp [w, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp, hq]
      omega
    have hodd : w.length % 2 = 1 := by
      rw [hlen]
      omega
    exact h_no_odd ⟨r u, w, hodd⟩
  refine ⟨c, ?_, ?_⟩
  · intro u v huv
    exact hc_adj u v (Or.inl huv)
  · intro u v hp hne
    exact hc_adj u v (Or.inr ⟨hne, hp⟩)

open Finset SimpleGraph OMA.S_opg_strong_colorability

private theorem matching_colors {V B : Type} [Fintype V] [DecidableEq V] [DecidableEq B]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → B) (hG : G.maxDegree ≤ 1)
    (hp : ∀ b, (univ.filter (fun v => p v = b)).card ≤ 2) :
    ∃ c : V → Fin 2, (∀ u v, G.Adj u v → c u ≠ c v) ∧
      ∀ u v, p u = p v → u ≠ v → c u ≠ c v := by
  classical
  let rep (b : Set.range p) : V := Classical.choose b.property
  have hrep (b : Set.range p) : p (rep b) = b.val := Classical.choose_spec b.property
  let part (v : V) : V := rep ⟨p v, ⟨v, rfl⟩⟩
  have hpart (u v : V) : part u = part v ↔ p u = p v := by
    constructor
    · intro h
      have hw := congrArg p h
      simpa only [part, hrep] using hw
    · intro h
      exact congrArg rep (Subtype.ext h)
  have hcount (x : V) : (univ.filter (fun v => part v = x)).card ≤ 2 := by
    apply le_trans (card_le_card (t := univ.filter (fun v => p v = p x)) ?_) (hp (p x))
    intro v hv
    have hvx := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, (hrep ⟨p v, ⟨v, rfl⟩⟩).symm.trans (congrArg p hvx)⟩
  have hc : IsStronglyColorable G 2 := by
    rcases Nat.eq_zero_or_pos G.maxDegree with h | h
    · have hbot := SimpleGraph.maxDegree_eq_zero_iff.mp h
      intro blocks hblocks
      let S (x : V) := univ.filter fun v => blocks v = x
      let rank (x : V) : S x ↪ Fin 2 :=
        ((Fintype.equivFin (S x)).toEmbedding).trans (Fin.castLEEmb (by simpa using hblocks x))
      let c (v : V) := rank (blocks v) ⟨v, by simp [S]⟩
      refine ⟨c, fun u v huv => ?_, ?_⟩
      · rw [hbot] at huv
        exact ((SimpleGraph.bot_adj _ _).mp huv).elim
      · intro u v hp huv hc
        apply huv
        have halign (x : V) (h : blocks u = x) : c u = rank x ⟨u, by simp [S, h]⟩ := by
          subst x
          rfl
        rw [halign (blocks v) hp] at hc
        exact congrArg Subtype.val ((rank (blocks v)).injective hc)
    · exact maxDegree_one_strongly_colorable G (by omega)
  obtain ⟨c, hproper, hblocks⟩ := hc part hcount
  exact ⟨c, hproper, fun u v huv => hblocks u v ((hpart u v).mpr huv)⟩

private theorem induced_degree_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) [Fintype s]
    (u : s) (k : ℕ) (hG : G.degree u.val ≤ k) : (G.induce s).degree u ≤ k := by
  let H := G.induce s
  let e : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (H.neighborFinset u).map e ⊆ G.neighborFinset u.val := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hw)
  have h := card_le_card hsub
  rw [card_map, H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at h
  exact h.trans hG

private theorem induced_color_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → Fin 2) (i : Fin 2) (hG : G.maxDegree ≤ 2)
    (hcover : ∀ v, G.degree v = 2 → ∃ w, G.Adj v w ∧ q w ≠ q v) :
    (G.induce {v | q v = i}).maxDegree ≤ 1 := by
  let H := G.induce {v | q v = i}
  apply H.maxDegree_le_of_forall_degree_le 1
  intro u
  have hdeg := G.degree_le_maxDegree u.val
  by_cases hu : G.degree u.val = 2
  · obtain ⟨w, hw, hq⟩ := hcover u.val hu
    let e : {v : V // q v = i} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : (H.neighborFinset u).map e ⊆ (G.neighborFinset u.val).erase w := by
      intro v hv
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hv
      refine mem_erase.mpr ⟨?_, (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hz)⟩
      intro he
      change z.val = w at he
      exact hq ((congrArg q he).symm.trans (z.property.trans u.property.symm))
    have hc := card_le_card hsub
    rw [card_map, H.card_neighborFinset_eq_degree, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hw),
      G.card_neighborFinset_eq_degree, hu] at hc
    exact hc
  · exact induced_degree_bound G {v | q v = i} u 1 (by omega)

private theorem four_colors_of_matching {V B : Type} [Fintype V] [DecidableEq V] [DecidableEq B]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → B) (hG : G.maxDegree ≤ 2)
    (hp : ∀ b, (univ.filter (fun v => p v = b)).card ≤ 4) (M : G.Subgraph)
    (hM : M.IsMatching) (hcover : ∀ v, G.degree v = 2 → v ∈ M.verts) :
    ∃ c : V → Fin 4, (∀ u v, G.Adj u v → c u ≠ c v) ∧
      ∀ u v, p u = p v → u ≠ v → c u ≠ c v := by
  classical
  let S (b : B) := univ.filter (fun v => p v = b)
  let rank (b : B) : S b ↪ Fin 4 :=
    ((Fintype.equivFin (S b)).toEmbedding).trans (Fin.castLEEmb (by simpa using hp b))
  let r (v : V) := rank (p v) ⟨v, by simp [S]⟩
  have hr (u v : V) (h : p u = p v) (he : r u = r v) : u = v := by
    have halign (b : B) (hb : p u = b) : r u = rank b ⟨u, by simp [S, hb]⟩ := by
      subst b
      rfl
    rw [halign (p v) h] at he
    exact congrArg Subtype.val ((rank (p v)).injective he)
  let part (v : V) : B × Fin 2 := (p v, ⟨(r v).val / 2, by have := (r v).isLt; omega⟩)
  have hpart (b : B × Fin 2) : (univ.filter (fun v => part v = b)).card ≤ 2 := by
    let F := univ.filter (fun v => part v = b)
    let f (v : F) : Fin 2 := ⟨(r v.val).val % 2, by omega⟩
    have hinj : Function.Injective f := by
      intro u v he
      have hu := (mem_filter.mp u.property).2
      have hv := (mem_filter.mp v.property).2
      have hab := hu.trans hv.symm
      have hq := congrArg (fun z : B × Fin 2 => z.2.val) hab
      change (r u.val).val / 2 = (r v.val).val / 2 at hq
      have hm := congrArg Fin.val he
      change (r u.val).val % 2 = (r v.val).val % 2 at hm
      exact Subtype.ext (hr _ _ (congrArg Prod.fst hab) (Fin.ext (by omega)))
    simpa only [Fintype.card_coe, Fintype.card_fin, F] using Fintype.card_le_of_injective f hinj
  let K := M.spanningCoe
  have hK : K.maxDegree ≤ 1 := by
    apply K.maxDegree_le_of_forall_degree_le 1
    intro u
    rw [← K.card_neighborFinset_eq_degree u]
    apply card_le_one.mpr
    intro x hx y hy
    have hx' : M.Adj u x := (K.mem_neighborFinset _ _).mp hx
    have hy' : M.Adj u y := (K.mem_neighborFinset _ _).mp hy
    obtain ⟨z, _, hz⟩ := hM (M.edge_vert hx')
    exact (hz _ hx').trans (hz _ hy').symm
  obtain ⟨q, hq, hqblock⟩ := matching_colors K part hK hpart
  have hqcover (v : V) (hv : G.degree v = 2) : ∃ w, G.Adj v w ∧ q w ≠ q v := by
    obtain ⟨w, hw, _⟩ := hM (hcover v hv)
    exact ⟨w, M.adj_sub hw, (hq v w hw).symm⟩
  let Q (i : Fin 2) := {v : V // q v = i}
  have hqcount (i : Fin 2) (b : B) : (univ.filter (fun v : Q i => p v = b)).card ≤ 2 := by
    let F := univ.filter (fun v : Q i => p v = b)
    let f (v : F) : Fin 2 := (part v.val.val).2
    have hinj : Function.Injective f := by
      intro u v he
      have hu := (mem_filter.mp u.property).2
      have hv := (mem_filter.mp v.property).2
      apply Subtype.ext
      apply Subtype.ext
      by_contra hn
      have hp' : part u.val.val = part v.val.val := Prod.ext (hu.trans hv.symm) he
      exact hqblock _ _ hp' hn (u.val.property.trans v.val.property.symm)
    simpa only [Fintype.card_coe, Fintype.card_fin, F] using Fintype.card_le_of_injective f hinj
  have hlast (i : Fin 2) := matching_colors (G.induce {v | q v = i}) (fun v : Q i => p v)
    (induced_color_degree G q i hG hqcover) (hqcount i)
  choose d hd hdb using hlast
  let c (v : V) : Fin 4 := finProdFinEquiv (q v, d (q v) ⟨v, rfl⟩)
  have second_eq {u v : V} (he : q u = q v)
      (hc : d (q u) ⟨u, rfl⟩ = d (q v) ⟨v, rfl⟩) : d (q v) ⟨u, he⟩ = d (q v) ⟨v, rfl⟩ := by
    have halign (i : Fin 2) (hi : q u = i) : d (q u) ⟨u, rfl⟩ = d i ⟨u, hi⟩ := by
      subst i
      rfl
    exact (halign (q v) he).symm.trans hc
  refine ⟨c, ?_, ?_⟩
  · intro u v huv hcv
    have he := finProdFinEquiv.injective hcv
    have heq := congrArg Prod.fst he
    exact hd (q v) ⟨u, heq⟩ ⟨v, rfl⟩ huv (second_eq heq (congrArg Prod.snd he))
  · intro u v hp' hn hcv
    have he := finProdFinEquiv.injective hcv
    have heq := congrArg Prod.fst he
    exact hdb (q v) ⟨u, heq⟩ ⟨v, rfl⟩ hp' (fun h => hn (congrArg Subtype.val h))
      (second_eq heq (congrArg Prod.snd he))
private theorem block_lower_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.maxDegree ≤ 2)
    (part : V → V) (S : Finset V) (v : V) (hv : v ∈ S)
    (hmin : 4 ≤ (S.filter (fun w => G.Adj v w ∨ (part v = part w ∧ v ≠ w))).card) :
    3 ≤ (S.filter (fun w => part w = part v)).card := by
  let B := S.filter (fun w => part w = part v)
  have hvB : v ∈ B := mem_filter.mpr ⟨hv, rfl⟩
  have hsub : (S.filter (fun w => G.Adj v w ∨ (part v = part w ∧ v ≠ w))) ⊆
      G.neighborFinset v ∪ B.erase v := by
    intro w hw
    obtain ⟨hwS, ha | ⟨hp, hne⟩⟩ := mem_filter.mp hw
    · exact mem_union_left _ ((G.mem_neighborFinset v w).mpr ha)
    · exact mem_union_right _ (mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨hwS, hp.symm⟩⟩)
  have hcount := (card_le_card hsub).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree, card_erase_of_mem hvB] at hcount
  have hdeg := G.degree_le_maxDegree v
  change 3 ≤ B.card
  omega

/-- The residual cores with four vertices in every occupied block. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 2 → ∀ (part : V → V) (S : Finset V),
    4 < S.card → (∀ v ∈ S, (S.filter (fun w => part w = part v)).card = 4) →
    (∀ u ∈ S, 4 ≤ (S.filter (fun v => G.Adj u v ∨ (part u = part v ∧ u ≠ v))).card) →
    (∀ A B, A ∪ B = S →
      (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, part u ≠ part v) →
      let E := (B ×ˢ A).filter fun z => G.Adj z.1 z.2
      let R := fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)
      4 ≤ E.card ∧ (((∃ e ∈ E, ∃ e' ∈ E, R e.1 e'.1) ∧
        (∃ e ∈ E, ∃ e' ∈ E, R e.2 e'.2)) → 4 < E.card)) →
    (let K := G.induce (S : Set V);
      ¬ ∃ M : K.Subgraph, M.IsMatching ∧ ∀ v, K.degree v = 2 → v ∈ M.verts) →
    ∃ c : V → Fin 4, ∀ u ∈ S, ∀ v ∈ S,
      (G.Adj u v ∨ (part u = part v ∧ u ≠ v)) → c u ≠ c v

/-- The residual cores with a block of size three. Every occupied block has three or four vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 2 → ∀ (part : V → V) (S : Finset V),
    4 < S.card → (∀ x, (S.filter (fun v => part v = x)).card ≤ 4) →
    (∃ v ∈ S, (S.filter (fun w => part w = part v)).card = 3) →
    (∀ u ∈ S, 4 ≤ (S.filter (fun v => G.Adj u v ∨ (part u = part v ∧ u ≠ v))).card) →
    (∀ A B, A ∪ B = S →
      (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, part u ≠ part v) →
      let E := (B ×ˢ A).filter fun z => G.Adj z.1 z.2
      let R := fun u v => G.Adj u v ∨ (part u = part v ∧ u ≠ v)
      4 ≤ E.card ∧ (((∃ e ∈ E, ∃ e' ∈ E, R e.1 e'.1) ∧
        (∃ e ∈ E, ∃ e' ∈ E, R e.2 e'.2)) → 4 < E.card)) →
    (let K := G.induce (S : Set V);
      ¬ ∃ M : K.Subgraph, M.IsMatching ∧ ∀ v, K.degree v = 2 → v ∈ M.verts) →
    ∃ c : V → Fin 4, ∀ u ∈ S, ∀ v ∈ S,
      (G.Adj u v ∨ (part u = part v ∧ u ≠ v)) → c u ≠ c v

private theorem induced_block_count {V : Type} [Fintype V] [DecidableEq V]
    (part : V → V) (S : Finset V) (x : V) :
    (univ.filter (fun v : ↥(S : Set V) => part v = x)).card ≤
      (S.filter (fun v => part v = x)).card := by
  let e : ↥(S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← card_map e]
  apply card_le_card
  intro v hv
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
  exact mem_filter.mpr ⟨w.property, (mem_filter.mp hw).2⟩

theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R2.H1 := by
  classical
  intro big mixed V _ _ G _ D hdlo hdhi hdeg part S hsize hblock hmin hcut
  let K := G.induce (S : Set V)
  have hK : K.maxDegree ≤ D := by
    apply K.maxDegree_le_of_forall_degree_le
    intro v
    exact induced_degree_bound G (S : Set V) v D ((G.degree_le_maxDegree v.val).trans hdeg)
  have fiber (x : V) : (univ.filter (fun v : ↥(S : Set V) => part v = x)).card ≤ 2 * D :=
    (induced_block_count part S x).trans (hblock x)
  rcases (show D = 1 ∨ D = 2 from by omega) with rfl | rfl
  · obtain ⟨d, hadj, hparts⟩ := matching_colors K (fun v : ↥(S : Set V) => part v) hK fiber
    let c (v : V) : Fin 2 := if h : v ∈ S then d ⟨v, h⟩ else 0
    refine ⟨c, ?_⟩
    intro u hu v hv harc
    simp only [c, dif_pos hu, dif_pos hv]
    rcases harc with ha | ⟨hp, hne⟩
    · exact hadj ⟨u, hu⟩ ⟨v, hv⟩ ha
    · exact hparts ⟨u, hu⟩ ⟨v, hv⟩ hp (fun he => hne (congrArg Subtype.val he))
  · by_cases hm : ∃ M : K.Subgraph, M.IsMatching ∧ ∀ v, K.degree v = 2 → v ∈ M.verts
    · obtain ⟨M, hM, hm⟩ := hm
      obtain ⟨d, hadj, hparts⟩ := four_colors_of_matching K (fun v : ↥(S : Set V) => part v) hK fiber M hM hm
      let c (v : V) : Fin 4 := if h : v ∈ S then d ⟨v, h⟩ else 0
      refine ⟨c, ?_⟩
      intro u hu v hv harc
      simp only [c, dif_pos hu, dif_pos hv]
      rcases harc with ha | ⟨hp, hne⟩
      · exact hadj ⟨u, hu⟩ ⟨v, hv⟩ ha
      · exact hparts ⟨u, hu⟩ ⟨v, hv⟩ hp (fun he => hne (congrArg Subtype.val he))
    · by_cases hsmall : ∃ v ∈ S, (S.filter (fun w => part w = part v)).card = 3
      · exact mixed V G hdeg part S hsize hblock hsmall hmin hcut hm
      · apply big V G hdeg part S hsize ?_ hmin hcut hm
        intro v hv
        have hlo := block_lower_bound G hdeg part S v hv (hmin v hv)
        have hhi := hblock (part v)
        have hne : (S.filter (fun w => part w = part v)).card ≠ 3 := fun h => hsmall ⟨v, hv, h⟩
        change (S.filter (fun w => part w = part v)).card ≤ 4 at hhi
        omega

end OMA.R_opg_strong_colorability_R2_H1_R1
