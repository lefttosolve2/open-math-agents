import OMAStatements.S_opg_strong_edge_colouring_conjecture

/-!
# Strong edge-colouring conjecture: connected components, Δ ≤ 2 greedy 5-coloring, and bipartite split

Unconditionally proves:
1. Full connected-component decomposition for strong edge-colourings (reusing the same color palette
   across distinct connected components, since edges in different components are neither incident nor
   joined by any edge).
2. Complete `Δ ≤ 2` resolution (`0` colors for `Δ = 0`, `1` color for `Δ = 1`, greedy `5`-coloring
   for `Δ = 2` via the distance-2 conflict bound `≤ 4`).

Reduces the remaining connected `Δ ≥ 3` graphs to three orthogonal hypotheses:
- `H1`: connected bipartite graphs with `3 ≤ G.maxDegree`,
- `H2`: connected non-bipartite graphs with `G.maxDegree = 3`,
- `H3`: connected non-bipartite graphs with `4 ≤ G.maxDegree`.
-/

namespace OMA.R_opg_strong_edge_colouring_conjecture_R3

open Classical OMA.S_opg_strong_edge_colouring_conjecture SimpleGraph

private lemma sym2_eq_of_mem {α : Type*} {a b : α} (hab : a ≠ b) {e : Sym2 α}
    (ha : a ∈ e) (hb : b ∈ e) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

private lemma budget_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    (if Even d₁ then 5 * d₁ ^ 2 / 4 else (5 * d₁ ^ 2 + 1 - 2 * d₁) / 4) ≤
      (if Even d₂ then 5 * d₂ ^ 2 / 4 else (5 * d₂ ^ 2 + 1 - 2 * d₂) / 4) := by
  by_cases h1 : Even d₁ <;> by_cases h2 : Even d₂ <;> simp only [h1, h2, ↓reduceIte]
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left h 2))
  · have hlt : d₁ < d₂ := lt_of_le_of_ne h (fun heq => h2 (heq ▸ h1))
    apply Nat.div_le_div_right
    have h1' : 5 * d₁ ^ 2 + 2 * d₂ ≤ 5 * d₂ ^ 2 + 1 := by nlinarith
    omega
  · apply Nat.div_le_div_right
    have hd1 : 1 ≤ d₁ := by
      by_contra h0
      have : d₁ = 0 := by omega
      subst this; exact h1 ⟨0, rfl⟩
    have h1' : 5 * d₁ ^ 2 + 1 ≤ 5 * d₂ ^ 2 + 2 * d₁ := by nlinarith
    omega
  · apply Nat.div_le_div_right
    have hd1 : 1 ≤ d₁ := by
      by_contra h0
      have : d₁ = 0 := by omega
      subst this; exact h1 ⟨0, rfl⟩
    have hpos : 2 * d₁ ≤ 5 * d₁ ^ 2 + 1 := by nlinarith
    have hpos2 : 2 * d₂ ≤ 5 * d₂ ^ 2 + 1 := by nlinarith
    have h1' : 5 * d₁ ^ 2 + 2 * d₂ ≤ 5 * d₂ ^ 2 + 2 * d₁ := by nlinarith
    omega

private lemma budget_bounds (d : ℕ) :
    let m := if Even d then 5 * d ^ 2 / 4 else (5 * d ^ 2 + 1 - 2 * d) / 4
    (Even d → 4 * m ≤ 5 * d ^ 2) ∧
    (Odd d → 4 * m + 2 * d ≤ 5 * d ^ 2 + 1) := by
  dsimp only
  constructor
  · intro he
    simp only [he, ↓reduceIte]
    exact Nat.mul_div_le (5 * d ^ 2) 4
  · intro ho
    have hne : ¬ Even d := Nat.not_even_iff_odd.mpr ho
    simp only [hne, ↓reduceIte]
    have h1 : 4 * ((5 * d ^ 2 + 1 - 2 * d) / 4) ≤ 5 * d ^ 2 + 1 - 2 * d := Nat.mul_div_le _ 4
    have h2 : 2 * d ≤ 5 * d ^ 2 + 1 := by nlinarith
    omega

private lemma le_budget_of_bounds {d m : ℕ}
    (he : Even d → 4 * m ≤ 5 * d ^ 2)
    (ho : Odd d → 4 * m + 2 * d ≤ 5 * d ^ 2 + 1) :
    m ≤ (if Even d then 5 * d ^ 2 / 4 else (5 * d ^ 2 + 1 - 2 * d) / 4) := by
  by_cases h : Even d
  · simp only [h, ↓reduceIte]
    have := he h
    omega
  · simp only [h, ↓reduceIte]
    have ho' : Odd d := Nat.not_even_iff_odd.mp h
    have := ho ho'
    have h2 : 2 * d ≤ 5 * d ^ 2 + 1 := by nlinarith
    omega

private lemma strong_color_maxDegree_zero {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h0 : G.maxDegree = 0) :
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1) := by
  have hemp : ∀ e : G.edgeSet, False := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hpos : 0 < G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr he⟩
      have hle := G.degree_le_maxDegree u
      omega
  refine ⟨0, fun e => (hemp e).elim, fun e => (hemp e).elim, ?_, ?_⟩
  · intro _; simp [h0]
  · intro ho; rw [h0] at ho; exact absurd ho (by decide)

private lemma strong_color_maxDegree_one {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h1 : G.maxDegree = 1) :
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1) := by
  refine ⟨1, fun _ => 0, ?_, ?_, ?_⟩
  · intro e f hne _ x hx y hy
    obtain ⟨x', hx'⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨y', hy'⟩ := Sym2.mem_iff_exists.mp hy
    have hxx' : G.Adj x x' := by have := e.2; rwa [hx'] at this
    have hyy' : G.Adj y y' := by have := f.2; rwa [hy'] at this
    have huniq : ∀ a b c, G.Adj a b → G.Adj a c → b = c := by
      intro a b c hab hac
      by_contra hbc
      have h2 : 2 ≤ G.degree a := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hzb | hzc
          · rw [hzb]; exact (mem_neighborFinset G a b).mpr hab
          · rw [hzc]; exact (mem_neighborFinset G a c).mpr hac
        calc 2 = ({b, c} : Finset V).card := (Finset.card_pair hbc).symm
          _ ≤ (G.neighborFinset a).card := Finset.card_le_card hsub
      have := G.degree_le_maxDegree a
      omega
    constructor
    · rintro rfl
      have hxy' : x' = y' := huniq x x' y' hxx' hyy'
      apply hne
      apply Subtype.ext
      rw [hx', hy', hxy']
    · intro hxy
      have hx'y : x' = y := huniq x x' y hxx' hxy
      have hy'x : y' = x := huniq y y' x hyy' hxy.symm
      apply hne
      apply Subtype.ext
      rw [hx', hy', hx'y, hy'x, Sym2.eq_swap]
  · intro he; rw [h1] at he; exact absurd he (by decide)
  · intro _; simp [h1]

private lemma strong_color_maxDegree_two {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h2 : G.maxDegree = 2) :
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1) := by
  let conf : G.edgeSet → G.edgeSet → Prop := fun e f =>
    e ≠ f ∧ ∃ x ∈ (e : Sym2 V), ∃ y ∈ (f : Sym2 V), x = y ∨ G.Adj x y
  have hconf_symm : ∀ e f, conf e f → conf f e := by
    rintro e f ⟨hne, x, hx, y, hy, hxy | hxy⟩
    · exact ⟨hne.symm, y, hy, x, hx, Or.inl hxy.symm⟩
    · exact ⟨hne.symm, y, hy, x, hx, Or.inr hxy.symm⟩
  have hother_card : ∀ (a b : V), G.Adj a b →
      (Finset.univ.filter (fun f : G.edgeSet => a ∈ (f : Sym2 V) ∧ b ∉ (f : Sym2 V))).card ≤ 1 := by
    intro a b hab
    have hmap : ∀ f ∈ Finset.univ.filter (fun f : G.edgeSet => a ∈ (f : Sym2 V) ∧ b ∉ (f : Sym2 V)),
        ∃ w ∈ (G.neighborFinset a).erase b, (f : Sym2 V) = s(a, w) := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨ha, hnb⟩
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp ha
      refine ⟨w, ?_, hw⟩
      rw [Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun hwb => hnb (by rw [hw, hwb]; exact Sym2.mem_mk_right a b), ?_⟩
      have := f.2; rwa [hw] at this
    choose g hg_mem hg_eq using hmap
    let S := Finset.univ.filter (fun f : G.edgeSet => a ∈ (f : Sym2 V) ∧ b ∉ (f : Sym2 V))
    have hle : S.card ≤ ((G.neighborFinset a).erase b).card := by
      calc S.card = S.attach.card := Finset.card_attach.symm
        _ = (S.attach.image (fun f => g f.1 f.2)).card := by
              symm
              refine Finset.card_image_of_injective _ ?_
              intro f₁ f₂ heq
              dsimp only at heq
              apply Subtype.ext; apply Subtype.ext
              rw [hg_eq f₁.1 f₁.2, hg_eq f₂.1 f₂.2, heq]
        _ ≤ ((G.neighborFinset a).erase b).card := by
              refine Finset.card_le_card fun w hw => ?_
              obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
              exact hg_mem f.1 f.2
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G a b).mpr hab),
      G.card_neighborFinset_eq_degree] at hle
    have := G.degree_le_maxDegree a
    change S.card ≤ 1
    omega
  have hdist2_card : ∀ (a b : V), G.Adj a b →
      (Finset.univ.filter (fun f : G.edgeSet =>
        a ∉ (f : Sym2 V) ∧ b ∉ (f : Sym2 V) ∧ ∃ y ∈ (f : Sym2 V), G.Adj a y)).card ≤ 1 := by
    intro a b hab
    by_cases hex : ∃ c : V, G.Adj a c ∧ c ≠ b
    · rcases hex with ⟨c, hac, hcb⟩
      have huniq : ∀ y, G.Adj a y → y ≠ b → y = c := by
        intro y hay hyb
        by_contra hyc
        have h3 : 3 ≤ G.degree a := by
          rw [← G.card_neighborFinset_eq_degree]
          have hsub : ({b, c, y} : Finset V) ⊆ G.neighborFinset a := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hzb | hzc | hzy
            · rw [hzb]; exact (mem_neighborFinset G a b).mpr hab
            · rw [hzc]; exact (mem_neighborFinset G a c).mpr hac
            · rw [hzy]; exact (mem_neighborFinset G a y).mpr hay
          have hc3 : ({b, c, y} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm hyc]
            · simp [hcb.symm, hyb.symm]
          calc 3 = ({b, c, y} : Finset V).card := hc3.symm
            _ ≤ (G.neighborFinset a).card := Finset.card_le_card hsub
        have := G.degree_le_maxDegree a
        omega
      have hsub : Finset.univ.filter (fun f : G.edgeSet =>
          a ∉ (f : Sym2 V) ∧ b ∉ (f : Sym2 V) ∧ ∃ y ∈ (f : Sym2 V), G.Adj a y) ⊆
          Finset.univ.filter (fun f : G.edgeSet => c ∈ (f : Sym2 V) ∧ a ∉ (f : Sym2 V)) := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hna, hnb, y, hyf, hay⟩
        have hyb : y ≠ b := fun h => hnb (h ▸ hyf)
        have hyc : y = c := huniq y hay hyb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc ▸ hyf, hna⟩
      exact (Finset.card_le_card hsub).trans (hother_card c a hac.symm)
    · push Not at hex
      have hemp : Finset.univ.filter (fun f : G.edgeSet =>
          a ∉ (f : Sym2 V) ∧ b ∉ (f : Sym2 V) ∧ ∃ y ∈ (f : Sym2 V), G.Adj a y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨_, hnb, y, hyf, hay⟩
        exact hnb (hex y hay ▸ hyf)
      simp [hemp]
  have hconf_card : ∀ e : G.edgeSet, (Finset.univ.filter (conf e)).card ≤ 4 := by
    rintro ⟨eVal, he⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      let A₁ := Finset.univ.filter (fun f : G.edgeSet => u ∈ (f : Sym2 V) ∧ v ∉ (f : Sym2 V))
      let A₂ := Finset.univ.filter (fun f : G.edgeSet => v ∈ (f : Sym2 V) ∧ u ∉ (f : Sym2 V))
      let B₁ := Finset.univ.filter (fun f : G.edgeSet =>
        u ∉ (f : Sym2 V) ∧ v ∉ (f : Sym2 V) ∧ ∃ y ∈ (f : Sym2 V), G.Adj u y)
      let B₂ := Finset.univ.filter (fun f : G.edgeSet =>
        v ∉ (f : Sym2 V) ∧ u ∉ (f : Sym2 V) ∧ ∃ y ∈ (f : Sym2 V), G.Adj v y)
      have hsub : Finset.univ.filter (conf ⟨s(u, v), he⟩) ⊆ (A₁ ∪ A₂) ∪ (B₁ ∪ B₂) := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hne, x, hx, y, hy, hxy⟩
        by_cases huf : u ∈ (f : Sym2 V)
        · have hnvf : v ∉ (f : Sym2 V) := by
            intro hvf
            apply hne
            apply Subtype.ext
            exact (sym2_eq_of_mem he.ne huf hvf).symm
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huf, hnvf⟩))
        · by_cases hvf : v ∈ (f : Sym2 V)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, huf⟩))
          · rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · rcases hxy with rfl | hadj
              · exact absurd hy huf
              · exact Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huf, hvf, y, hy, hadj⟩))
            · rcases hxy with rfl | hadj
              · exact absurd hy hvf
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, huf, y, hy, hadj⟩))
      have hA₁ : A₁.card ≤ 1 := hother_card u v he
      have hA₂ : A₂.card ≤ 1 := hother_card v u he.symm
      have hB₁ : B₁.card ≤ 1 := hdist2_card u v he
      have hB₂ : B₂.card ≤ 1 := hdist2_card v u he.symm
      calc (Finset.univ.filter (conf ⟨s(u, v), he⟩)).card
          ≤ ((A₁ ∪ A₂) ∪ (B₁ ∪ B₂)).card := Finset.card_le_card hsub
        _ ≤ (A₁ ∪ A₂).card + (B₁ ∪ B₂).card := Finset.card_union_le _ _
        _ ≤ (A₁.card + A₂.card) + (B₁.card + B₂.card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
        _ ≤ 4 := by omega
  have hS : ∀ S : Finset G.edgeSet, ∃ c : G.edgeSet → Fin 5,
      ∀ e ∈ S, ∀ f ∈ S, conf e f → c e ≠ c f := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let used : Finset (Fin 5) := (s.filter (conf a)).image c
      have hused : used.card < (Finset.univ : Finset (Fin 5)).card := by
        have h1 : used.card ≤ (Finset.univ.filter (conf a)).card :=
          (Finset.card_image_le).trans (Finset.card_le_card (fun f hf =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩))
        have h2 := hconf_card a
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun x => if x = a then col else c x, ?_⟩
      intro e he f hf hef
      rw [Finset.mem_insert] at he hf
      rcases he with rfl | he <;> rcases hf with rfl | hf
      · exact absurd rfl hef.1
      · have hfa : f ≠ e := fun h => ha (h ▸ hf)
        simp only [↓reduceIte, if_neg hfa]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hef⟩, heq.symm⟩)
      · have hea : e ≠ f := fun h => ha (h ▸ he)
        simp only [if_neg hea, ↓reduceIte]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hconf_symm e f hef⟩, heq⟩)
      · have hea : e ≠ a := fun h => ha (h ▸ he)
        have hfa : f ≠ a := fun h => ha (h ▸ hf)
        simp only [if_neg hea, if_neg hfa]
        exact hc e he f hf hef
  obtain ⟨c, hc⟩ := hS Finset.univ
  refine ⟨5, c, ?_, ?_, ?_⟩
  · intro e f hne hce x hx y hy
    constructor
    · intro hxy
      exact hc e (Finset.mem_univ _) f (Finset.mem_univ _) ⟨hne, x, hx, y, hy, Or.inl hxy⟩ hce
    · intro hadj
      exact hc e (Finset.mem_univ _) f (Finset.mem_univ _) ⟨hne, x, hx, y, hy, Or.inr hadj⟩ hce
  · intro _; simp [h2]
  · intro ho; rw [h2] at ho; exact absurd ho (by decide)

private lemma induce_component_connected {V : Type} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.induce {v : V | G.connectedComponentMk v = C}).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  have : Nonempty {v : V | G.connectedComponentMk v = C} := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (a.2.trans b.2.symm)
  suffices ∀ {x y : V} (w : G.Walk x y) (hx : G.connectedComponentMk x = C)
      (hy : G.connectedComponentMk y = C),
      (G.induce {v : V | G.connectedComponentMk v = C}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from this p a.2 b.2
  intro x y w
  induction w with
  | nil => intro hx _; exact Reachable.refl _
  | @cons u v w huv p ih =>
    intro hu hw
    have hv : G.connectedComponentMk v = C :=
      (ConnectedComponent.sound huv.reachable).symm.trans hu
    have huv' : (G.induce {v : V | G.connectedComponentMk v = C}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    exact huv'.reachable.trans (ih hv hw)

private lemma induce_maxDegree_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Set V) [Fintype P] [DecidableRel (G.induce P).Adj] :
    (G.induce P).maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have hle : (G.induce P).degree v ≤ G.degree v.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢
      exact hw
    · intro a _ b _ h
      exact Subtype.ext h
  exact hle.trans (G.degree_le_maxDegree v.1)

/-- Strong edge-colouring conjecture for connected bipartite graphs with `Δ ≥ 3`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.Colorable 2 → 3 ≤ G.maxDegree →
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

/-- Strong edge-colouring conjecture for connected non-bipartite graphs with `Δ = 3`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → G.maxDegree = 3 →
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

/-- Strong edge-colouring conjecture for connected non-bipartite graphs with `Δ ≥ 4`. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → 4 ≤ G.maxDegree →
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_strong_edge_colouring_conjecture.main := by
  intro h1 h2 h3 V _ G _
  let M : ℕ := if Even G.maxDegree then 5 * G.maxDegree ^ 2 / 4
    else (5 * G.maxDegree ^ 2 + 1 - 2 * G.maxDegree) / 4
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ c : (G.induce {v : V | G.connectedComponentMk v = C}).edgeSet → Fin M,
        IsStrongEdgeColouring (G.induce {v : V | G.connectedComponentMk v = C}) c := by
    intro C
    let GC := G.induce {v : V | G.connectedComponentMk v = C}
    have hconn : GC.Connected := induce_component_connected G C
    have hΔC : GC.maxDegree ≤ G.maxDegree := induce_maxDegree_le G _
    have hraw : ∃ (m : ℕ) (c : GC.edgeSet → Fin m), IsStrongEdgeColouring GC c ∧
        (Even GC.maxDegree → 4 * m ≤ 5 * GC.maxDegree ^ 2) ∧
        (Odd GC.maxDegree → 4 * m + 2 * GC.maxDegree ≤ 5 * GC.maxDegree ^ 2 + 1) := by
      by_cases h0 : GC.maxDegree = 0
      · exact strong_color_maxDegree_zero GC h0
      · by_cases h1d : GC.maxDegree = 1
        · exact strong_color_maxDegree_one GC h1d
        · by_cases h2d : GC.maxDegree = 2
          · exact strong_color_maxDegree_two GC h2d
          · by_cases hbip : GC.Colorable 2
            · exact h1 _ GC hconn hbip (by omega)
            · by_cases h3d : GC.maxDegree = 3
              · exact h2 _ GC hconn hbip h3d
              · exact h3 _ GC hconn hbip (by omega)
    rcases hraw with ⟨m, c, hc, he, ho⟩
    have hmM : m ≤ M := (le_budget_of_bounds he ho).trans (budget_mono hΔC)
    refine ⟨fun e => Fin.castLE hmM (c e), ?_⟩
    intro e f hne hce
    exact hc e f hne (Fin.castLE_injective hmM hce)
  choose cC hcC using hcomp
  have hedgeC : ∀ e : G.edgeSet, ∃ C : G.ConnectedComponent,
      ∀ v ∈ (e : Sym2 V), G.connectedComponentMk v = C := by
    rintro ⟨eVal, he⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      refine ⟨G.connectedComponentMk u, ?_⟩
      intro w hw
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact (ConnectedComponent.sound he.reachable).symm
  choose eComp heComp using hedgeC
  have hlift : ∀ e : G.edgeSet,
      ∃ e' : (G.induce {v : V | G.connectedComponentMk v = eComp e}).edgeSet,
        (e'.1).map Subtype.val = (e : Sym2 V) := by
    rintro ⟨eVal, he⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      have hu := heComp ⟨s(u, v), he⟩ u (Sym2.mem_mk_left u v)
      have hv := heComp ⟨s(u, v), he⟩ v (Sym2.mem_mk_right u v)
      refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩, by simp⟩
  choose liftE hliftE using hlift
  refine ⟨M, fun e => cC (eComp e) (liftE e), ?_, (budget_bounds G.maxDegree).1, (budget_bounds G.maxDegree).2⟩
  intro e f hne hcol x hx y hy
  by_cases hC : eComp e = eComp f
  · have hcast : ∀ (C₁ C₂ : G.ConnectedComponent) (heq : C₁ = C₂)
        (e₁' : (G.induce {v : V | G.connectedComponentMk v = C₁}).edgeSet)
        (e₂' : (G.induce {v : V | G.connectedComponentMk v = C₂}).edgeSet),
        (e₁'.1).map Subtype.val = (e : Sym2 V) →
        (e₂'.1).map Subtype.val = (f : Sym2 V) →
        cC C₁ e₁' = cC C₂ e₂' →
        G.connectedComponentMk x = C₁ → G.connectedComponentMk y = C₂ →
        x ≠ y ∧ ¬ G.Adj x y := by
      intro C₁ C₂ heq
      subst heq
      intro e₁' e₂' h1' h2' hcol' hxC₁ hyC₁
      have hx' : (⟨x, hxC₁⟩ : {v : V | G.connectedComponentMk v = C₁}) ∈ e₁'.1 := by
        have hm : x ∈ (e₁'.1).map Subtype.val := by rwa [h1']
        rw [Sym2.mem_map] at hm
        rcases hm with ⟨a, ha, hax⟩
        have : a = ⟨x, hxC₁⟩ := Subtype.ext hax
        exact this ▸ ha
      have hy' : (⟨y, hyC₁⟩ : {v : V | G.connectedComponentMk v = C₁}) ∈ e₂'.1 := by
        have hm : y ∈ (e₂'.1).map Subtype.val := by rwa [h2']
        rw [Sym2.mem_map] at hm
        rcases hm with ⟨b, hb, hby⟩
        have : b = ⟨y, hyC₁⟩ := Subtype.ext hby
        exact this ▸ hb
      have hne' : e₁' ≠ e₂' := by
        intro h
        apply hne
        apply Subtype.ext
        rw [← h1', ← h2', h]
      have hres := hcC C₁ e₁' e₂' hne' hcol' ⟨x, hxC₁⟩ hx' ⟨y, hyC₁⟩ hy'
      exact ⟨fun h => hres.1 (Subtype.ext h), hres.2⟩
    exact hcast (eComp e) (eComp f) hC (liftE e) (liftE f) (hliftE e) (hliftE f) hcol (heComp e x hx) (heComp f y hy)
  · constructor
    · rintro rfl
      exact hC ((heComp e x hx).symm.trans (heComp f x hy))
    · intro hadj
      exact hC ((heComp e x hx).symm.trans
        ((ConnectedComponent.sound hadj.reachable).trans (heComp f y hy)))

end OMA.R_opg_strong_edge_colouring_conjecture_R3
