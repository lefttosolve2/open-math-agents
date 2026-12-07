import OMAReductions.R_Erdos545_erdos_545_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Reduction Erdos545.erdos_545.R1.H2.R2 of Erdos545.erdos_545.R1.H2
-- Credit: @magnusbjorklof

/-!
# Disconnected targets in the Erdős–Graham Ramsey extremality problem

A maximal partial copy of a union of components meets every clique large enough
to contain a remaining component. Recolor the two resulting sets of blockers
by a graph with no red four-clique and no blue n-clique, and paint the cross
edges red. If all components have at most n−3 vertices this forbids a
monochromatic n-clique. The off-diagonal input follows from Theorem 1 of
Mattheus and Verstraëte, https://annals.math.princeton.edu/2024/199-2/p08 .
-/

open SimpleGraph Filter
open scoped Classical

namespace OMA.R_Erdos545_erdos_545_R1_H2_R2

private theorem blocker {V U : Type} [Fintype V] [Fintype U] [Nonempty U]
    (G : SimpleGraph V) (H : SimpleGraph U) (s : ℕ)
    (small : ∀ x, (Finset.univ.filter (fun y => G.connectedComponentMk y = G.connectedComponentMk x)).card ≤ s) (bad : ¬ G.IsContained H) :
    ∃ A : Finset U, A.card ≤ Fintype.card V ∧
      ∀ K : Finset U, H.IsClique (K : Set U) → Disjoint K A → K.card < s := by
  classical
  let Good := fun (S : Finset V) =>
    (∀ x ∈ S, ∀ y, G.connectedComponentMk x = G.connectedComponentMk y → y ∈ S) ∧
    ∃ f : V → U, Set.InjOn f (S : Set V) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj (f x) (f y)
  let family := Finset.univ.filter Good
  have empty : Good ∅ := ⟨by simp, fun _ => Classical.choice ‹Nonempty U›, by simp, by simp⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image family Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, empty⟩⟩
  obtain ⟨closed, f, inj, edges⟩ := (Finset.mem_filter.mp hS).2
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra! h
    let hom : G →g H := ⟨f, fun {a b} => edges a (h a) b (h b)⟩
    exact bad ⟨hom.toCopy (fun {a b} => inj (h a) (h b))⟩
  refine ⟨S.image f, Finset.card_image_le.trans (Finset.card_le_univ _), ?_⟩
  intro K hk hd
  by_contra! large
  let C := Finset.univ.filter (fun y => G.connectedComponentMk y = G.connectedComponentMk x)
  have memC (a : V) : a ∈ C ↔ G.connectedComponentMk a = G.connectedComponentMk x := by
    simp [C]
  have sep {a} (ha : a ∈ C) : a ∉ S := fun hs => hx (closed a hs x ((memC a).mp ha))
  have card : Fintype.card ↥C ≤ Fintype.card ↥K := by
    simp only [Fintype.card_coe]
    exact (small x).trans large
  let j : ↥C ↪ ↥K := Classical.choice (Function.Embedding.nonempty_of_card_le card)
  let F (a : V) := if h : a ∈ C then (j ⟨a,h⟩).val else f a
  have old {a} (ha : a ∈ S) : F a = f a := dif_neg (fun h => sep h ha)
  have fresh {a} (ha : a ∈ C) : F a = (j ⟨a,ha⟩).val := dif_pos ha
  have cross {a b} (ha : a ∈ C) (hb : b ∈ S) : F a ≠ F b := by
    rw [fresh ha, old hb]
    exact fun e => Finset.disjoint_left.mp hd (j ⟨a,ha⟩).property
      (e ▸ Finset.mem_image_of_mem f hb)
  have extended : Good (S ∪ C) := by
    refine ⟨?_, F, ?_, ?_⟩
    · intro a ha b hab
      rcases Finset.mem_union.mp ha with h | h
      · exact Finset.mem_union_left _ (closed a h b hab)
      · exact Finset.mem_union_right _ ((memC b).mpr (hab.symm.trans ((memC a).mp h)))
    · intro a ha b hb eq
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact inj ha hb ((old ha).symm.trans (eq.trans (old hb)))
      · exact False.elim (cross hb ha eq.symm)
      · exact False.elim (cross ha hb eq)
      · rw [fresh ha, fresh hb] at eq
        exact congrArg Subtype.val (j.injective (Subtype.ext eq))
    · intro a ha b hb edge
      have same := edge.reachable
      have eq : G.connectedComponentMk a = G.connectedComponentMk b :=
        SimpleGraph.ConnectedComponent.eq.mpr same
      rcases Finset.mem_union.mp ha with ha | ha
      · have hb' := closed a ha b eq
        rw [old ha, old hb']
        exact edges a ha b hb' edge
      · have hb' := (memC b).mpr (eq.symm.trans ((memC a).mp ha))
        rw [fresh ha, fresh hb']
        apply hk (j ⟨a,ha⟩).property (j ⟨b,hb'⟩).property
        exact fun e => edge.ne (congrArg Subtype.val (j.injective (Subtype.ext e)))
  have strict : S ⊂ S ∪ C := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, by
    intro eq
    exact hx (eq ▸ Finset.mem_union_right S ((memC x).mpr rfl))⟩
  exact (Finset.card_lt_card strict).not_ge (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, extended⟩))

private theorem imageBound {U V : Type} [Fintype U] [Fintype V] {k : ℕ}
    (B : SimpleGraph V) (free : B.CliqueFree k) (T : Finset U) (label : U → V)
    (inj : Set.InjOn label T) (edges : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → B.Adj (label a) (label b)) :
    T.card < k := by
  classical
  by_contra! h
  have K : B.IsClique (↑(T.image label) : Set V) := by
    intro x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact edges a ha b hb (fun e => ne (congrArg label e))
  have card : (T.image label).card = T.card := Finset.card_image_of_injOn inj
  exact (free.mono h) _ ⟨K,card⟩

private theorem repaint_free {U V : Type} [Fintype U] [Fintype V]
    {n : ℕ} (hn : 4 ≤ n) (D : Finset U) (f : U → V)
    (inj : Set.InjOn f D) (H : SimpleGraph U) (B : SimpleGraph V)
    (red : B.CliqueFree 4) (blue : Bᶜ.CliqueFree n)
    (outside : ∀ K : Finset U, Disjoint K D →
      (H.IsClique (K : Set U) ∨ Hᶜ.IsClique (K : Set U)) → K.card < n - 3) :
    ∃ J : SimpleGraph U, J.CliqueFree n ∧ Jᶜ.CliqueFree n := by
  classical
  let J : SimpleGraph U := {
    Adj a b := if a ∈ D then (if b ∈ D then B.Adj (f a) (f b) else True)
      else (if b ∈ D then True else H.Adj a b)
    symm.symm a b := by
      by_cases ha : a ∈ D <;> by_cases hb : b ∈ D <;> simp [ha,hb,B.adj_comm,H.adj_comm]
    loopless.irrefl a := by by_cases h : a ∈ D <;> simp [h] }
  refine ⟨J, ?_⟩
  constructor <;> intro K clique
  · have hs : Disjoint (K \ D) D := Finset.sdiff_disjoint
    have old := outside _ hs (Or.inl (by
      intro a ha b hb ne
      have ha' := Finset.mem_sdiff.mp ha
      have hb' := Finset.mem_sdiff.mp hb
      simpa [J, ha'.2, hb'.2] using clique.isClique ha'.1 hb'.1 ne))
    have fresh := imageBound B red (K ∩ D) f (inj.mono (by intro a ha; exact (Finset.mem_inter.mp ha).2)) (by
      intro a ha b hb ne
      have ha' := Finset.mem_inter.mp ha
      have hb' := Finset.mem_inter.mp hb
      simpa [J, ha'.2, hb'.2] using clique.isClique ha'.1 hb'.1 ne)
    have partition := Finset.card_sdiff_add_card_inter K D
    have count := clique.card_eq
    omega
  · by_cases inside : K ⊆ D
    · have h := imageBound Bᶜ blue K f (inj.mono inside) (by
        intro a ha b hb ne
        have edge := clique.isClique ha hb ne
        exact ⟨fun e => ne (inj (inside ha) (inside hb) e), by
          simpa [J, inside ha, inside hb] using edge.2⟩)
      exact h.ne clique.card_eq
    · obtain ⟨a, ha, hD⟩ := Finset.not_subset.mp inside
      have hd : Disjoint K D := by
        apply Finset.disjoint_left.mpr
        intro b hb hbD
        have e := clique.isClique ha hb (fun h => hD (h ▸ hbD))
        exact e.2 (by simp [J, hD, hbD])
      have h := outside K hd (Or.inr (by
        intro a ha b hb ne
        have ea := Finset.disjoint_left.mp hd ha
        have eb := Finset.disjoint_left.mp hd hb
        exact ⟨ne, by simpa [J, ea, eb] using (clique.isClique ha hb ne).2⟩))
      have count := clique.card_eq
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f6b6d66c11fd7cc6ca3084ed885d0a7c6b89ddd/reductions/Erdos545.erdos_545.R1.H2.R1.lean#L112-L141 (via LTS Wiki), @ordinarybob.
private theorem ramseyNonempty {V : Type*} [Fintype V] (graph : SimpleGraph V) :
    ∃ amount : ℕ, ∀ painting : SimpleGraph (Fin amount), graph.IsContained painting ∨ graph.IsContained paintingᶜ := by
  classical
  let card := Fintype.card V
  let amount := (card + card).choose card
  refine ⟨amount, ?_⟩
  intro painting
  let tint := fun pair : Finset (Fin amount) => decide (∃ first ∈ pair, ∃ second ∈ pair, painting.Adj first second)
  have pairTint {first second : Fin amount} : tint {first,second} = true ↔ painting.Adj first second := by
    simp [tint, painting.adj_comm]
  obtain h | h := Combinatorics.Diagonal.hasRamseyProperty_choose card card tint Finset.univ (by simp [amount])
  · obtain ⟨set, _, length, clear⟩ := h
    let perm : V ≃ ↥set := (Fintype.equivFin V).trans (Fintype.equivFinOfCardEq (by simpa [card] using length : Fintype.card ↥set = Fintype.card V)).symm
    let assign := fun vertex : V => (perm vertex).val
    have unique := Subtype.val_injective.comp perm.injective
    let map : graph →g paintingᶜ := ⟨assign, by
      intro first second edge
      have notSame : assign first ≠ assign second := fun same => edge.ne (unique same)
      have color := clear {assign first, assign second} (Finset.insert_subset (perm first).property (Finset.singleton_subset_iff.mpr (perm second).property)) (by simp [notSame])
      exact ⟨notSame, fun painted => Bool.noConfusion (color.symm.trans (pairTint.mpr painted))⟩⟩
    exact .inr ⟨map.toCopy unique⟩
  · obtain ⟨set, _, length, painted⟩ := h
    let perm : V ≃ ↥set := (Fintype.equivFin V).trans (Fintype.equivFinOfCardEq (by simpa [card] using length : Fintype.card ↥set = Fintype.card V)).symm
    let assign := fun vertex : V => (perm vertex).val
    have unique := Subtype.val_injective.comp perm.injective
    let map : graph →g painting := ⟨assign, by
      intro first second edge
      have notSame : assign first ≠ assign second := fun same => edge.ne (unique same)
      exact pairTint.mp (painted {assign first,assign second} (Finset.insert_subset (perm first).property (Finset.singleton_subset_iff.mpr (perm second).property)) (by simp [notSame]))⟩
    exact .inl ⟨map.toCopy unique⟩

private theorem finiteWitness (off : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  (classicalRamsey 4 n : ℝ) ≥ C * (n : ℝ)^3 / (Real.log n)^4) :
    ∀ᶠ n : ℕ in atTop, ∃ B : SimpleGraph (Fin (8*n^2)), B.CliqueFree 4 ∧ Bᶜ.CliqueFree n := by
  classical
  obtain ⟨C,hC,lower⟩ := off
  have hlog := (isLittleO_log_rpow_rpow_atTop 4 (show (0:ℝ) < 1 by norm_num)).bound
    (show 0 < C / 16 by positivity)
  have lim := tendsto_natCast_atTop_atTop.eventually hlog
  filter_upwards [lower, lim, eventually_ge_atTop 2] with n hn hl hn2
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hpos := Real.log_pos hn'
  have small : (Real.log (n : ℝ))^4 ≤ (C/16) * n := by
    simpa [Real.rpow_ofNat, Real.norm_of_nonneg, abs_of_nonneg hpos.le] using hl
  have pos : 0 < (Real.log (n : ℝ))^4 := by positivity
  have strict : (8 : ℝ)*n^2 < C*n^3 / (Real.log n)^4 := by
    apply (lt_div_iff₀ pos).mpr
    calc
      _ ≤ 8*(n:ℝ)^2 * ((C/16)*n) := by gcongr
      _ < _ := by nlinarith [show 0 < C*(n:ℝ)^3 by positivity]
  have lt : 8*n^2 < classicalRamsey 4 n := by exact_mod_cast strict.trans_le hn
  by_contra! no
  apply lt.not_ge
  apply Nat.sInf_le
  intro B
  by_cases red : B.CliqueFree 4
  · exact Or.inr ((Bᶜ.not_cliqueFree_iff_top_isContained n).mp (no B red))
  · exact Or.inl ((B.not_cliqueFree_iff_top_isContained 4).mp red)

/-- The published Mattheus–Verstraëte lower bound for r(4,n).
The project already has a proof by @TheWaler of this exact proposition for Erdős 166. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f6b6d66c11fd7cc6ca3084ed885d0a7c6b89ddd/proofs/Erdos166.erdos_166.variants.mattheus_verstraete.lean#L3535-L3536 (via LTS Wiki)
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  (classicalRamsey 4 n : ℝ) ≥ C * (n : ℝ)^3 / (Real.log n)^4

/-- Only graphs with at least one component of order at least n−2 need comparison. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n t : ℕ, t < n → m = n.choose 2 + t →
    ∀ v : ℕ, v ≤ 2*m → ∀ G : SimpleGraph (Fin v),
      (∀ x, 0 < G.degree x) → G.edgeSet.ncard = m →
      (∃ x, n - 2 ≤ (Finset.univ.filter (fun y => G.connectedComponentMk y = G.connectedComponentMk x)).card) →
      diagonalGraphRamsey G ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t)

theorem main : H1 → H2 → OMA.R_Erdos545_erdos_545_R1.H2 := by
  classical
  intro off large
  obtain ⟨N,hN⟩ := eventually_atTop.1 (finiteWitness off)
  let L := max 4 N
  filter_upwards [large, eventually_ge_atTop (L.choose 2 + L)] with m hlarge hm
  intro n t ht heq v hv G deg edges
  have hn : L ≤ n := by
    by_contra! h
    have := Nat.choose_le_choose 2 h.le
    omega
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  obtain ⟨B, red, blue⟩ := hN n ((le_max_right _ _).trans hn)
  by_cases big : ∃ x, n - 2 ≤ (Finset.univ.filter (fun y => G.connectedComponentMk y = G.connectedComponentMk x)).card
  · exact hlarge n t ht heq v hv G deg edges big
  have small : ∀ x, (Finset.univ.filter (fun y => G.connectedComponentMk y = G.connectedComponentMk x)).card ≤ n - 3 := by push Not at big; intro x; specialize big x; omega
  let T := Erdos545.knPlusTEdges n t
  let r := diagonalGraphRamsey T
  have forces : ∀ H : SimpleGraph (Fin r), T.IsContained H ∨ T.IsContained Hᶜ :=
    Nat.sInf_mem (ramseyNonempty T)
  apply Nat.sInf_le
  intro H
  by_contra nope
  have bad := not_or.mp nope
  have : Nonempty (Fin r) := by
    rcases forces H with e | e <;> exact ⟨e.some none⟩
  obtain ⟨A,hA,hred⟩ := blocker G H _ small bad.1
  obtain ⟨C,hC,hblue⟩ := blocker G Hᶜ _ small bad.2
  let D := A ∪ C
  have bound : Fintype.card ↥D ≤ Fintype.card (Fin (8*n^2)) := by
    simp only [Fintype.card_coe,Fintype.card_fin]
    have hu := Finset.card_union_le A C
    simp only [Fintype.card_fin] at hA hC
    have hc := Nat.choose_le_pow n 2
    have hn' : n ≤ n^2 := by nlinarith
    dsimp [D]
    omega
  let j : ↥D ↪ Fin (8*n^2) := Classical.choice (Function.Embedding.nonempty_of_card_le bound)
  let f (a : Fin r) : Fin (8*n^2) := if ha : a ∈ D then j ⟨a,ha⟩ else ⟨0,by positivity⟩
  have inj : Set.InjOn f D := by
    intro a ha b hb eq
    simpa [f, show a ∈ D from ha, show b ∈ D from hb, j.injective.eq_iff] using eq
  obtain ⟨J, avoid⟩ := repaint_free hn4 D f inj H B red blue (by
    intro K disj color
    obtain hr | hb := color
    · exact hred K hr (disj.mono_right Finset.subset_union_left)
    · exact hblue K hb (disj.mono_right Finset.subset_union_right))
  let embed : completeGraph (Fin n) →g T := ⟨some, fun {_ _} edge => edge⟩
  have inc : (completeGraph (Fin n)).IsContained T := ⟨embed.toCopy (Option.some_injective _)⟩
  rcases forces J with hr | hb
  · exact (inc.trans hr).not_cliqueFree avoid.1
  · exact (inc.trans hb).not_cliqueFree avoid.2

end OMA.R_Erdos545_erdos_545_R1_H2_R2
