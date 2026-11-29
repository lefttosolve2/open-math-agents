import FormalConjectures.ErdosProblems.«87»
import Mathlib

/-! The elementary Ramsey existence and containment lemmas below are from
rickmanelius's reduction of Erdos87.erdos_87.parts.i (Apache-2.0).
The new reduction uses the disjoint-clique coloring on (k-1)(v-1) vertices
and a first moment bound to restrict the order and every subgraph density
of the remaining connected graphs. -/
namespace OMA.R_Erdos87_erdos_87_parts_ii_R2
open SimpleGraph Filter Finset

/-- Counting the two monochromatic possibilities for each injective vertex map. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (n : ℕ),
    2 * n ^ Fintype.card W < 2 ^ Nat.card H.edgeSet → n < diagonalGraphRamsey H

/-- The only family for which a uniform constant is still required. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      G.chromaticNumber = (k : ℕ∞) → ¬ completeGraph (Fin k) ⊑ G →
      4 * ((k-1) * (Fintype.card V-1)) < diagonalRamsey k →
      (∀ (W : Type) [Fintype W] (H : SimpleGraph W), H ⊑ G → 0 < Fintype.card W →
        Nat.card H.edgeSet < 2*k*Fintype.card W) →
      c * (diagonalRamsey k : ℝ) < (diagonalGraphRamsey G : ℝ)

lemma ramsey_finset {V : Type*} [DecidableEq V] (C : SimpleGraph V) [DecidableRel C.Adj] :
    ∀ s t : ℕ, ∀ S : Finset V, (s + t).choose s ≤ S.card →
      (∃ K ⊆ S, C.IsNClique s K) ∨ (∃ K ⊆ S, Cᶜ.IsNClique t K) := by
  intro s
  induction s with
  | zero =>
    intro t S _
    exact Or.inl ⟨∅, empty_subset _, by simp⟩
  | succ s ihs =>
    intro t
    induction t with
    | zero =>
      intro S _
      exact Or.inr ⟨∅, empty_subset _, by simp⟩
    | succ t iht =>
      intro S hS
      have hpos : 0 < S.card := by
        have : 0 < (s + 1 + (t + 1)).choose (s + 1) := Nat.choose_pos (by omega)
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      set N := (S.erase v).filter (fun w => C.Adj v w) with hN
      set M := (S.erase v).filter (fun w => ¬ C.Adj v w) with hM
      have hNM : N.card + M.card = S.card - 1 := by
        rw [hN, hM, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hpascal : (s + 1 + (t + 1)).choose (s + 1)
          = (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
        rw [show s + 1 + (t + 1) = (s + (t + 1)) + 1 by omega, Nat.choose_succ_succ,
          show s + (t + 1) = s + 1 + t by omega]
      have hNsub : N ⊆ S := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
      have hMsub : M ⊆ S := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
      by_cases hNbig : (s + (t + 1)).choose s ≤ N.card
      · rcases ihs (t + 1) N hNbig with ⟨K, hKN, hK⟩ | ⟨K, hKN, hK⟩
        · left
          refine ⟨insert v K, ?_, ?_⟩
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hv
            · exact hNsub (hKN hw)
          · exact hK.insert (fun b hb => (Finset.mem_filter.mp (hKN hb)).2)
        · exact Or.inr ⟨K, hKN.trans hNsub, hK⟩
      · have hMbig : (s + 1 + t).choose (s + 1) ≤ M.card := by omega
        rcases iht M hMbig with ⟨K, hKM, hK⟩ | ⟨K, hKM, hK⟩
        · exact Or.inl ⟨K, hKM.trans hMsub, hK⟩
        · right
          refine ⟨insert v K, ?_, ?_⟩
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hv
            · exact hMsub (hKM hw)
          · refine hK.insert (fun b hb => ?_)
            have hbM := Finset.mem_filter.mp (hKM hb)
            rw [SimpleGraph.compl_adj]
            exact ⟨fun h => (Finset.mem_erase.mp hbM.1).1 h.symm, hbM.2⟩

/-- Every graph on `m` vertices is contained in `K_m`. -/
lemma isContained_completeGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ⊑ completeGraph (Fin (Fintype.card V)) :=
  ⟨⟨⟨Fintype.equivFin V, fun {_ _} h => by
      simpa [completeGraph] using (Fintype.equivFin V).injective.ne (G.ne_of_adj h)⟩,
    (Fintype.equivFin V).injective⟩⟩

/-- Ramsey's theorem for a finite graph `G`: some `n` forces `G` in `C` or in `Cᶜ` for every graph
`C` on `n` vertices, so `R(G)` is a genuine minimum. -/
lemma ramsey_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    {n : ℕ | ∀ C : SimpleGraph (Fin n), G ⊑ C ∨ G ⊑ Cᶜ}.Nonempty := by
  classical
  refine ⟨(Fintype.card V + Fintype.card V).choose (Fintype.card V), fun C => ?_⟩
  have hK := isContained_completeGraph G
  rcases ramsey_finset C (Fintype.card V) (Fintype.card V) Finset.univ (by simp) with
    ⟨K, -, hKc⟩ | ⟨K, -, hKc⟩
  · left
    exact hK.trans ((not_cliqueFree_iff_top_isContained _).mp (fun h => h K hKc))
  · right
    exact hK.trans ((not_cliqueFree_iff_top_isContained _).mp (fun h => h K hKc))

/-- Monotonicity: `R(H) ≤ R(G)` when `H` is contained in `G`. -/
lemma graphRamsey_mono {W V : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (hHG : H ⊑ G) : graphRamsey H H ≤ graphRamsey G G := by
  unfold graphRamsey
  apply Nat.sInf_le
  intro C
  rcases Nat.sInf_mem (ramsey_nonempty G) C with h | h
  · exact Or.inl (hHG.trans h)
  · exact Or.inr (hHG.trans h)

lemma clique_upper (k : ℕ) : diagonalRamsey k ≤ 2 ^ (k+k) := by
  classical
  apply le_trans _ (Nat.choose_le_two_pow (k+k) k)
  apply Nat.sInf_le
  intro C
  rcases ramsey_finset C k k univ (by simp) with ⟨K,_,hK⟩ | ⟨K,_,hK⟩
  · exact Or.inl ((not_cliqueFree_iff_top_isContained _).mp (fun h => h K hK))
  · exact Or.inr ((not_cliqueFree_iff_top_isContained _).mp (fun h => h K hK))

lemma cluster_bound {V : Type} [Fintype V] (G : SimpleGraph V) (j : ℕ)
    (hc : G.Connected) (hn : ¬ G.Colorable j) :
    j * (Fintype.card V-1) < diagonalGraphRamsey G := by
  classical
  by_contra! hbad
  let r := diagonalGraphRamsey G
  obtain ⟨e⟩ : Nonempty (Fin r ↪ Fin j × Fin (Fintype.card V-1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [r] using hbad)
  let C := (completeGraph (Fin j)).comap (fun x : Fin r => (e x).1)
  rcases Nat.sInf_mem (ramsey_nonempty G) C with ⟨f⟩ | ⟨f⟩
  · exact hn ⟨Coloring.mk (fun x => (e (f x)).1) (fun h => f.toHom.map_rel h)⟩
  · have hs {x y : V} (h : G.Adj x y) : (e (f x)).1 = (e (f y)).1 := by
      have ha := ((compl_adj C _ _).mp (f.toHom.map_rel h)).2
      by_contra hne
      exact ha hne
    have hall (u v : V) : (e (f u)).1 = (e (f v)).1 := by
      obtain ⟨p⟩ := hc u v
      induction p with
      | nil => rfl
      | cons h p ih => exact (hs h).trans ih
    have hi : Function.Injective (fun x : V => (e (f x)).2) :=
      fun x y h => f.injective (e.injective (Prod.ext (hall x y) h))
    have hz := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at hz
    have hp := Fintype.card_pos_iff.mpr hc.nonempty
    omega

lemma dense_bound (first : H1) {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (j : ℕ) (hin : H ⊑ G) (hw : 0 < Fintype.card W)
    (hd : 2*(j+1)*Fintype.card W ≤ Nat.card H.edgeSet) :
    (diagonalRamsey (j+1) : ℝ)/4 < (diagonalGraphRamsey G : ℝ) := by
  let n := 2 ^ (2*j)
  have hmono : diagonalGraphRamsey H ≤ diagonalGraphRamsey G := graphRamsey_mono hin
  have he : 2*n^Fintype.card W < 2^Nat.card H.edgeSet := by
    have hlt : (2*j)*Fintype.card W+1 < Nat.card H.edgeSet := by nlinarith
    calc
      _ = 2 ^ ((2*j)*Fintype.card W+1) := by rw [pow_succ,pow_mul]; exact Nat.mul_comm ..
      _ < _ := pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hlt
  have hn := (first W H n he).trans_le hmono
  have hk : diagonalRamsey (j+1) ≤ 4*n := calc
    _ ≤ 2 ^ ((j+1)+(j+1)) := clique_upper _
    _ = _ := by rw [show (j+1)+(j+1)=2*j+2 by omega, pow_add]; dsimp [n]; ring
  have h1 : (diagonalRamsey (j+1):ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast hk
  have h2 : (n:ℝ) < diagonalGraphRamsey G := by exact_mod_cast hn
  linarith

theorem main : H1 → H2 → type_of% @Erdos87.erdos_87.parts.ii := by
  classical
  rintro first ⟨b,hb,hard⟩
  let c := min b (1/4 : ℝ)
  refine ⟨c,lt_min hb (by norm_num),?_⟩
  filter_upwards [hard,eventually_gt_atTop (0:ℕ)] with k hhard hk
  intro V inst G hchi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hcol := (chromaticNumber_eq_iff_colorable_not_colorable (G:=G) (n:=j)).mp
    (by simpa only [Nat.cast_succ] using hchi)
  obtain ⟨D,hd⟩ : ∃ D : G.ConnectedComponent, ¬ D.toSimpleGraph.Colorable j := by
    by_contra! hn
    exact hcol.2 (colorable_iff_forall_connectedComponent.mpr hn)
  letI : Fintype D := Fintype.ofFinite D
  have hinc : D.toSimpleGraph ⊑ G := ⟨D.toSimpleGraph_hom.toCopy Subtype.val_injective⟩
  have hdc : D.toSimpleGraph.chromaticNumber = ((j+1:ℕ):ℕ∞) := by
    rw [Nat.cast_succ,chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨colorable_iff_forall_connectedComponent.mp hcol.1 D,hd⟩
  have hm : (diagonalGraphRamsey D.toSimpleGraph:ℝ) ≤ diagonalGraphRamsey G := by
    exact_mod_cast (graphRamsey_mono hinc)
  let R : ℝ := diagonalRamsey (j+1)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hq : c * R ≤ R/4 := by
    have := mul_le_mul_of_nonneg_right (min_le_right b (1/4:ℝ)) hR
    dsimp only [c]; linarith
  apply lt_of_lt_of_le _ hm
  by_cases full : completeGraph (Fin (j+1)) ⊑ D.toSimpleGraph
  · have hlow : R ≤ (diagonalGraphRamsey D.toSimpleGraph:ℝ) := by
      exact_mod_cast (graphRamsey_mono full)
    have hsz : Fintype.card (Fin (j+1)) ≤ diagonalRamsey (j+1) := by
      obtain ⟨f⟩ | ⟨f⟩ := Nat.sInf_mem (ramsey_nonempty (completeGraph (Fin (j+1))))
        (⊥ : SimpleGraph (Fin (diagonalRamsey (j+1))))
      all_goals simpa using (Fintype.card_le_of_embedding f.toEmbedding)
    simp only [Fintype.card_fin] at hsz
    have hrpos : 0 < R := by dsimp [R]; exact_mod_cast (show 0 < diagonalRamsey (j+1) by omega)
    linarith
  by_cases hsmall : 4 * (j * (Fintype.card D-1)) < diagonalRamsey (j+1)
  · by_cases thin : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H ⊑ D.toSimpleGraph →
        0 < Fintype.card W → Nat.card H.edgeSet < 2*(j+1)*Fintype.card W
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) hR)
        (hhard D D.toSimpleGraph D.connected_toSimpleGraph hdc full (by simpa using hsmall) thin)
    · push_neg at thin
      obtain ⟨W,wi,H,hin,hw,he⟩ := thin
      letI := wi
      exact hq.trans_lt (dense_bound first _ H j hin hw he)
  · have hx : diagonalRamsey (j+1) ≤ 4 * (j*(Fintype.card D-1)) := le_of_not_gt hsmall
    have hcc := cluster_bound D.toSimpleGraph j D.connected_toSimpleGraph hd
    have hr : R ≤ 4*((j*(Fintype.card D-1):ℕ):ℝ) := by exact_mod_cast hx
    have hl : ((j*(Fintype.card D-1):ℕ):ℝ) < diagonalGraphRamsey D.toSimpleGraph := by exact_mod_cast hcc
    linarith
end OMA.R_Erdos87_erdos_87_parts_ii_R2
