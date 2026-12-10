import OMAReductions.R_Erdos159_erdos_159_R2_H1_R1

/-!
Large Radius-Two Ball Extraction in Girth-at-Least-Five Graphs

Proves `OMA.R_Erdos159_erdos_159_R2_H1_R1.H1`: every nonempty `m`-vertex graph `G` with no
triangles, no 4-cycles, and no independent `n`-set (`1 ≤ n`) contains a radius-two ball `B` around
some vertex `center` satisfying `(m : ℝ) ≤ 2 * (n : ℝ) * (Real.sqrt (B.card : ℝ) + 1)`.

1. By Turan-style minimum-degree deletion (`turan_deg_sum`), absence of an independent `n`-set gives
   `(m : ℝ) ^ 2 ≤ (n : ℝ) * ∑ v, (deg v + 1)`.
2. Because `G` has girth at least 5, the radius-two ball `ball2 G v` has exact cardinality
   `1 + deg v + ∑ u ∈ N v, (deg u - 1)`, so summing over all `v` yields
   `∑ v, (ball2 G v).card = m + ∑ v, (deg v) ^ 2`.
3. Picking `center` maximizing `(ball2 G v).card` and applying Cauchy-Schwarz yields
   `(∑ v, deg v) ^ 2 ≤ m ^ 2 * (ball2 G center).card`, hence
   `m ≤ n * (Real.sqrt (ball2 G center).card + 1) ≤ 2 * n * (Real.sqrt (ball2 G center).card + 1)`.
-/

namespace OMA.Erdos159Ball

open SimpleGraph Finset
open scoped Classical BigOperators

private lemma no_indep_of_not_contained {n m : ℕ} {G : SimpleGraph (Fin m)}
    (hind : ¬ (completeGraph (Fin n)).IsContained Gᶜ)
    (I : Finset (Fin m)) (hcard : I.card = n)
    (hI : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) : False := by
  apply hind
  apply ((Gᶜ).not_cliqueFree_iff_top_isContained n).mp
  intro hfree
  refine hfree I ⟨?_, hcard⟩
  intro a ha b hb hab
  exact ⟨hab, hI a ha b hb hab⟩

private lemma turan_deg_sum {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∀ (k : ℕ) (S : Finset (Fin m)),
      (∀ I : Finset (Fin m), I ⊆ S → I.card = k →
        ¬ (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b)) →
      (S.card : ℝ) ^ 2 ≤ (k : ℝ) * ∑ v ∈ S, (((S.filter (G.Adj v)).card : ℝ) + 1)
  | 0, S, hno =>
    (hno ∅ (Finset.empty_subset S) rfl (fun _ ha => absurd ha (Finset.notMem_empty _))).elim
  | k + 1, S, hno => by
    by_cases hS : S = ∅
    · subst hS; simp
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S (fun u => (S.filter (G.Adj u)).card) hSne
      by_cases hk0 : k = 0
      · subst hk0
        exfalso
        refine hno {v} (Finset.singleton_subset_iff.mpr hvS) (Finset.card_singleton v) ?_
        intro a ha b hb hab
        exact absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hab
      · let d : ℕ := (S.filter (G.Adj v)).card
        let Nv : Finset (Fin m) := insert v (S.filter (G.Adj v))
        let S' : Finset (Fin m) := S \ Nv
        have hv_not : v ∉ S.filter (G.Adj v) := fun h =>
          G.loopless.irrefl v (Finset.mem_filter.mp h).2
        have hNv_card : Nv.card = d + 1 := Finset.card_insert_of_notMem hv_not
        have hNv_sub : Nv ⊆ S := Finset.insert_subset hvS (Finset.filter_subset _ _)
        have hS_union : Nv ∪ S' = S := Finset.union_sdiff_of_subset hNv_sub
        have hdisj : Disjoint Nv S' := Finset.disjoint_sdiff
        have hS_card : S.card = (d + 1) + S'.card := by
          rw [← hS_union, Finset.card_union_of_disjoint hdisj, hNv_card]
        have hno' : ∀ I : Finset (Fin m), I ⊆ S' → I.card = k →
            ¬ (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) := by
          intro I hIS' hIc hI
          have hv_notI : v ∉ I := fun hvI =>
            (Finset.mem_sdiff.mp (hIS' hvI)).2 (Finset.mem_insert_self v _)
          refine hno (insert v I)
            (Finset.insert_subset hvS (hIS'.trans Finset.sdiff_subset))
            (by rw [Finset.card_insert_of_notMem hv_notI, hIc]) ?_
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haI <;>
          rcases Finset.mem_insert.mp hb with rfl | hbI
          · exact absurd rfl hab
          · intro hadj
            have hbS' := Finset.mem_sdiff.mp (hIS' hbI)
            exact hbS'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbS'.1, hadj⟩))
          · intro hadj
            have haS' := Finset.mem_sdiff.mp (hIS' haI)
            exact haS'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haS'.1, G.adj_symm hadj⟩))
          · exact hI a haI b hbI hab
        have hIH := turan_deg_sum G k S' hno'
        have hsum_ge : ((d : ℝ) + 1) ^ 2 + ∑ u ∈ S', (((S'.filter (G.Adj u)).card : ℝ) + 1) ≤
            ∑ u ∈ S, (((S.filter (G.Adj u)).card : ℝ) + 1) := by
          have hsplit : ∑ u ∈ Nv ∪ S', (((S.filter (G.Adj u)).card : ℝ) + 1) =
              ∑ u ∈ Nv, (((S.filter (G.Adj u)).card : ℝ) + 1) +
              ∑ u ∈ S', (((S.filter (G.Adj u)).card : ℝ) + 1) :=
            Finset.sum_union hdisj
          rw [hS_union] at hsplit
          rw [hsplit]
          apply add_le_add
          · have hconst : ∑ _u ∈ Nv, ((d : ℝ) + 1) ≤
                ∑ u ∈ Nv, (((S.filter (G.Adj u)).card : ℝ) + 1) :=
              Finset.sum_le_sum fun u hu => by
                have hdu : d ≤ (S.filter (G.Adj u)).card := hvmin u (hNv_sub hu)
                have : (d : ℝ) ≤ ((S.filter (G.Adj u)).card : ℝ) := by exact_mod_cast hdu
                linarith
            rw [Finset.sum_const, nsmul_eq_mul, hNv_card] at hconst
            push_cast at hconst
            nlinarith
          · exact Finset.sum_le_sum fun u _ => by
              have hle : (S'.filter (G.Adj u)).card ≤ (S.filter (G.Adj u)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
              have : ((S'.filter (G.Adj u)).card : ℝ) ≤ ((S.filter (G.Adj u)).card : ℝ) := by
                exact_mod_cast hle
              linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hS_cast : (S.card : ℝ) = ((d : ℝ) + 1) + (S'.card : ℝ) := by
          rw [hS_card]; push_cast; ring
        have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have hmul : (k : ℝ) * (S.card : ℝ) ^ 2 ≤
            (k : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ u ∈ S, (((S.filter (G.Adj u)).card : ℝ) + 1)) := by
          have h1 : ((k : ℝ) + 1) * (S'.card : ℝ) ^ 2 ≤
              ((k : ℝ) + 1) * ((k : ℝ) * ∑ u ∈ S', (((S'.filter (G.Adj u)).card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hIH (by positivity)
          have h2 : (k : ℝ) * ((k : ℝ) + 1) * (((d : ℝ) + 1) ^ 2 +
              ∑ u ∈ S', (((S'.filter (G.Adj u)).card : ℝ) + 1)) ≤
              (k : ℝ) * ((k : ℝ) + 1) * ∑ u ∈ S, (((S.filter (G.Adj u)).card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
          have hsq : 0 ≤ ((k : ℝ) * ((d : ℝ) + 1) - (S'.card : ℝ)) ^ 2 := sq_nonneg _
          have halg : (k : ℝ) * (((d : ℝ) + 1) + (S'.card : ℝ)) ^ 2 +
              ((k : ℝ) * ((d : ℝ) + 1) - (S'.card : ℝ)) ^ 2 =
              (k : ℝ) * ((k : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) * (S'.card : ℝ) ^ 2 := by
            ring
          rw [hS_cast, hcast_k]
          linarith
        exact le_of_mul_le_mul_left hmul hk_pos

private noncomputable def nbrs {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (G.Adj v)

private noncomputable def ball2 {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) : Finset (Fin m) :=
  insert v (nbrs G v ∪ (nbrs G v).biUnion (fun u => (nbrs G u).erase v))

private lemma ball2_spec {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) :
    v ∈ ball2 G v ∧ ∀ z ∈ ball2 G v, z = v ∨ G.Adj v z ∨
      ∃ u ∈ ball2 G v, G.Adj v u ∧ G.Adj u z := by
  refine ⟨Finset.mem_insert_self v _, fun z hz => ?_⟩
  rcases Finset.mem_insert.mp hz with rfl | hrest
  · exact Or.inl rfl
  · rcases Finset.mem_union.mp hrest with h1 | h2
    · exact Or.inr (Or.inl (Finset.mem_filter.mp h1).2)
    · obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp h2
      have huB : u ∈ ball2 G v :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)
      exact Or.inr (Or.inr ⟨u, huB, (Finset.mem_filter.mp hu).2,
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzu)).2⟩)

private lemma ball2_card {m : ℕ} (G : SimpleGraph (Fin m))
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hC3 : G.CliqueFree 3) (v : Fin m) :
    (ball2 G v).card = 1 + (nbrs G v).card + ∑ u ∈ nbrs G v, ((nbrs G u).card - 1) := by
  have hv_not1 : v ∉ nbrs G v := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hv_not2 : v ∉ (nbrs G v).biUnion (fun u => (nbrs G u).erase v) := by
    intro h
    obtain ⟨u, _, hvu⟩ := Finset.mem_biUnion.mp h
    exact (Finset.notMem_erase v _) hvu
  have hv_not : v ∉ nbrs G v ∪ (nbrs G v).biUnion (fun u => (nbrs G u).erase v) :=
    fun h => (Finset.mem_union.mp h).elim hv_not1 hv_not2
  have hdisj12 : Disjoint (nbrs G v) ((nbrs G v).biUnion (fun u => (nbrs G u).erase v)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp hz2
    have hvz : G.Adj v z := (Finset.mem_filter.mp hz1).2
    have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
    have huz : G.Adj u z := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzu)).2
    have hne_vu : v ≠ u := G.ne_of_adj hvu
    have hne_vz : v ≠ z := G.ne_of_adj hvz
    have hne_uz : u ≠ z := G.ne_of_adj huz
    refine hC3 {v, u, z} ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hvu
      · exact hvz
      · exact G.adj_symm hvu
      · exact absurd rfl hab
      · exact huz
      · exact G.adj_symm hvz
      · exact G.adj_symm huz
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem (by simp [hne_vu, hne_vz]),
        Finset.card_pair hne_uz]
  have hpair : Set.PairwiseDisjoint (nbrs G v : Set (Fin m)) (fun u => (nbrs G u).erase v) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    have hzv : z ≠ v := (Finset.mem_erase.mp hz₁).1
    have hv1 : G.Adj u₁ v := G.adj_symm (Finset.mem_filter.mp hu₁).2
    have hv2 : G.Adj u₂ v := G.adj_symm (Finset.mem_filter.mp hu₂).2
    have hz1' : G.Adj u₁ z := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₁)).2
    have hz2' : G.Adj u₂ z := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₂)).2
    exact hzv (OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique G hC4 hne hv1 hv2 hz1' hz2').symm
  dsimp only [ball2]
  rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj12,
    Finset.card_biUnion hpair]
  have hsum_eq : ∑ u ∈ nbrs G v, ((nbrs G u).erase v).card =
      ∑ u ∈ nbrs G v, ((nbrs G u).card - 1) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hvu : v ∈ nbrs G u := Finset.mem_filter.mpr ⟨Finset.mem_univ v, G.adj_symm (Finset.mem_filter.mp hu).2⟩
    exact Finset.card_erase_of_mem hvu
  rw [hsum_eq]
  omega

private lemma sum_ball2_card {m : ℕ} (G : SimpleGraph (Fin m))
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hC3 : G.CliqueFree 3) :
    ∑ v : Fin m, (ball2 G v).card = m + ∑ v : Fin m, (nbrs G v).card ^ 2 := by
  have hstep : ∑ v : Fin m, (ball2 G v).card =
      ∑ v : Fin m, (1 + (nbrs G v).card + ∑ u ∈ nbrs G v, ((nbrs G u).card - 1)) :=
    Finset.sum_congr rfl fun v _ => ball2_card G hC4 hC3 v
  rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hdbl : ∑ v : Fin m, ∑ u ∈ nbrs G v, ((nbrs G u).card - 1) =
      ∑ u : Fin m, (nbrs G u).card * ((nbrs G u).card - 1) := by
    calc ∑ v : Fin m, ∑ u ∈ nbrs G v, ((nbrs G u).card - 1)
        = ∑ v : Fin m, ∑ u : Fin m, if G.Adj v u then (nbrs G u).card - 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [nbrs, Finset.sum_filter]
      _ = ∑ u : Fin m, ∑ v : Fin m, if G.Adj v u then (nbrs G u).card - 1 else 0 :=
            Finset.sum_comm
      _ = ∑ u : Fin m, ∑ v ∈ nbrs G u, ((nbrs G u).card - 1) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [nbrs, Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases h : G.Adj v u
            · rw [if_pos h, if_pos (G.adj_symm h)]
            · rw [if_neg h, if_neg (fun h' => h (G.adj_symm h'))]
      _ = ∑ u : Fin m, (nbrs G u).card * ((nbrs G u).card - 1) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_const, smul_eq_mul]
  rw [hdbl, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  cases h : (nbrs G v).card with
  | zero => rfl
  | succ d => simp [sq]; ring

end OMA.Erdos159Ball

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R2_H1_R1.H1 := by
  intro n m G _ hm hC4 hC3 hind
  classical
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨center, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun v => (OMA.Erdos159Ball.ball2 G v).card) huniv_ne
  refine ⟨OMA.Erdos159Ball.ball2 G center, center, OMA.Erdos159Ball.ball2_spec G center, ?_⟩
  have hturan := OMA.Erdos159Ball.turan_deg_sum G n Finset.univ (fun I _ hIc hI =>
    OMA.Erdos159Ball.no_indep_of_not_contained hind I hIc hI)
  rw [Finset.card_univ, Fintype.card_fin] at hturan
  have hsum_le : ∑ v : Fin m, (OMA.Erdos159Ball.ball2 G v).card ≤
      m * (OMA.Erdos159Ball.ball2 G center).card := by
    calc ∑ v : Fin m, (OMA.Erdos159Ball.ball2 G v).card
        ≤ ∑ _v : Fin m, (OMA.Erdos159Ball.ball2 G center).card :=
          Finset.sum_le_sum fun v _ => hmax v (Finset.mem_univ v)
      _ = m * (OMA.Erdos159Ball.ball2 G center).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsq_nat : ∑ v : Fin m, (OMA.Erdos159Ball.nbrs G v).card ^ 2 ≤
      m * (OMA.Erdos159Ball.ball2 G center).card := by
    have hball := OMA.Erdos159Ball.sum_ball2_card G hC4 hC3
    omega
  have hsq_real : ∑ v : Fin m, ((OMA.Erdos159Ball.nbrs G v).card : ℝ) ^ 2 ≤
      (m : ℝ) * ((OMA.Erdos159Ball.ball2 G center).card : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsq_nat
    push_cast at h
    exact h
  have hcs : (∑ v : Fin m, ((OMA.Erdos159Ball.nbrs G v).card : ℝ)) ^ 2 ≤
      (m : ℝ) * ∑ v : Fin m, ((OMA.Erdos159Ball.nbrs G v).card : ℝ) ^ 2 := by
    let f : Fin m → ℝ := fun v => ((OMA.Erdos159Ball.nbrs G v).card : ℝ)
    have hnn : 0 ≤ ∑ v : Fin m, ∑ w : Fin m, (f v - f w) ^ 2 :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => sq_nonneg _
    have hexp : ∑ v : Fin m, ∑ w : Fin m, (f v - f w) ^ 2 =
        2 * ((m : ℝ) * ∑ v : Fin m, f v ^ 2 - (∑ v : Fin m, f v) ^ 2) := by
      have h1 : ∀ v : Fin m, ∑ w : Fin m, (f v - f w) ^ 2 =
          (m : ℝ) * f v ^ 2 - 2 * f v * ∑ w : Fin m, f w + ∑ w : Fin m, f w ^ 2 := by
        intro v
        have hsub : ∀ w : Fin m, (f v - f w) ^ 2 = f v ^ 2 - 2 * f v * f w + f w ^ 2 :=
          fun w => by ring
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    linarith
  have hsum_deg_sq : (∑ v : Fin m, ((OMA.Erdos159Ball.nbrs G v).card : ℝ)) ^ 2 ≤
      ((m : ℝ) * Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ)) ^ 2 := by
    calc (∑ v : Fin m, ((OMA.Erdos159Ball.nbrs G v).card : ℝ)) ^ 2
        ≤ (m : ℝ) * ∑ v : Fin m, ((OMA.Erdos159Ball.nbrs G v).card : ℝ) ^ 2 := hcs
      _ ≤ (m : ℝ) * ((m : ℝ) * ((OMA.Erdos159Ball.ball2 G center).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_real (Nat.cast_nonneg m)
      _ = ((m : ℝ) * Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hsum_deg : ∑ v : Fin m, ((OMA.Erdos159Ball.nbrs G v).card : ℝ) ≤
      (m : ℝ) * Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ) := by
    by_contra hlt
    have hgt : (m : ℝ) * Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ) <
        ∑ v : Fin m, ((OMA.Erdos159Ball.nbrs G v).card : ℝ) := lt_of_not_ge hlt
    have hnn_rhs : 0 ≤ (m : ℝ) * Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ) :=
      mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg _)
    nlinarith
  have hsum_plus : ∑ v : Fin m, (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1) ≤
      (m : ℝ) * (Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    change (∑ v : Fin m, ((OMA.Erdos159Ball.nbrs G v).card : ℝ)) + (m : ℝ) ≤ _
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_bound : (m : ℝ) * (m : ℝ) ≤
      (m : ℝ) * ((n : ℝ) * (Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ) + 1)) := by
    calc (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 := (sq _).symm
      _ ≤ (n : ℝ) * ∑ v : Fin m, (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1) := hturan
      _ ≤ (n : ℝ) * ((m : ℝ) * (Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsum_plus (Nat.cast_nonneg n)
      _ = (m : ℝ) * ((n : ℝ) * (Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ) + 1)) := by
          ring
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) * (Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ) + 1) :=
    le_of_mul_le_mul_left hm_bound hm_pos
  have hnn : 0 ≤ (n : ℝ) * (Real.sqrt ((OMA.Erdos159Ball.ball2 G center).card : ℝ) + 1) := by
    positivity
  linarith
