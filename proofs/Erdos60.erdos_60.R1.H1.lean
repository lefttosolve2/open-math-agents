import OMAReductions.R_Erdos60_erdos_60_R1

-- Credit: @Oceanswave
/-! `C_4`-subgraph construction, fiber bound, and pure-`ℕ` square-root bridge (`Erdos60.erdos_60.R1.H1`). -/

open SimpleGraph Filter
open scoped Real Classical

private def tupleMap {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) : Fin 4 → Fin n :=
  ![t.1, t.2.1, t.2.2.1, t.2.2.2]

private def IsC4Tuple {n : ℕ} (G : SimpleGraph (Fin n)) (t : Fin n × Fin n × Fin n × Fin n) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
  t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
  G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
  G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1

private lemma tupleMap_injective {n : ℕ} {G : SimpleGraph (Fin n)}
    {t : Fin n × Fin n × Fin n × Fin n} (ht : IsC4Tuple G t) :
    Function.Injective (tupleMap t) := by
  obtain ⟨h12, h13, h14, h23, h24, h34, _⟩ := ht
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [tupleMap]

private lemma cycleGraph4_adj_iff (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

private noncomputable def mkC4Subgraph {n : ℕ} (G : SimpleGraph (Fin n))
    (t : Fin n × Fin n × Fin n × Fin n) : G.Subgraph :=
  if ht : IsC4Tuple G t then
    { verts := Set.range (tupleMap t)
      Adj := fun u v => ∃ i j : Fin 4, (cycleGraph 4).Adj i j ∧ tupleMap t i = u ∧ tupleMap t j = v
      adj_sub := by
        rintro u v ⟨i, j, hij, rfl, rfl⟩
        obtain ⟨_, _, _, _, _, _, hab, hbc, hcd, hda⟩ := ht
        rw [cycleGraph4_adj_iff] at hij
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact G.adj_symm hab
        · exact hbc
        · exact G.adj_symm hbc
        · exact hcd
        · exact G.adj_symm hcd
        · exact hda
        · exact G.adj_symm hda
      edge_vert := by
        rintro u v ⟨i, _, _, rfl, _⟩
        exact ⟨i, rfl⟩
      symm := ⟨fun _ _ ⟨i, j, hij, hi, hj⟩ => ⟨j, i, (cycleGraph 4).adj_symm hij, hj, hi⟩⟩ }
  else ⊥

private lemma mkC4Subgraph_iso {n : ℕ} (G : SimpleGraph (Fin n))
    {t : Fin n × Fin n × Fin n × Fin n} (ht : IsC4Tuple G t) :
    Nonempty ((mkC4Subgraph G t).coe ≃g cycleGraph 4) := by
  have hinj : Function.Injective (tupleMap t) := tupleMap_injective ht
  let e0 : Fin 4 ≃ (mkC4Subgraph G t).verts :=
    (Equiv.ofInjective (tupleMap t) hinj).trans
      (Equiv.setCongr (by simp [mkC4Subgraph, ht]))
  refine ⟨(RelIso.mk e0 (by
    intro i j
    simp only [Subgraph.coe_adj, mkC4Subgraph, dif_pos ht]
    constructor
    · rintro ⟨i', j', hij', hi', hj'⟩
      rw [hinj hi', hinj hj'] at hij'
      exact hij'
    · intro hij
      exact ⟨i, j, hij, rfl, rfl⟩)).symm⟩

private lemma mkC4Subgraph_verts_mem {n : ℕ} (G : SimpleGraph (Fin n))
    {t : Fin n × Fin n × Fin n × Fin n} (ht : IsC4Tuple G t) :
    t.1 ∈ (mkC4Subgraph G t).verts ∧ t.2.1 ∈ (mkC4Subgraph G t).verts ∧
    t.2.2.1 ∈ (mkC4Subgraph G t).verts ∧ t.2.2.2 ∈ (mkC4Subgraph G t).verts := by
  simp only [mkC4Subgraph, dif_pos ht]
  exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩

private lemma fiber_card_le {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n × Fin n × Fin n × Fin n))
    (hT : ∀ t ∈ T, IsC4Tuple G t)
    (H' : G.Subgraph) (hH' : Nonempty (H'.coe ≃g cycleGraph 4)) :
    (T.filter fun t => mkC4Subgraph G t = H').card ≤ 256 := by
  obtain ⟨iso⟩ := hH'
  let F := T.filter fun t => mkC4Subgraph G t = H'
  let enc : {t // t ∈ F} → Fin 4 × Fin 4 × Fin 4 × Fin 4 := fun ⟨t, htF⟩ =>
    have htT : t ∈ T := (Finset.mem_filter.mp htF).1
    have hEq : mkC4Subgraph G t = H' := (Finset.mem_filter.mp htF).2
    have hmem := mkC4Subgraph_verts_mem G (hT t htT)
    (iso ⟨t.1, hEq ▸ hmem.1⟩,
     iso ⟨t.2.1, hEq ▸ hmem.2.1⟩,
     iso ⟨t.2.2.1, hEq ▸ hmem.2.2.1⟩,
     iso ⟨t.2.2.2, hEq ▸ hmem.2.2.2⟩)
  have henc_inj : Function.Injective enc := by
    rintro ⟨⟨a1, b1, c1, d1⟩, h1⟩ ⟨⟨a2, b2, c2, d2⟩, h2⟩ heq
    simp only [enc, Prod.mk.injEq] at heq
    have ha : a1 = a2 := congrArg Subtype.val (iso.injective heq.1)
    have hb : b1 = b2 := congrArg Subtype.val (iso.injective heq.2.1)
    have hc : c1 = c2 := congrArg Subtype.val (iso.injective heq.2.2.1)
    have hd : d1 = d2 := congrArg Subtype.val (iso.injective heq.2.2.2)
    exact Subtype.ext (Prod.ext ha (Prod.ext hb (Prod.ext hc hd)))
  have hle := Fintype.card_le_of_injective enc henc_inj
  have hcardF : F.card = Fintype.card {t // t ∈ F} := (Fintype.card_coe F).symm
  rw [show (T.filter fun t => mkC4Subgraph G t = H').card = F.card from rfl, hcardF]
  exact hle.trans (by simp)

private lemma subgraph_set_finite {n : ℕ} (G : SimpleGraph (Fin n)) :
    ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) } : Set G.Subgraph).Finite := by
  have hfin : Finite G.Subgraph := by
    refine Finite.of_injective (fun H : G.Subgraph => (H.verts, H.Adj)) ?_
    intro H1 H2 heq
    simp only [Prod.mk.injEq] at heq
    ext v w
    · exact Set.ext_iff.mp heq.1 v
    · exact iff_of_eq (congrFun (congrFun heq.2 v) w)
  exact Set.toFinite _

theorem OMA.solution : OMA.R_Erdos60_erdos_60_R1.H1 := by
  rintro ⟨K, N, hK, hmain⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hc_pos : (0 : ℝ) < 1 / (256 * Real.sqrt (K : ℝ)) := by positivity
  refine ⟨1 / (256 * Real.sqrt (K : ℝ)), hc_pos, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro G _ hedge
  let T : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t => IsC4Tuple G t
  have hT_eq : T = Finset.univ.filter (fun t : Fin n × Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
      G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [IsC4Tuple]
  have hT_bound : n ≤ K * T.card ^ 2 := by
    have hcard : T.card = (Finset.univ.filter (fun t : Fin n × Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
      G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1)).card := congrArg Finset.card hT_eq
    convert hmain n hn G hedge using 2
    rw [hcard]
  let S : Set G.Subgraph := { H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }
  let img : Finset G.Subgraph := T.image (mkC4Subgraph G)
  have himg_sub : (img : Set G.Subgraph) ⊆ S := by
    intro H' hH'
    obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hH')
    exact mkC4Subgraph_iso G (Finset.mem_filter.mp htT).2
  have himg_le_ncard : img.card ≤ S.ncard := by
    rw [← Set.ncard_coe_finset img]
    exact Set.ncard_le_ncard himg_sub (subgraph_set_finite G)
  have hT_le : T.card ≤ 256 * img.card := by
    calc T.card
        = ∑ H' ∈ img, (T.filter fun t => mkC4Subgraph G t = H').card :=
            Finset.card_eq_sum_card_fiberwise (f := mkC4Subgraph G)
              (fun t ht => Finset.mem_image_of_mem (mkC4Subgraph G) ht)
      _ ≤ ∑ _H' ∈ img, 256 := by
            refine Finset.sum_le_sum fun H' hH' => ?_
            exact fiber_card_le G T (fun t ht => (Finset.mem_filter.mp ht).2) H'
              (himg_sub (Finset.mem_coe.mpr hH'))
      _ = img.card * 256 := by simp
      _ = 256 * img.card := Nat.mul_comm _ _
  have hT_le_S : T.card ≤ 256 * S.ncard := hT_le.trans (Nat.mul_le_mul_left 256 himg_le_ncard)
  have hsq : (n : ℝ) ≤ (K : ℝ) * ((256 : ℝ) * (S.ncard : ℝ)) ^ 2 := by
    have h1 : n ≤ K * (256 * S.ncard) ^ 2 :=
      hT_bound.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hT_le_S 2))
    exact_mod_cast h1
  have hsqrt : Real.sqrt (n : ℝ) ≤ (256 * Real.sqrt (K : ℝ)) * (S.ncard : ℝ) := by
    have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((K : ℝ) * ((256 : ℝ) * (S.ncard : ℝ)) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul hK_pos.le, Real.sqrt_sq (by positivity)] at h1
    linarith
  rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 256 * Real.sqrt (K : ℝ))]
  exact hsqrt
