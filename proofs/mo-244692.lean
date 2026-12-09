import OMAStatements.S_mo_244692

open OMA.S_mo_244692
open Set hiding center
open scoped Sym2

private theorem square_closed (c : Cell) : IsClosed (square c) :=
  isClosed_Icc.prod isClosed_Icc

private theorem square_interior (c : Cell) :
    interior (square c) =
      Ioo ((center c).1 - 2) ((center c).1 + 2) ×ˢ
      Ioo ((center c).2 - 2) ((center c).2 + 2) := by
  simp only [square, interior_prod_eq, interior_Icc]

private theorem square_disk : Nonempty (square 0 ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  let e := Complex.equivRealProdCLM
  let S := e ⁻¹' square 0
  have hconv : Convex ℝ S := by
    exact (convex_Icc _ _ |>.prod (convex_Icc _ _)).linear_preimage e.toLinearMap
  have hcomp : IsCompact S :=
    e.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have hzero : (0 : ℝ × ℝ) ∈ interior (square 0) := by
    rw [square_interior]
    norm_num [center]
  have hne : (interior S).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact e.continuous.continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp hzero)
  obtain ⟨h, -, hclose, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hcomp.isBounded
  rw [hcomp.isClosed.closure_eq] at hclose
  let eS : S ≃ₜ square 0 := e.toHomeomorph.subtype (fun _ => Iff.rfl)
  exact ⟨eS.symm.trans ((h.image S).trans (Homeomorph.setCongr hclose))⟩

private theorem square_translate (c : Cell) :
    square c = (fun p => center c + p) '' square 0 := by
  have hzero : square 0 = Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by simp [square, center]
  rw [hzero]
  ext p
  constructor
  · rintro ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩
    refine ⟨p - center c, ?_, by abel⟩
    change (-(2 : ℝ) ≤ p.1 - (center c).1 ∧ p.1 - (center c).1 ≤ 2) ∧
      (-(2 : ℝ) ≤ p.2 - (center c).2 ∧ p.2 - (center c).2 ≤ 2)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨q, hq, rfl⟩
    change (-(2 : ℝ) ≤ q.1 ∧ q.1 ≤ 2) ∧ (-(2 : ℝ) ≤ q.2 ∧ q.2 ≤ 2) at hq
    change (_ - 2 ≤ (center c).1 + q.1 ∧ (center c).1 + q.1 ≤ _ + 2) ∧
      (_ - 2 ≤ (center c).2 + q.2 ∧ (center c).2 + q.2 ≤ _ + 2)
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩

private theorem square_cover (p : ℝ × ℝ) : ∃ c : Cell, p ∈ square c := by
  have locate (x : ℝ) : ∃ k : ℤ, 4 * (k : ℝ) - 2 ≤ x ∧ x ≤ 4 * (k : ℝ) + 2 := by
    let k := ⌊(x + 2) / 4⌋
    have h₁ : (k : ℝ) ≤ (x + 2) / 4 := Int.floor_le _
    have h₂ : (x + 2) / 4 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨k, by linarith, by linarith⟩
  obtain ⟨a, ha⟩ := locate p.1
  obtain ⟨b, hb⟩ := locate p.2
  exact ⟨(a,b), ha, hb⟩

private theorem interior_cell_unique {c d : Cell} {p : ℝ × ℝ}
    (hc : p ∈ interior (square c)) (hd : p ∈ square d) : c = d := by
  have unique (a b : ℤ) (x : ℝ) (ha : 4 * (a : ℝ) - 2 < x ∧ x < 4 * (a : ℝ) + 2)
      (hb : 4 * (b : ℝ) - 2 ≤ x ∧ x ≤ 4 * (b : ℝ) + 2) : a = b := by
    have h₁ : (a : ℝ) < (b : ℝ) + 1 := by linarith [ha.1, hb.2]
    have h₂ : (b : ℝ) < (a : ℝ) + 1 := by linarith [ha.2, hb.1]
    have h₁' : a < b + 1 := by exact_mod_cast h₁
    have h₂' : b < a + 1 := by exact_mod_cast h₂
    omega
  rw [square_interior] at hc
  exact Prod.ext (unique _ _ _ hc.1 hd.1) (unique _ _ _ hc.2 hd.2)

private theorem square_overlap (c d : Cell) (hne : c ≠ d) :
    square c ∩ square d ⊆ frontier (square c) ∩ frontier (square d) := by
  rintro p ⟨hc,hd⟩
  rw [frontier, frontier, (square_closed c).closure_eq, (square_closed d).closure_eq]
  exact ⟨⟨hc, fun h => hne (interior_cell_unique h hd)⟩,
    ⟨hd, fun h => hne (interior_cell_unique h hc).symm⟩⟩

private theorem boundary_vertex : ∃ k : Fin 6, ray 0 k 1 ∈ frontier (square 0) := by
  refine ⟨0, ?_⟩
  rw [frontier, (square_closed 0).closure_eq, square_interior]
  norm_num [square, center, ray, spokes, smul_eq_mul]

private theorem ray_injective (c : Cell) (k : Fin 6) : Function.Injective (ray c k) := by
  intro t u h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases k <;> norm_num [ray, spokes, center, smul_eq_mul] at hx hy <;> linarith

private theorem ray_tip (c : Cell) (k : Fin 6) : ray c k 1 = position (tip c k) := by
  fin_cases k <;> ext <;>
    norm_num [ray, spokes, position, tip, offsets, center, Int.cast_sub,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem ray_in_square (c : Cell) (k : Fin 6) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ray c k t ∈ square c := by
  obtain ⟨ht₀, ht₁⟩ := ht
  fin_cases k <;> simp [ray, spokes, square, center, smul_eq_mul] <;>
    and_intros <;> linarith

private theorem ray_in_interior (c : Cell) (k : Fin 6) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    ray c k t ∈ interior (square c) := by
  rw [square_interior]
  obtain ⟨ht₀, ht₁⟩ := ht
  fin_cases k <;> simp [ray, spokes, center, smul_eq_mul] <;>
    and_intros <;> linarith

private theorem rays_disjoint (c : Cell) (k l : Fin 6) (hne : k ≠ l)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : ray c k t = ray c l u) : t = 0 ∧ u = 0 := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  obtain ⟨ht₀, ht₁⟩ := ht
  obtain ⟨hu₀, hu₁⟩ := hu
  fin_cases k <;> fin_cases l <;> (try contradiction) <;>
    norm_num [ray, spokes, center, smul_eq_mul] at hx hy <;>
    constructor <;> linarith

private theorem position_injective : Function.Injective position := by
  rintro ⟨c,k⟩ ⟨d,l⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change 4 * (c.1 : ℝ) + ((offsets k).1 : ℝ) =
    4 * (d.1 : ℝ) + ((offsets l).1 : ℝ) at hx
  change 4 * (c.2 : ℝ) + ((offsets k).2 : ℝ) =
    4 * (d.2 : ℝ) + ((offsets l).2 : ℝ) at hy
  have hx' : 4 * c.1 + (offsets k).1 = 4 * d.1 + (offsets l).1 := by exact_mod_cast hx
  have hy' : 4 * c.2 + (offsets k).2 = 4 * d.2 + (offsets l).2 := by exact_mod_cast hy
  clear hx hy h
  have hcd : c = d := by
    fin_cases k <;> fin_cases l <;> simp [offsets] at hx' hy' <;>
      exact Prod.ext (by omega) (by omega)
  subst d
  have hkl : k = l := by
    fin_cases k <;> fin_cases l <;> simp_all [offsets]
  exact congrArg (c, ·) hkl

private theorem root_ne_tip (c d : Cell) (k : Fin 6) : root c ≠ tip d k := by
  intro h
  have hkind := congrArg Prod.snd h
  fin_cases k <;> simp [root, tip] at hkind

private theorem tip_injective (c : Cell) : Function.Injective (tip c) := by
  intro k l h
  by_contra hne
  have hh : ray c k 1 = ray c l 1 := by rw [ray_tip, ray_tip, h]
  have hz := (rays_disjoint c k l hne 1 (by norm_num) 1 (by norm_num) hh).1
  norm_num at hz

private theorem edge_injective : Function.Injective edge := by
  rintro ⟨c,k⟩ ⟨d,l⟩ h
  change s(root c, tip c k) = s(root d, tip d l) at h
  rcases Sym2.eq_iff.mp h with h | h
  · have hc := congrArg Prod.fst h.1
    change c = d at hc
    subst d
    exact congrArg (c, ·) (tip_injective c h.2)
  · exact (root_ne_tip c d l h.1).elim

private theorem spoke_adj (c : Cell) (k : Fin 6) : graph.Adj (root c) (tip c k) := by
  rw [graph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨(c,k), rfl⟩, root_ne_tip c c k⟩

private theorem root_x (i j : ℤ) : graph.Reachable (root (i,j)) (root (i+1,j)) := by
  refine (spoke_adj (i,j) 0).reachable.trans ?_
  simpa [tip] using (spoke_adj (i+1,j) 1).symm.reachable

private theorem root_y (i j : ℤ) : graph.Reachable (root (i,j)) (root (i,j+1)) := by
  refine (spoke_adj (i,j) 2).reachable.trans ?_
  simpa [tip] using (spoke_adj (i,j+1) 3).symm.reachable

private theorem graph_connected : graph.Connected := by
  have hx (i : ℤ) : graph.Reachable (root 0) (root (i,0)) := by
    induction i using Int.induction_on with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ i ih => exact ih.trans (root_x i 0)
    | pred i ih =>
      exact ih.trans (by simpa using (root_x (-(i : ℤ)-1) 0).symm)
  have hy (i j : ℤ) : graph.Reachable (root (i,0)) (root (i,j)) := by
    induction j using Int.induction_on with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ j ih => exact ih.trans (root_y i j)
    | pred j ih =>
      exact ih.trans (by simpa using (root_y i (-(j : ℤ)-1)).symm)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root 0, ?_⟩
  rintro ⟨⟨i,j⟩,k⟩
  refine ((hx i).trans (hy i j)).trans ?_
  fin_cases k
  · exact SimpleGraph.Reachable.rfl
  · exact (spoke_adj (i,j) 0).reachable
  · exact (spoke_adj (i,j) 2).reachable
  · exact (spoke_adj (i,j) 4).reachable
  · exact (spoke_adj (i,j) 5).reachable

private theorem edge_set : graph.edgeSet = range edge := by
  ext e
  rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · exact And.left
  · rintro ⟨⟨c,k⟩, rfl⟩
    exact ⟨⟨(c,k), rfl⟩, by simpa [edge] using root_ne_tip c c k⟩

private def exchange : Equiv.Perm Vertex := Equiv.swap (tip 0 4) (tip 0 5)

private theorem exchange_root (c : Cell) : exchange (root c) = root c :=
  Equiv.swap_apply_of_ne_of_ne (root_ne_tip c 0 4) (root_ne_tip c 0 5)

private theorem exchange_tip (c : Cell) (k : Fin 6) :
    exchange (tip c k) = tip c (if c = 0 then Equiv.swap (4 : Fin 6) 5 k else k) := by
  by_cases hc : c = 0
  · subst c
    fin_cases k <;> decide
  · rw [if_neg hc]
    apply Equiv.swap_apply_of_ne_of_ne
    all_goals fin_cases k <;> simp [tip, hc]

private theorem exchange_adj {u v : Vertex} (h : graph.Adj u v) :
    graph.Adj (exchange u) (exchange v) := by
  rw [graph, SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨⟨c,k⟩, he⟩, -⟩ := h
  change s(root c, tip c k) = s(u,v) at he
  have hsp := spoke_adj c (if c = 0 then Equiv.swap (4 : Fin 6) 5 k else k)
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa only [exchange_root, exchange_tip] using hsp
  · simpa only [exchange_root, exchange_tip] using hsp.symm

private def automorphism : graph ≃g graph where
  toEquiv := exchange
  map_rel_iff' := by
    intro u v
    refine ⟨fun h => ?_, exchange_adj⟩
    have hh := exchange_adj h
    simpa [exchange] using hh

theorem OMA.solution : type_of% @OMA.S_mo_244692.main := by
  refine ⟨square_disk, square_translate, square_cover, square_overlap, boundary_vertex,
    ?_, rays_disjoint, position_injective, inferInstance, graph_connected, edge_set, edge_injective,
    automorphism, ?_⟩
  · intro c k
    refine ⟨by unfold ray; fun_prop, ray_injective c k, ?_, ray_tip c k,
      ray_in_square c k, ray_in_interior c k⟩
    simp [ray, position, root, offsets]
  · rintro ⟨ρ, hρ⟩
    have he (c : Cell) (k : Fin 6) :
        s(automorphism (root c), automorphism (tip c k)) =
          edge (c, if c = 0 then Equiv.swap (4 : Fin 6) 5 k else k) := by
      change s(exchange (root c), exchange (tip c k)) = _
      rw [exchange_root, exchange_tip]
      rfl
    have ha : ρ 4 = 5 := hρ 0 0 4 5 (by simpa using he 0 4)
    have hb : ρ 4 = 4 := hρ (1,0) (1,0) 4 4 (by simpa using he (1,0) 4)
    exact (by decide : (5 : Fin 6) ≠ 4) (ha.symm.trans hb)
