import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1

/-!
# Four-coloring rainbow extraction for indexed ordered quadruples

Let `W` be the finite union of all `q L i` (`L ∈ F`, `i : Fin 4`). For a uniformly random 4-coloring
`c0 : ↥W → Fin 4`, any fixed `L ∈ F` with injective `q L` has `c0 (q L i) = i` for all `i : Fin 4`
on at least `4 ^ (|W| - 4)` colorings (obtained by fixing `q L i ↦ i` and varying the coloring
arbitrarily on `W \ {q L i}`). Double counting shows some coloring satisfies `|F| ≤ 256 * |G|`.
-/

open EuclideanGeometry Finset
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1.H1 := by
  intro F q hq
  let W : Finset ℝ² := F.biUnion (fun L => (Finset.univ : Finset (Fin 4)).image (q L))
  let c_ext : (↥W → Fin 4) → ℝ² → Fin 4 := fun c0 p => if h : p ∈ W then c0 ⟨p, h⟩ else 0
  let good : (↥W → Fin 4) → Finset (AffineSubspace ℝ ℝ²) :=
    fun c0 => F.filter (fun L => ∀ i : Fin 4, c_ext c0 (q L i) = i)
  have hline_count : ∀ L ∈ F,
      4 ^ W.card ≤ 256 * (Finset.univ.filter (fun c0 : ↥W → Fin 4 => L ∈ good c0)).card := by
    intro L hL
    let S : Finset ℝ² := (Finset.univ : Finset (Fin 4)).image (q L)
    have hSW : S ⊆ W := by
      intro p hp
      exact Finset.mem_biUnion.mpr ⟨L, hL, hp⟩
    have hS4 : S.card = 4 := by
      rw [Finset.card_image_of_injective _ (hq L hL), Finset.card_univ, Fintype.card_fin]
    let Rest : Finset ℝ² := W \ S
    have hRest : Rest.card + 4 = W.card := by
      have hunion : Rest ∪ S = W := Finset.sdiff_union_of_subset hSW
      have hdisjRS : Disjoint Rest S := Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
      have hcard : Rest.card + S.card = W.card := by
        rw [← Finset.card_union_of_disjoint hdisjRS, hunion]
      omega
    let extC (g : ↥Rest → Fin 4) : ↥W → Fin 4 := fun x =>
      if h : ∃ i : Fin 4, q L i = x.1 then Classical.choose h
      else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, fun hxS => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxS
        exact h ⟨i, hi⟩⟩⟩
    have hext_inj : Function.Injective extC := by
      intro g₁ g₂ hEq
      funext x
      have hxW : x.1 ∈ W := (Finset.mem_sdiff.mp x.2).1
      have hxNotS : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2
      have hnex : ¬ ∃ i : Fin 4, q L i = x.1 := by
        rintro ⟨i, hi⟩
        exact hxNotS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      have h := congrFun hEq ⟨x.1, hxW⟩
      dsimp only [extC] at h
      rw [dif_neg hnex, dif_neg hnex] at h
      exact h
    have hext_good : ∀ g : ↥Rest → Fin 4, L ∈ good (extC g) := by
      intro g
      refine Finset.mem_filter.mpr ⟨hL, fun i => ?_⟩
      have hmem : q L i ∈ W := hSW (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hex : ∃ j : Fin 4, q L j = q L i := ⟨i, rfl⟩
      dsimp only [c_ext]
      rw [dif_pos hmem]
      dsimp only [extC]
      rw [dif_pos hex]
      exact hq L hL (Classical.choose_spec hex)
    have hcard_le : Fintype.card (↥Rest → Fin 4) ≤
        (Finset.univ.filter (fun c0 : ↥W → Fin 4 => L ∈ good c0)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card_of_injOn extC
        (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_good g⟩)
        (fun g₁ _ g₂ _ h => hext_inj h)
    have hdom : Fintype.card (↥Rest → Fin 4) = 4 ^ Rest.card := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hpow : 4 ^ W.card = 256 * 4 ^ Rest.card := by
      rw [← hRest, add_comm, pow_add]
      norm_num
    rw [hpow, ← hdom]
    exact Nat.mul_le_mul_left 256 hcard_le
  have hsum_dc :
      (∑ L ∈ F, (Finset.univ.filter (fun c0 : ↥W → Fin 4 => L ∈ good c0)).card) =
        ∑ c0 : ↥W → Fin 4, (good c0).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    calc ∑ L ∈ F, (if L ∈ good c0 then 1 else 0)
        = (F.filter (fun L => L ∈ good c0)).card := (Finset.card_filter _ _).symm
      _ = (good c0).card := by
          rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hsum_lb : 4 ^ W.card * F.card ≤ 256 * ∑ c0 : ↥W → Fin 4, (good c0).card := by
    calc 4 ^ W.card * F.card
        = ∑ _L ∈ F, 4 ^ W.card := by simp [mul_comm]
      _ ≤ ∑ L ∈ F, 256 * (Finset.univ.filter (fun c0 : ↥W → Fin 4 => L ∈ good c0)).card :=
          Finset.sum_le_sum hline_count
      _ = 256 * ∑ L ∈ F, (Finset.univ.filter (fun c0 : ↥W → Fin 4 => L ∈ good c0)).card := by
          rw [Finset.mul_sum]
      _ = 256 * ∑ c0 : ↥W → Fin 4, (good c0).card := by rw [hsum_dc]
  have hex_c0 : ∃ c0 : ↥W → Fin 4, F.card ≤ 256 * (good c0).card := by
    by_contra hno
    push Not at hno
    have hne : (Finset.univ : Finset (↥W → Fin 4)).Nonempty :=
      ⟨fun _ => 0, Finset.mem_univ _⟩
    have hlt : ∑ c0 ∈ (Finset.univ : Finset (↥W → Fin 4)), 256 * (good c0).card <
        ∑ _c0 ∈ (Finset.univ : Finset (↥W → Fin 4)), F.card :=
      Finset.sum_lt_sum_of_nonempty hne fun c0 _ => hno c0
    have hlhs : ∑ c0 ∈ (Finset.univ : Finset (↥W → Fin 4)), 256 * (good c0).card =
        256 * ∑ c0 : ↥W → Fin 4, (good c0).card := by rw [Finset.mul_sum]
    have hrhs : ∑ _c0 ∈ (Finset.univ : Finset (↥W → Fin 4)), F.card = 4 ^ W.card * F.card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin, smul_eq_mul]
    rw [hlhs, hrhs] at hlt
    omega
  obtain ⟨c0, hc0⟩ := hex_c0
  exact ⟨c_ext c0, good c0, Finset.filter_subset _ _, hc0, fun L hL => (Finset.mem_filter.mp hL).2⟩
