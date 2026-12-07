import OMAReductions.R_Erdos713_erdos_713_parts_i_R5
import Mathlib

/-!
# Proof of Erdos713.erdos_713.parts.i.R5.H1

Proves isolated-vertex stripping and exact eventual Turán equality for `Erdos713.parts.i.R5`:
given a bipartite `G : SimpleGraph (Fin q)` with `2 ≤ G.edgeFinset.card`, let
`U = Finset.univ.filter (fun v : Fin q => ∃ u, G.Adj v u)` be its non-isolated vertices,
`r = U.card`, `e : U ≃ Fin r := U.equivFin`, and `J := SimpleGraph.comap (fun i => (e.symm i).1) G`.

Then:
1. `r ≤ q`, `J.IsBipartite` (pulled back along `e.symm`), `J.edgeFinset.card = G.edgeFinset.card ≥ 2`,
   hence `3 ≤ r` (since any graph on `≤ 2` vertices has at most `1` edge), and every vertex of `J`
   has degree `≥ 1`.
2. `J ⊑ G` via `i ↦ (e.symm i).1`, so `extremalNumber n J ≤ extremalNumber n G` for all `n`.
3. For every `n ≥ q` and `H : SimpleGraph (Fin n)`: if `J ⊑ H` via `f : J →c H`, then since
   `(Finset.univ \ U).card = q - r ≤ n - r = (Finset.univ \ (Finset.univ.image f)).card`,
   mapping the isolated vertices `Fin q \ U` injectively into the unused vertices of `Fin n`
   extends `f` to a copy `G →c H`. Hence `G.Free H → J.Free H`, yielding
   `extremalNumber n G ≤ extremalNumber n J` and therefore equality for all `n ≥ q`.
-/

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R5.H1 := by
  classical
  unfold OMA.R_Erdos713_erdos_713_parts_i_R5.H1
  intro q G hbip hedges
  let U : Finset (Fin q) := Finset.univ.filter (fun v => ∃ u, G.Adj v u)
  let r : ℕ := U.card
  let e : U ≃ Fin r := U.equivFin
  let incl : Fin r → Fin q := fun i => (e.symm i).1
  have hincl_inj : Function.Injective incl := fun _ _ h =>
    e.symm.injective (Subtype.ext h)
  let J : SimpleGraph (Fin r) := SimpleGraph.comap incl G
  have hrq : r ≤ q := by
    simpa [r, Fintype.card_fin] using Finset.card_le_univ U
  have hJbip : J.IsBipartite := by
    obtain ⟨c⟩ := hbip
    exact ⟨{ toFun := fun i => c (incl i), map_rel' := fun hadj => c.valid hadj }⟩
  have hJedges_eq : J.edgeFinset.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun ed _ => Sym2.map incl ed) ?_ ?_ ?_
    · intro ed hed
      rw [SimpleGraph.mem_edgeFinset] at hed ⊢
      rcases ed with ⟨a, b⟩
      exact hed
    · intro ed₁ _ ed₂ _ h
      exact Sym2.map.injective hincl_inj h
    · intro ed hed
      rw [SimpleGraph.mem_edgeFinset] at hed
      rcases ed with ⟨u, v⟩
      have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨v, hed⟩⟩
      have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨u, hed.symm⟩⟩
      refine ⟨s(e ⟨u, huU⟩, e ⟨v, hvU⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        change G.Adj (incl (e ⟨u, huU⟩)) (incl (e ⟨v, hvU⟩))
        simp only [incl, Equiv.symm_apply_apply]
        exact hed
      · simp only [Sym2.map_pair_eq, incl, Equiv.symm_apply_apply]
  have hJedges : 2 ≤ J.edgeFinset.card := hJedges_eq ▸ hedges
  have hr3 : 3 ≤ r := by
    by_contra hlt
    push Not at hlt
    have hle_top : J.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin r)).edgeFinset.card := by
      apply Finset.card_le_card
      intro ed hed
      rw [SimpleGraph.mem_edgeFinset] at hed ⊢
      exact SimpleGraph.edgeSet_mono le_top hed
    have htop : (⊤ : SimpleGraph (Fin r)).edgeFinset.card = r.choose 2 := by
      simpa [Fintype.card_fin] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin r)
    have hch : r.choose 2 ≤ 1 := by
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with h | h | h <;> simp [h]
    omega
  have hJdeg : ∀ v : Fin r, 1 ≤ J.degree v := by
    intro v
    have hvU : (e.symm v).1 ∈ U := (e.symm v).2
    obtain ⟨u, hadj⟩ := (Finset.mem_filter.mp hvU).2
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨(e.symm v).1, hadj.symm⟩⟩
    have hadjJ : J.Adj v (e ⟨u, huU⟩) := by
      change G.Adj (incl v) (incl (e ⟨u, huU⟩))
      simp only [incl, Equiv.symm_apply_apply]
      exact hadj
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨e ⟨u, huU⟩, (J.mem_neighborFinset v _).mpr hadjJ⟩
  have hJ_le_G : J ⊑ G := ⟨{
    toHom := { toFun := incl, map_rel' := fun hadj => hadj }
    injective' := hincl_inj
  }⟩
  have hex_eq : ∀ n : ℕ, q ≤ n → extremalNumber n G = extremalNumber n J := by
    intro n hqn
    apply le_antisymm _ (hJ_le_G.extremalNumber_le (n := n))
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    rw [← hcard, SimpleGraph.extremalNumber_le_iff]
    intro H _ hGfree
    have hJfree : J.Free H := by
      rintro ⟨f⟩
      let used : Finset (Fin n) := Finset.univ.image f
      have hused_card : used.card = r := by
        calc used.card = (Finset.univ.image (fun i : Fin r => f i)).card := rfl
          _ = (Finset.univ : Finset (Fin r)).card :=
              Finset.card_image_of_injective _ (fun _ _ h => f.injective h)
          _ = r := by simp
      let isoV : Finset (Fin q) := Finset.univ \ U
      have hiso_card : isoV.card = q - r := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U),
          Finset.card_univ, Fintype.card_fin]
      let avail : Finset (Fin n) := Finset.univ \ used
      have havail_card : avail.card = n - r := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ used),
          Finset.card_univ, Fintype.card_fin, hused_card]
      have hle_avail : isoV.card ≤ avail.card := by omega
      obtain ⟨T, hT_avail, hT_card⟩ := Finset.exists_subset_card_eq hle_avail
      have hcard_eq : Fintype.card isoV = Fintype.card T := by
        simp [Fintype.card_coe, hT_card]
      let φ : isoV ≃ T := Fintype.equivOfCardEq hcard_eq
      let g : Fin q → Fin n := fun x =>
        if hx : x ∈ U then f (e ⟨x, hx⟩)
        else (φ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
      have hg_inj : Function.Injective g := by
        intro x y hxy
        dsimp only [g] at hxy
        by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
        · simp only [dif_pos hx, dif_pos hy] at hxy
          have heq := e.injective (f.injective hxy)
          exact congrArg Subtype.val heq
        · simp only [dif_pos hx, dif_neg hy] at hxy
          have hmem_used : f (e ⟨x, hx⟩) ∈ used := Finset.mem_image_of_mem f (Finset.mem_univ _)
          have hmem_avail : (φ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∈ avail :=
            hT_avail (φ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2
          exact absurd (hxy ▸ hmem_used) (Finset.mem_sdiff.mp hmem_avail).2
        · simp only [dif_neg hx, dif_pos hy] at hxy
          have hmem_used : f (e ⟨y, hy⟩) ∈ used := Finset.mem_image_of_mem f (Finset.mem_univ _)
          have hmem_avail : (φ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 ∈ avail :=
            hT_avail (φ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2
          exact absurd (hxy.symm ▸ hmem_used) (Finset.mem_sdiff.mp hmem_avail).2
        · simp only [dif_neg hx, dif_neg hy] at hxy
          have heq := φ.injective (Subtype.ext hxy)
          exact congrArg Subtype.val heq
      apply hGfree
      refine ⟨{
        toHom := {
          toFun := g
          map_rel' := by
            intro x y hadj
            have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨y, hadj⟩⟩
            have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨x, hadj.symm⟩⟩
            simp only [g, dif_pos hxU, dif_pos hyU]
            apply f.toHom.map_rel
            change G.Adj (incl (e ⟨x, hxU⟩)) (incl (e ⟨y, hyU⟩))
            simp only [incl, Equiv.symm_apply_apply]
            exact hadj
        }
        injective' := hg_inj
      }⟩
    have := SimpleGraph.card_edgeFinset_le_extremalNumber hJfree
    simpa [hcard] using this
  exact ⟨r, J, hr3, hrq, hJbip, hJedges, hJdeg, hex_eq⟩
