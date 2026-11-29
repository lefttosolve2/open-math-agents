import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R3
import Mathlib

-- Proof of Erdos101.erdos_101.R7.H2.R2.H2.R3.H1
-- Credit: @joffewilliam

/-!
# Proof of Exact 4-Coloring Rainbow Partition Extraction for Oblique Four-Point Lines

Original proof of `OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R3.H1`:

1. **Per-line rainbow coloring lower bound (`card_four_colorings_rainbow_lower`)**: for any
   4-element subset `F ⊆ W`, fixing a bijection `e : ↥F ≃ Fin 4` shows that colorings
   `f : ↥W → Fin 4` extending `e` biject with `↥(W \ F) → Fin 4`, yielding
   `4 ^ |W| ≤ 256 * |{f : ↥W → Fin 4 | f is rainbow on F}|`.
2. **Double-counting average over all `4 ^ |W|` colorings**: swapping the sum over
   `f : ↥W → Fin 4` and `L ∈ Lob` yields a coloring `f` making at least `|Lob| / 256` lines
   rainbow (`|Lob| ≤ 256 * |Lob'|`).
3. **Exact 1-point color-class intersections**: partitioning `W` into its four color classes
   `W0, W1, W2, W3` gives pairwise disjoint parts summing to `W`; since every `L ∈ Lob'` has 4
   points in `W` and hits every color class at least once, every `(Wi.filter (· ∈ L)).card = 1`.
-/

namespace OMA.Proof_Erdos101_R7_H2_R2_H2_R3_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma card_four_colorings_rainbow_lower {W F : Finset ℝ²} (hFW : F ⊆ W) (hFc : F.card = 4) :
    Fintype.card (↥W → Fin 4) ≤
      256 * (Finset.univ.filter (fun f : ↥W → Fin 4 =>
        ∀ i : Fin 4, ∃ q ∈ F, ∃ hq : q ∈ W, f ⟨q, hq⟩ = i)).card := by
  have heq : ∃ e : ↥F ≃ Fin 4, True :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, hFc, Fintype.card_fin]), trivial⟩
  obtain ⟨e, -⟩ := heq
  set G := Finset.univ.filter (fun f : ↥W → Fin 4 => ∀ q : ↥F, f ⟨q.1, hFW q.2⟩ = e q)
  have hGsub : G ⊆ Finset.univ.filter (fun f : ↥W → Fin 4 =>
      ∀ i : Fin 4, ∃ q ∈ F, ∃ hq : q ∈ W, f ⟨q, hq⟩ = i) := by
    intro f hf
    have hfx := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun i => ?_⟩
    exact ⟨(e.symm i).1, (e.symm i).2, hFW (e.symm i).2, by simpa using hfx (e.symm i)⟩
  let toRest : ↥G → (↥(W \ F) → Fin 4) := fun f x => f.1 ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
  let fromRest : (↥(W \ F) → Fin 4) → ↥G := fun g =>
    ⟨fun x =>
      if hxF : x.1 ∈ F then e ⟨x.1, hxF⟩
      else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxF⟩⟩,
    by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩
      simp [x.2]⟩
  have hbij : Function.Bijective toRest := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fromRest, ?_, ?_⟩
    · intro ⟨f, hf⟩
      have hfx := (Finset.mem_filter.mp hf).2
      apply Subtype.ext
      funext ⟨x, hx⟩
      dsimp only [fromRest, toRest]
      split_ifs with hxF
      · exact (hfx ⟨x, hxF⟩).symm
      · rfl
    · intro g
      funext ⟨x, hx⟩
      have hxnot : x ∉ F := (Finset.mem_sdiff.mp hx).2
      dsimp only [toRest, fromRest]
      simp [hxnot]
  have hcardG : G.card = 4 ^ (W \ F).card := by
    calc
      G.card = Fintype.card ↥G := (Fintype.card_coe G).symm
      _ = Fintype.card (↥(W \ F) → Fin 4) := Fintype.card_of_bijective hbij
      _ = 4 ^ (W \ F).card := by simp
  have htotal : Fintype.card (↥W → Fin 4) = 4 ^ W.card := by simp
  have hsdiff : (W \ F).card + 4 = W.card := by
    rw [← hFc]
    exact Finset.card_sdiff_add_card_eq_card hFW
  have h256 : Fintype.card (↥W → Fin 4) = 256 * G.card := by
    rw [hcardG, htotal, ← hsdiff, pow_add]
    ring
  rw [h256]
  exact Nat.mul_le_mul_left 256 (Finset.card_le_card hGsub)

end OMA.Proof_Erdos101_R7_H2_R2_H2_R3_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R3.H1 := by
  intro δ _ _ W Lob hLob hLobcard
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => W.filter (fun p => p ∈ L)
  let good (f : ↥W → Fin 4) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∀ i : Fin 4, ∃ q ∈ fib L, ∃ hq : q ∈ W, f ⟨q, hq⟩ = i
  have hsum :
      Fintype.card (↥W → Fin 4) * Lob.card ≤
      256 * ∑ f : ↥W → Fin 4, (Lob.filter (fun L => good f L)).card := by
    have hswap :
        ∑ f : ↥W → Fin 4, (Lob.filter (fun L => good f L)).card =
        ∑ L ∈ Lob, (Finset.univ.filter (fun f : ↥W → Fin 4 => good f L)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc
      Fintype.card (↥W → Fin 4) * Lob.card = ∑ _L ∈ Lob, Fintype.card (↥W → Fin 4) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ Lob, 256 * (Finset.univ.filter (fun f : ↥W → Fin 4 => good f L)).card :=
        Finset.sum_le_sum fun L hL =>
          OMA.Proof_Erdos101_R7_H2_R2_H2_R3_H1.card_four_colorings_rainbow_lower
            (Finset.filter_subset _ W) (OMA.R_Erdos101_erdos_101_R7.four_points (hLob L hL))
  have hex : ∃ f : ↥W → Fin 4, Lob.card ≤ 256 * (Lob.filter (fun L => good f L)).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ f : ↥W → Fin 4, 256 * (Lob.filter (fun L => good f L)).card <
        ∑ _f : ↥W → Fin 4, Lob.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hno f
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  let col (i : Fin 4) : Finset ℝ² := W.filter (fun q => ∃ hq : q ∈ W, f ⟨q, hq⟩ = i)
  have hunion : col 0 ∪ col 1 ∪ col 2 ∪ col 3 = W := by
    ext q
    simp only [col, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
    · intro hq
      have h4 : f ⟨q, hq⟩ = 0 ∨ f ⟨q, hq⟩ = 1 ∨ f ⟨q, hq⟩ = 2 ∨ f ⟨q, hq⟩ = 3 := by
        generalize f ⟨q, hq⟩ = x
        fin_cases x <;> decide
      rcases h4 with h | h | h | h
      · left; left; left; exact ⟨hq, hq, h⟩
      · left; left; right; exact ⟨hq, hq, h⟩
      · left; right; exact ⟨hq, hq, h⟩
      · right; exact ⟨hq, hq, h⟩
  have hdisj_col : ∀ i j : Fin 4, i ≠ j → Disjoint (col i) (col j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨_, _, e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, e2⟩ := Finset.mem_filter.mp h2
    exact hij (e1.symm.trans e2)
  set Lob' := Lob.filter (fun L => good f L)
  have hLob'fib : ∀ L ∈ Lob',
      ((col 0).filter (fun p => p ∈ L)).card = 1 ∧
      ((col 1).filter (fun p => p ∈ L)).card = 1 ∧
      ((col 2).filter (fun p => p ∈ L)).card = 1 ∧
      ((col 3).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    obtain ⟨hLLob, hgood⟩ := Finset.mem_filter.mp hL
    have hfib_inter : ∀ i : Fin 4, (col i).filter (fun p => p ∈ L) = fib L ∩ col i := by
      intro i
      ext q
      simp only [fib, col, Finset.mem_filter, Finset.mem_inter]
      tauto
    have hpos : ∀ i : Fin 4, 1 ≤ (fib L ∩ col i).card := by
      intro i
      obtain ⟨q, hqF, hqW, hfq⟩ := hgood i
      exact Finset.card_pos.mpr ⟨q, Finset.mem_inter.mpr ⟨hqF, Finset.mem_filter.mpr ⟨hqW, hqW, hfq⟩⟩⟩
    have hsum4 : (fib L ∩ col 0).card + (fib L ∩ col 1).card +
        (fib L ∩ col 2).card + (fib L ∩ col 3).card = 4 := by
      have hpart : (fib L ∩ col 0) ∪ (fib L ∩ col 1) ∪ (fib L ∩ col 2) ∪ (fib L ∩ col 3) = fib L := by
        rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
          ← Finset.inter_union_distrib_left, hunion,
          Finset.inter_eq_left.mpr (Finset.filter_subset _ W)]
      have hd : ∀ i j : Fin 4, i ≠ j → Disjoint (fib L ∩ col i) (fib L ∩ col j) := fun i j hij =>
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj_col i j hij)
      have h012 : Disjoint ((fib L ∩ col 0) ∪ (fib L ∩ col 1)) (fib L ∩ col 2) :=
        Finset.disjoint_union_left.mpr ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩
      have h0123 : Disjoint ((fib L ∩ col 0) ∪ (fib L ∩ col 1) ∪ (fib L ∩ col 2)) (fib L ∩ col 3) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hd 0 3 (by decide), hd 1 3 (by decide)⟩, hd 2 3 (by decide)⟩
      rw [← Finset.card_union_of_disjoint (hd 0 1 (by decide)),
        ← Finset.card_union_of_disjoint h012,
        ← Finset.card_union_of_disjoint h0123, hpart]
      exact OMA.R_Erdos101_erdos_101_R7.four_points (hLob L hLLob)
    have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2; have p3 := hpos 3
    rw [hfib_inter 0, hfib_inter 1, hfib_inter 2, hfib_inter 3]
    omega
  have hLob'ge : (δ / 256) * (W.card : ℝ) ^ 2 ≤ (Lob'.card : ℝ) := by
    have hfR : (Lob.card : ℝ) ≤ 256 * (Lob'.card : ℝ) := by exact_mod_cast hf
    linarith
  exact ⟨col 0, col 1, col 2, col 3, Lob', hunion,
    hdisj_col 0 1 (by decide), hdisj_col 0 2 (by decide), hdisj_col 0 3 (by decide),
    hdisj_col 1 2 (by decide), hdisj_col 1 3 (by decide), hdisj_col 2 3 (by decide),
    Finset.filter_subset _ Lob, hLob'ge, hLob'fib⟩
