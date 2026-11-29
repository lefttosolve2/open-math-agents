import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R4.H2.R3.H1`

For each line `L ∈ A`, let `f i L` be the unique point of `V_i` on `L`. If two of these points
share an `x`-coordinate, `L` is vertical and equals `{r | r 0 = (f 0 L) 0}`. Then
`L ↦ f 0 L` is injective on vertical lines, so there are at most `|V|` of them. On every other
line the four `x`-coordinates are distinct, and `Tuple.sort` gives a permutation `σ L` that
sorts them strictly. By pigeonhole over the 24 permutations, some `τ` is the sorting
permutation of at least `(|A| - |V|) / 24 ≥ η |V|^2 / 48` lines (using `|V| ≥ 2 / η`). Take
`W_i = V_{τ i}`.
-/

namespace OMAProofR4H2R3H1

open EuclideanGeometry
open scoped Classical

lemma line_through {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma vertical_mem {a b : ℝ²} (hab : a ≠ b) (h0 : a 0 = b 0) (r : ℝ²) :
    r ∈ line[ℝ, a, b] ↔ r 0 = a 0 := by
  have h1 : a 1 ≠ b 1 := fun h => hab (r2_ext h0 h)
  have h1' : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  constructor
  · intro hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
    rw [← ht, lineMap_coord, ← h0]; ring
  · intro hr
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(r 1 - a 1) / (b 1 - a 1), r2_ext ?_ ?_⟩
    · rw [lineMap_coord, ← h0, hr]; ring
    · rw [lineMap_coord]; field_simp; ring

theorem main : OMA.R_Erdos101_erdos_101_R4_H2_R3.H1 := by
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / η)
  refine ⟨N, ?_⟩
  intro V V0 V1 V2 V3 hNV _hnc hV0 hV1 hV2 hV3 h01 h02 h03 h12 h13 h23 A hA hAcard
  let Vs : Fin 4 → Finset ℝ² := ![V0, V1, V2, V3]
  have hVs : ∀ i, Vs i ⊆ V := by
    intro i; fin_cases i
    · exact hV0
    · exact hV1
    · exact hV2
    · exact hV3
  have hdisj : ∀ i j, i ≠ j → Disjoint (Vs i) (Vs j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
        | exact h01.symm | exact h02.symm | exact h03.symm | exact h12.symm
        | exact h13.symm | exact h23.symm
  have hone : ∀ L ∈ A, ∀ i, ((Vs i).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL i
    obtain ⟨_, a0, a1, a2, a3⟩ := hA L hL
    fin_cases i
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  let f : Fin 4 → AffineSubspace ℝ ℝ² → ℝ² := fun i L =>
    if h : ∃ a, (Vs i).filter (fun p => p ∈ L) = {a} then h.choose else 0
  have hf : ∀ L ∈ A, ∀ i, f i L ∈ Vs i ∧ f i L ∈ L ∧ ∀ q ∈ Vs i, q ∈ L → q = f i L := by
    intro L hL i
    have hex : ∃ a, (Vs i).filter (fun p => p ∈ L) = {a} := Finset.card_eq_one.mp (hone L hL i)
    have key : (Vs i).filter (fun p => p ∈ L) = {f i L} := by
      simp only [f, dif_pos hex]; exact hex.choose_spec
    have hm : f i L ∈ (Vs i).filter (fun p => p ∈ L) := by
      rw [key]; exact Finset.mem_singleton_self _
    refine ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, ?_⟩
    intro q hq hqL
    have : q ∈ (Vs i).filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hq, hqL⟩
    rw [key] at this
    exact Finset.mem_singleton.mp this
  let x : AffineSubspace ℝ ℝ² → Fin 4 → ℝ := fun L i => (f i L) 0
  let Av := A.filter (fun L => ¬ Function.Injective (x L))
  let Anv := A.filter (fun L => Function.Injective (x L))
  have hsplitA : Anv.card + Av.card = A.card := Finset.card_filter_add_card_filter_not _
  -- vertical lines
  have hvert : ∀ L ∈ Av, ∀ r : ℝ², r ∈ L ↔ r 0 = (f 0 L) 0 := by
    intro L hL r
    obtain ⟨hLA, hni⟩ := Finset.mem_filter.mp hL
    have hni' : ∃ i j, x L i = x L j ∧ i ≠ j := by
      by_contra hc
      push Not at hc
      exact hni (fun i j hij => hc i j hij)
    obtain ⟨i, j, hx, hij⟩ := hni'
    obtain ⟨hai, haL, _⟩ := hf L hLA i
    obtain ⟨hbj, hbL, _⟩ := hf L hLA j
    have hab : f i L ≠ f j L := by
      intro h
      rw [h] at hai
      exact Finset.disjoint_left.mp (hdisj i j hij) hai hbj
    have hLT := (hA L hLA).1
    have hLab := line_through hLT haL hbL hab
    have hchar := vertical_mem hab hx
    have h0mem : f 0 L ∈ line[ℝ, f i L, f j L] := by rw [hLab]; exact (hf L hLA 0).2.1
    have h0L : (f 0 L) 0 = (f i L) 0 := (hchar (f 0 L)).mp h0mem
    have hiff : r ∈ L ↔ r ∈ line[ℝ, f i L, f j L] := by rw [hLab]
    rw [hiff, hchar, h0L]
  have hAv : Av.card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (f 0)
    · intro L hL
      exact hVs 0 (hf L (Finset.mem_filter.mp hL).1 0).1
    · intro L hL L' hL' heq
      apply SetLike.ext
      intro r
      rw [hvert L hL r, hvert L' hL' r]
      rw [heq]
  -- sorting permutations
  let σ : AffineSubspace ℝ ℝ² → Equiv.Perm (Fin 4) := fun L => Tuple.sort (x L)
  have hsm : ∀ L ∈ Anv, StrictMono (x L ∘ σ L) := by
    intro L hL
    exact (Tuple.monotone_sort (x L)).strictMono_of_injective
      ((Finset.mem_filter.mp hL).2.comp (Tuple.sort (x L)).injective)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := σ) (s := Anv)
    (t := (Finset.univ : Finset (Equiv.Perm (Fin 4)))) (fun L _ => Finset.mem_univ _)
  have hcardP : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin 4), Anv.card ≤ 24 * (Anv.filter (fun L => σ L = τ)).card := by
    by_contra hc
    push Not at hc
    have hlt : ∑ τ : Equiv.Perm (Fin 4), 24 * (Anv.filter (fun L => σ L = τ)).card <
        ∑ _τ : Equiv.Perm (Fin 4), Anv.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun τ _ => hc τ)
    rw [← Finset.mul_sum, ← hfib, Finset.sum_const, hcardP, smul_eq_mul] at hlt
    omega
  let A' := Anv.filter (fun L => σ L = τ)
  have hτne : ∀ i j : Fin 4, i ≠ j → τ i ≠ τ j := fun i j h => τ.injective.ne h
  refine ⟨Vs (τ 0), Vs (τ 1), Vs (τ 2), Vs (τ 3), hVs _, hVs _, hVs _, hVs _,
    hdisj _ _ (hτne _ _ (by decide)), hdisj _ _ (hτne _ _ (by decide)),
    hdisj _ _ (hτne _ _ (by decide)), hdisj _ _ (hτne _ _ (by decide)),
    hdisj _ _ (hτne _ _ (by decide)), hdisj _ _ (hτne _ _ (by decide)),
    A', (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_⟩
  · have hVR : (2 : ℝ) ≤ η * V.card := by
      have h1 : (2 / η : ℝ) ≤ V.card := hN.trans (by exact_mod_cast hNV)
      rw [div_le_iff₀ hη] at h1; linarith
    have hτR : (Anv.card : ℝ) ≤ 24 * (A'.card : ℝ) := by exact_mod_cast hτ
    have hsR : (Anv.card : ℝ) + Av.card = A.card := by exact_mod_cast hsplitA
    have hAvR : (Av.card : ℝ) ≤ V.card := by exact_mod_cast hAv
    have hVnn : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
    have k := mul_le_mul_of_nonneg_right hVR hVnn
    have e : η * (V.card : ℝ) ^ 2 = η * V.card * V.card := by ring
    have e2 : η / 48 * (V.card : ℝ) ^ 2 = (η * V.card * V.card) / 48 := by ring
    rw [e2]
    linarith
  · intro L hL
    obtain ⟨hLnv, hστ⟩ := Finset.mem_filter.mp hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hLnv).1
    have hS := hsm L hLnv
    rw [hστ] at hS
    have hval : ∀ i : Fin 4, ∀ p ∈ Vs (τ i), p ∈ L → p 0 = (x L ∘ τ) i := by
      intro i p hp hpL
      rw [(hf L hLA (τ i)).2.2 p hp hpL]
      rfl
    refine ⟨hone L hLA _, hone L hLA _, hone L hLA _, hone L hLA _, ?_⟩
    intro p0 hp0 p1 hp1 p2 hp2 p3 hp3 hp0L hp1L hp2L hp3L
    rw [hval 0 p0 hp0 hp0L, hval 1 p1 hp1 hp1L, hval 2 p2 hp2 hp2L, hval 3 p3 hp3 hp3L]
    exact ⟨hS (by decide), hS (by decide), hS (by decide)⟩

end OMAProofR4H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3.H1 := OMAProofR4H2R3H1.main
