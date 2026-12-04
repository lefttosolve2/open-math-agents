import OMAReductions.R_Erdos104_erdos_104_R4
import Mathlib

/-!
# Proof of Erdos104.erdos_104.R4.H1

Proves unit-circle center extraction and the exact deterministic pair-packing tail bound:
for every `P : Finset ℝ²`, there exists `C : Finset ℝ²` with:
1. `Erdos104.unitCircleCount P ≤ C.card`,
2. `∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card`, and
3. `∀ k ≥ 2, k * (k - 1) * (C.filter (fun c => k ≤ deg_P c)).card ≤ 2 * P.card * (P.card - 1)`.

Proof:
1. **Two-circle intersection**: For any distinct `p₁ ≠ p₂` in `ℝ²`, the midpoint `m = (p₁ + p₂) / 2`,
   displacement `w = p₂ - p₁` (`n = ‖w‖² > 0`), and perpendicular `w⊥ = (-w₁, w₀)` satisfy that
   every `c ∈ ℝ²` with `dist p₁ c = 1 ∧ dist p₂ c = 1` has `c - m = t • w⊥` with
   `t² = 1 / n - 1 / 4`, hence `c` belongs to the explicit 2-element set
   `pairCenters p₁ p₂ = {m + t₀ • w⊥, m - t₀ • w⊥}` (where `t₀ = √(1 / n - 1 / 4)`).
2. **Center extraction**: Every 3-rich unit circle `s` contains two distinct points of `P`,
   so `s.center` lies in `C = (P.offDiag.biUnion fun pq => pairCenters pq.1 pq.2).filter (3 ≤ deg_P ·)`.
   Since `s ↦ s.center` is injective on unit spheres (`Sphere.ext`), `unitCircleCount P ≤ C.card`.
3. **Double counting pairs**: Counting ordered triples `(c, p₁, p₂)` with `c ∈ C_k` (`deg_P c ≥ k`)
   and `(p₁, p₂) ∈ P.offDiag` both at unit distance from `c`:
   - Grouping by `c ∈ C_k` gives `∑ c ∈ C_k, deg_P(c) * (deg_P(c) - 1) ≥ k * (k - 1) * C_k.card`.
   - Grouping by `(p₁, p₂) ∈ P.offDiag` gives at most `2` centers per ordered pair (since every
     such center lies in `pairCenters p₁ p₂`), totaling at most `2 * P.offDiag.card = 2 * |P| * (|P| - 1)`.
-/

open EuclideanGeometry Finset
open scoped Classical

namespace OMA.P_Erdos104_erdos_104_R4_H1

private noncomputable def mkPt (x y : ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i.val = 0 then x else y)

private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by
  simp [mkPt]

private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := by
  simp [mkPt]

private lemma pt_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact h0
  · exact h1

private lemma dist_sq_eq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private noncomputable def pairCenters (p₁ p₂ : ℝ²) : Finset ℝ² :=
  let w0 : ℝ := p₂ 0 - p₁ 0
  let w1 : ℝ := p₂ 1 - p₁ 1
  let n : ℝ := w0 ^ 2 + w1 ^ 2
  let m0 : ℝ := (p₁ 0 + p₂ 0) / 2
  let m1 : ℝ := (p₁ 1 + p₂ 1) / 2
  let t0 : ℝ := Real.sqrt (1 / n - 1 / 4)
  {mkPt (m0 - t0 * w1) (m1 + t0 * w0), mkPt (m0 + t0 * w1) (m1 - t0 * w0)}

private lemma pairCenters_card_le_two (p₁ p₂ : ℝ²) : (pairCenters p₁ p₂).card ≤ 2 :=
  Finset.card_le_two

private lemma mem_pairCenters {p₁ p₂ c : ℝ²} (hne : p₁ ≠ p₂)
    (h1 : dist p₁ c = 1) (h2 : dist p₂ c = 1) : c ∈ pairCenters p₁ p₂ := by
  let w0 : ℝ := p₂ 0 - p₁ 0
  let w1 : ℝ := p₂ 1 - p₁ 1
  let n : ℝ := w0 ^ 2 + w1 ^ 2
  let m0 : ℝ := (p₁ 0 + p₂ 0) / 2
  let m1 : ℝ := (p₁ 1 + p₂ 1) / 2
  have hn_pos : 0 < n := by
    have hn_ne : n ≠ 0 := by
      intro hn0
      dsimp only [n] at hn0
      have h0 : w0 = 0 := by nlinarith
      have h1' : w1 = 0 := by nlinarith
      apply hne
      apply pt_ext <;> dsimp only [w0, w1] at h0 h1' <;> linarith
    have hn_nn : 0 ≤ n := by dsimp only [n]; positivity
    exact lt_of_le_of_ne hn_nn hn_ne.symm
  have hd1 : (p₁ 0 - c 0) ^ 2 + (p₁ 1 - c 1) ^ 2 = 1 := by
    rw [← dist_sq_eq, h1, one_pow]
  have hd2 : (p₂ 0 - c 0) ^ 2 + (p₂ 1 - c 1) ^ 2 = 1 := by
    rw [← dist_sq_eq, h2, one_pow]
  let v0 : ℝ := c 0 - m0
  let v1 : ℝ := c 1 - m1
  have horth : v0 * w0 + v1 * w1 = 0 := by
    dsimp only [v0, v1, m0, m1, w0, w1]
    linarith [hd1, hd2]
  have hnorm : v0 ^ 2 + v1 ^ 2 = 1 - n / 4 := by
    dsimp only [v0, v1, m0, m1, n, w0, w1]
    linarith [hd1, hd2]
  let t : ℝ := (v1 * w0 - v0 * w1) / n
  have hv0 : v0 = -t * w1 := by
    dsimp only [t]
    field_simp [hn_pos.ne']
    dsimp only [n]
    linear_combination w0 * horth
  have hv1 : v1 = t * w0 := by
    dsimp only [t]
    field_simp [hn_pos.ne']
    dsimp only [n]
    linear_combination w1 * horth
  have ht_sq : t ^ 2 = 1 / n - 1 / 4 := by
    have hmul : t ^ 2 * n = 1 - n / 4 := by
      calc t ^ 2 * n = (-t * w1) ^ 2 + (t * w0) ^ 2 := by dsimp only [n]; ring
        _ = v0 ^ 2 + v1 ^ 2 := by rw [← hv0, ← hv1]
        _ = 1 - n / 4 := hnorm
    field_simp [hn_pos.ne']
    linarith
  have hrad_nn : 0 ≤ 1 / n - 1 / 4 := by rw [← ht_sq]; exact sq_nonneg t
  let t0 : ℝ := Real.sqrt (1 / n - 1 / 4)
  have ht0_sq : t0 ^ 2 = t ^ 2 := by
    dsimp only [t0]
    rw [Real.sq_sqrt hrad_nn, ht_sq]
  have hcases : t = t0 ∨ t = -t0 := sq_eq_sq_iff_eq_or_eq_neg.mp ht0_sq.symm
  dsimp only [pairCenters]
  rcases hcases with ht | ht
  · have hceq : c = mkPt (m0 - t0 * w1) (m1 + t0 * w0) := by
      apply pt_ext
      · rw [mkPt_zero]; rw [ht] at hv0; dsimp only [v0] at hv0; linarith
      · rw [mkPt_one]; rw [ht] at hv1; dsimp only [v1] at hv1; linarith
    rw [hceq]
    exact Finset.mem_insert_self _ _
  · have hceq : c = mkPt (m0 + t0 * w1) (m1 - t0 * w0) := by
      apply pt_ext
      · rw [mkPt_zero]; rw [ht] at hv0; dsimp only [v0] at hv0; linarith
      · rw [mkPt_one]; rw [ht] at hv1; dsimp only [v1] at hv1; linarith
    rw [hceq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

end OMA.P_Erdos104_erdos_104_R4_H1

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R4.H1 := by
  classical
  unfold OMA.R_Erdos104_erdos_104_R4.H1
  intro P
  let Ccand : Finset ℝ² := P.offDiag.biUnion (fun pq =>
    OMA.P_Erdos104_erdos_104_R4_H1.pairCenters pq.1 pq.2)
  let C : Finset ℝ² := Ccand.filter (fun c => 3 ≤ (P.filter (fun p => dist p c = 1)).card)
  refine ⟨C, ?_, fun c hc => (Finset.mem_filter.mp hc).2, ?_⟩
  · -- Part 1: `unitCircleCount P ≤ C.card` via injection `s ↦ s.center` into `(C : Set ℝ²)`.
    unfold Erdos104.unitCircleCount
    let Sset : Set (Sphere ℝ²) :=
      {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}
    have hmaps : Set.MapsTo (fun s : Sphere ℝ² => s.center) Sset (C : Set ℝ²) := by
      intro s hs
      obtain ⟨hrad, h3⟩ := hs
      have hfinP : {p ∈ (P : Set ℝ²) | p ∈ s}.Finite :=
        P.finite_toSet.subset (fun _ hp => hp.1)
      have hcard_eq : {p ∈ (P : Set ℝ²) | p ∈ s}.ncard =
          (P.filter (fun p => dist p s.center = 1)).card := by
        rw [Set.ncard_eq_toFinset_card _ hfinP]
        congr 1
        ext p
        simp [EuclideanGeometry.mem_sphere, hrad]
      have h3_fin : 3 ≤ (P.filter (fun p => dist p s.center = 1)).card := by
        omega
      have h1_lt : 1 < (P.filter (fun p => dist p s.center = 1)).card := by omega
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1_lt
      have hp₁' := Finset.mem_filter.mp hp₁
      have hp₂' := Finset.mem_filter.mp hp₂
      have hmem_cand : s.center ∈ Ccand := by
        refine Finset.mem_biUnion.mpr ⟨(p₁, p₂), Finset.mem_offDiag.mpr ⟨hp₁'.1, hp₂'.1, hne⟩, ?_⟩
        exact OMA.P_Erdos104_erdos_104_R4_H1.mem_pairCenters hne hp₁'.2 hp₂'.2
      exact Finset.mem_filter.mpr ⟨hmem_cand, h3_fin⟩
    have hinj : Set.InjOn (fun s : Sphere ℝ² => s.center) Sset := by
      intro s₁ hs₁ s₂ hs₂ hceq
      exact Sphere.ext hceq (hs₁.1.trans hs₂.1.symm)
    have hle := Set.ncard_le_ncard_of_injOn (fun s : Sphere ℝ² => s.center) hmaps hinj C.finite_toSet
    simpa [Sset, Set.ncard_coe_finset] using hle
  · -- Part 2: Double-counting pair-packing tail bound for every `k ≥ 2`.
    intro k hk
    let Ck : Finset ℝ² := C.filter (fun c => k ≤ (P.filter (fun p => dist p c = 1)).card)
    let I : Finset (ℝ² × (ℝ² × ℝ²)) :=
      (Ck ×ˢ P.offDiag).filter (fun x => dist x.2.1 x.1 = 1 ∧ dist x.2.2 x.1 = 1)
    -- Lower bound on `I.card` by grouping over `c ∈ Ck`.
    have hlow : k * (k - 1) * Ck.card ≤ I.card := by
      have hfib : I.card = ∑ c ∈ Ck,
          ((P.filter (fun p => dist p c = 1)).offDiag).card := by
        have hbi : I = Ck.biUnion (fun c =>
            ((P.filter (fun p => dist p c = 1)).offDiag).map
              ⟨fun pq => (c, pq), fun _ _ h => (Prod.mk.inj h).2⟩) := by
          ext ⟨c, p₁, p₂⟩
          simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
            Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨hc, hp₁, hp₂, hne⟩, hd1, hd2⟩
            exact ⟨c, hc, (p₁, p₂), ⟨⟨hp₁, hd1⟩, ⟨hp₂, hd2⟩, hne⟩, rfl⟩
          · rintro ⟨c', hc', ⟨q₁, q₂⟩, ⟨⟨hq₁, hd1⟩, ⟨hq₂, hd2⟩, hne⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, hqeq⟩
            rcases Prod.mk.inj hqeq with ⟨rfl, rfl⟩
            exact ⟨⟨hc', hq₁, hq₂, hne⟩, hd1, hd2⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun c _ => Finset.card_map _
        · intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
          obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hx2
          exact hne (Prod.mk.inj h2).1.symm
      rw [hfib]
      calc k * (k - 1) * Ck.card
          = ∑ _c ∈ Ck, k * (k - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ Ck, ((P.filter (fun p => dist p c = 1)).offDiag).card := by
            refine Finset.sum_le_sum fun c hc => ?_
            rw [Finset.offDiag_card]
            have hdeg : k ≤ (P.filter (fun p => dist p c = 1)).card := (Finset.mem_filter.mp hc).2
            have hmul := Nat.mul_le_mul hdeg (Nat.sub_le_sub_right hdeg 1)
            have hsq : ∀ m : ℕ, m * (m - 1) = m * m - m := by
              intro m; rw [Nat.mul_sub_left_distrib, mul_one]
            rw [← hsq]
            exact hmul
    -- Upper bound on `I.card` by grouping over `(p₁, p₂) ∈ P.offDiag`.
    have hhigh : I.card ≤ 2 * P.card * (P.card - 1) := by
      have hsub : I ⊆ P.offDiag.biUnion (fun pq =>
          (OMA.P_Erdos104_erdos_104_R4_H1.pairCenters pq.1 pq.2).map
            ⟨fun c => (c, pq), fun _ _ h => (Prod.mk.inj h).1⟩) := by
        intro ⟨c, p₁, p₂⟩ hx
        simp only [I, Finset.mem_filter, Finset.mem_product] at hx
        refine Finset.mem_biUnion.mpr ⟨(p₁, p₂), hx.1.2, Finset.mem_map.mpr ⟨c, ?_, rfl⟩⟩
        exact OMA.P_Erdos104_erdos_104_R4_H1.mem_pairCenters (Finset.mem_offDiag.mp hx.1.2).2.2
          hx.2.1 hx.2.2
      calc I.card
          ≤ (P.offDiag.biUnion (fun pq =>
              (OMA.P_Erdos104_erdos_104_R4_H1.pairCenters pq.1 pq.2).map
                ⟨fun c => (c, pq), fun _ _ h => (Prod.mk.inj h).1⟩)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ pq ∈ P.offDiag,
              ((OMA.P_Erdos104_erdos_104_R4_H1.pairCenters pq.1 pq.2).map
                ⟨fun c => (c, pq), fun _ _ h => (Prod.mk.inj h).1⟩).card :=
            Finset.card_biUnion_le
        _ = ∑ pq ∈ P.offDiag, (OMA.P_Erdos104_erdos_104_R4_H1.pairCenters pq.1 pq.2).card := by
            refine Finset.sum_congr rfl fun pq _ => Finset.card_map _
        _ ≤ ∑ _pq ∈ P.offDiag, 2 :=
            Finset.sum_le_sum fun pq _ => OMA.P_Erdos104_erdos_104_R4_H1.pairCenters_card_le_two _ _
        _ = 2 * P.offDiag.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 2 * P.card * (P.card - 1) := by
            rw [Finset.offDiag_card, mul_assoc]
            congr 1
            rw [Nat.mul_sub_left_distrib, mul_one]
    exact hlow.trans hhigh
