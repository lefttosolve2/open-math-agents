import OMAStatements.S_mo_95156

/-!
# Proof of MathOverflow 95156

Given sequences `f n → F` and `g n → G` uniformly (or pointwise) with uniform Lipschitz
constants `a, b` satisfying `a * b < 1`, each composition `f n ∘ g n` and the limit `F ∘ G` is
a strict contraction on the complete metric space `ℂ`. Banach's fixed-point theorem yields the
unique fixed pairs `z n = (z₁ n, g n (z₁ n))` and `u = (u₁, G u₁)`, and the standard contraction
bound `(1 - a * b) * dist (z₁ n) u₁ ≤ a * dist (g n u₁) (G u₁) + dist (f n (G u₁)) (F (G u₁))`
establishes `z n → u`.
-/

namespace OMA.P_mo_95156

open Filter
open scoped Topology NNReal

section Helpers

private lemma fixedPt_unique_comp (φ ψ : ℂ → ℂ) (a b : ℝ≥0) (hab : a * b < 1)
    (hφ : LipschitzWith a φ) (hψ : LipschitzWith b ψ) {x y : ℂ}
    (hx : φ (ψ x) = x) (hy : φ (ψ y) = y) : x = y := by
  have hcomp : LipschitzWith (a * b) (φ ∘ ψ) := hφ.comp hψ
  have hdist : dist x y ≤ (a * b : ℝ) * dist x y := by
    calc dist x y = dist (φ (ψ x)) (φ (ψ y)) := by rw [hx, hy]
      _ ≤ (a * b : ℝ) * dist x y := hcomp.dist_le_mul x y
  have hpos : (0 : ℝ) < 1 - (a * b : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  have hmul : (1 - (a * b : ℝ)) * dist x y ≤ 0 := by linarith
  have hle : dist x y ≤ 0 := nonpos_of_mul_nonpos_right hmul hpos
  exact dist_le_zero.mp hle

private lemma exists_unique_system (φ ψ : ℂ → ℂ) (a b : ℝ≥0) (hab : a * b < 1)
    (hφ : LipschitzWith a φ) (hψ : LipschitzWith b ψ) :
    ∃ u : ℂ × ℂ, ∀ v : ℂ × ℂ, (v.1 = φ v.2 ∧ v.2 = ψ v.1) ↔ v = u := by
  have hcontr : ContractingWith (a * b) (φ ∘ ψ) := ⟨hab, hφ.comp hψ⟩
  obtain ⟨u₁, hu₁, _⟩ := hcontr.exists_fixedPoint (0 : ℂ) (edist_ne_top _ _)
  have hu₁' : φ (ψ u₁) = u₁ := hu₁
  refine ⟨(u₁, ψ u₁), fun v => ?_⟩
  constructor
  · rintro ⟨hv1, hv2⟩
    have hvfix : φ (ψ v.1) = v.1 := by rw [← hv2, ← hv1]
    have h1 : v.1 = u₁ := fixedPt_unique_comp φ ψ a b hab hφ hψ hvfix hu₁'
    exact Prod.ext h1 (hv2.trans (congrArg ψ h1))
  · rintro rfl
    exact ⟨hu₁'.symm, rfl⟩

end Helpers

end OMA.P_mo_95156

theorem OMA.solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q f g F G a b hab hf hF hg hG hf_unif hg_unif hP hQ
  obtain ⟨u, hu⟩ := OMA.P_mo_95156.exists_unique_system F G a b hab hF hG
  have hz_ex : ∀ n : ℕ, ∃ z : ℂ × ℂ,
      ∀ v : ℂ × ℂ, (OMA.S_mo_95156.value (P n) v.1 v.2 = 0 ∧
        OMA.S_mo_95156.value (Q n) v.1 v.2 = 0) ↔ v = z := by
    intro n
    obtain ⟨zn, hzn⟩ := OMA.P_mo_95156.exists_unique_system (f n) (g n) a b hab (hf n) (hg n)
    refine ⟨zn, fun v => ?_⟩
    rw [← hzn v]
    simp only [hP, hQ]
  choose z hz using hz_ex
  have hu_eq : u.1 = F u.2 ∧ u.2 = G u.1 := (hu u).mpr rfl
  have hz_eq : ∀ n, (z n).1 = f n (z n).2 ∧ (z n).2 = g n (z n).1 := by
    intro n
    have h := (hz n (z n)).mpr rfl
    rwa [hP, hQ] at h
  have hf_pt : Filter.Tendsto (fun n => f n u.2) Filter.atTop (nhds (F u.2)) :=
    hf_unif.tendsto_at u.2
  have hg_pt : Filter.Tendsto (fun n => g n u.1) Filter.atTop (nhds (G u.1)) :=
    hg_unif.tendsto_at u.1
  have h1_bound : ∀ n, dist (z n).1 u.1 ≤
      ((a : ℝ) * dist (g n u.1) (G u.1) + dist (f n u.2) (F u.2)) / (1 - (a * b : ℝ)) := by
    intro n
    have hpos : (0 : ℝ) < 1 - (a * b : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
    have hd1 : dist (f n (z n).2) (f n (g n u.1)) ≤ (a : ℝ) * dist (z n).2 (g n u.1) :=
      (hf n).dist_le_mul _ _
    have hd2 : dist (z n).2 (g n u.1) ≤ (b : ℝ) * dist (z n).1 u.1 := by
      rw [(hz_eq n).2]
      exact (hg n).dist_le_mul _ _
    have hd3 : dist (f n (g n u.1)) (f n (G u.1)) ≤ (a : ℝ) * dist (g n u.1) (G u.1) :=
      (hf n).dist_le_mul _ _
    have htri : dist (z n).1 u.1 ≤
        (a : ℝ) * ((b : ℝ) * dist (z n).1 u.1) +
          ((a : ℝ) * dist (g n u.1) (G u.1) + dist (f n u.2) (F u.2)) := by
      calc dist (z n).1 u.1
          = dist (f n (z n).2) (F u.2) := by rw [(hz_eq n).1, hu_eq.1]
        _ ≤ dist (f n (z n).2) (f n (g n u.1)) + dist (f n (g n u.1)) (F u.2) :=
            dist_triangle _ _ _
        _ ≤ (a : ℝ) * dist (z n).2 (g n u.1) +
              (dist (f n (g n u.1)) (f n (G u.1)) + dist (f n (G u.1)) (F u.2)) :=
            add_le_add hd1 (dist_triangle _ _ _)
        _ ≤ (a : ℝ) * ((b : ℝ) * dist (z n).1 u.1) +
              ((a : ℝ) * dist (g n u.1) (G u.1) + dist (f n (G u.1)) (F u.2)) :=
            add_le_add (mul_le_mul_of_nonneg_left hd2 a.coe_nonneg)
              (add_le_add hd3 le_rfl)
        _ = (a : ℝ) * ((b : ℝ) * dist (z n).1 u.1) +
              ((a : ℝ) * dist (g n u.1) (G u.1) + dist (f n u.2) (F u.2)) := by
            rw [hu_eq.2]
    have hmul : (1 - (a * b : ℝ)) * dist (z n).1 u.1 ≤
        (a : ℝ) * dist (g n u.1) (G u.1) + dist (f n u.2) (F u.2) := by
      have : (a : ℝ) * ((b : ℝ) * dist (z n).1 u.1) = (a * b : ℝ) * dist (z n).1 u.1 := by
        ring
      linarith
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have hz1 : Filter.Tendsto (fun n => (z n).1) Filter.atTop (nhds u.1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have htop : Filter.Tendsto
        (fun n => ((a : ℝ) * dist (g n u.1) (G u.1) + dist (f n u.2) (F u.2)) /
          (1 - (a * b : ℝ)))
        Filter.atTop (nhds 0) := by
      have hg0 : Filter.Tendsto (fun n => dist (g n u.1) (G u.1)) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp hg_pt
      have hf0 : Filter.Tendsto (fun n => dist (f n u.2) (F u.2)) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp hf_pt
      simpa using ((hg0.const_mul (a : ℝ)).add hf0).div_const (1 - (a * b : ℝ))
    exact squeeze_zero (fun _ => dist_nonneg) h1_bound htop
  have hz2 : Filter.Tendsto (fun n => (z n).2) Filter.atTop (nhds u.2) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h2_bound : ∀ n, dist (z n).2 u.2 ≤
        (b : ℝ) * dist (z n).1 u.1 + dist (g n u.1) (G u.1) := by
      intro n
      calc dist (z n).2 u.2
          = dist (g n (z n).1) (G u.1) := by rw [(hz_eq n).2, hu_eq.2]
        _ ≤ dist (g n (z n).1) (g n u.1) + dist (g n u.1) (G u.1) := dist_triangle _ _ _
        _ ≤ (b : ℝ) * dist (z n).1 u.1 + dist (g n u.1) (G u.1) :=
            add_le_add ((hg n).dist_le_mul _ _) le_rfl
    have htop : Filter.Tendsto
        (fun n => (b : ℝ) * dist (z n).1 u.1 + dist (g n u.1) (G u.1))
        Filter.atTop (nhds 0) := by
      have hz0 : Filter.Tendsto (fun n => dist (z n).1 u.1) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp hz1
      have hg0 : Filter.Tendsto (fun n => dist (g n u.1) (G u.1)) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp hg_pt
      simpa using (hz0.const_mul (b : ℝ)).add hg0
    exact squeeze_zero (fun _ => dist_nonneg) h2_bound htop
  have hz_lim : Filter.Tendsto z Filter.atTop (nhds u) := by
    have hprod : Filter.Tendsto (fun n => ((z n).1, (z n).2)) Filter.atTop (nhds (u.1, u.2)) :=
      hz1.prodMk_nhds hz2
    simpa only [Prod.mk.eta] using hprod
  exact ⟨u, z, hu, hz, hz_lim⟩
