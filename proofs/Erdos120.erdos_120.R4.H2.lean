import OMAReductions.R_Erdos120_erdos_120_R4
import Mathlib

/-!
# Proof of Erdos120.erdos_120.R4.H2

Every bounded infinite subset `A ⊆ ℝ` contains an affine copy `(fun x => c * x + d) '' Set.range a`
(`c ≠ 0`) of a normalized positive sequence `a : ℕ → ℝ` with `a 0 = 1` and super-exponential decay
`a (n + 1) ≤ a n / 2 ^ (n + 1)`.

Proof:
1. Embed `ℕ` injectively into `A` and apply Bolzano–Weierstrass (`isCompact_closedBall.tendsto_subseq`)
   to get an injective sequence `u n ∈ A` converging to some `L ∈ ℝ`.
2. Since `u n - L = 0` for at most one `n`, either `{n | 0 < u n - L}` or `{n | u n - L < 0}` is
   infinite; restricting to that side gives `sgn ∈ {1, -1}` and `v : ℕ → ℝ` with `v n > 0`,
   `v n → 0`, and `sgn * v n + L ∈ A`.
3. Recursively thin `v` so `v (idx (n + 1)) ≤ v (idx n) / 2 ^ (n + 1)` and normalize by `v (idx 0)`.
-/

open Filter Topology Set

namespace OMA.P_Erdos120_erdos_120_R4_H2

private lemma exists_one_sided_null {A : Set ℝ} (hA : A.Infinite) (hbd : Bornology.IsBounded A) :
    ∃ (v : ℕ → ℝ) (sgn L : ℝ), sgn ≠ 0 ∧ (∀ n, 0 < v n) ∧ Tendsto v atTop (𝓝 0) ∧
      ∀ n, sgn * v n + L ∈ A := by
  classical
  let e : ℕ ↪ A := hA.natEmbedding
  let u : ℕ → ℝ := fun n => (e n : ℝ)
  have huA : ∀ n, u n ∈ A := fun n => (e n).2
  have hu_inj : Function.Injective u := fun m n h => e.injective (Subtype.ext h)
  obtain ⟨R, hsub⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hbd
  obtain ⟨L, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : ℝ) R).tendsto_subseq (fun n => hsub (huA n))
  let g : ℕ → ℝ := fun n => u (φ n) - L
  have hg_inj : Function.Injective g := fun m n h =>
    hφ_mono.injective (hu_inj (by dsimp only [g] at h; linarith))
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have : Tendsto (fun n => u (φ n) - L) atTop (𝓝 (L - L)) :=
      hφ_tend.sub tendsto_const_nhds
    simpa using this
  let Spos : Set ℕ := {n | 0 < g n}
  let Sneg : Set ℕ := {n | g n < 0}
  have hunion_inf : (Spos ∪ Sneg).Infinite := by
    have hsub0 : {n : ℕ | g n = 0}.Subsingleton := fun m hm n hn => hg_inj (hm.trans hn.symm)
    have hfin0 : {n : ℕ | g n = 0}.Finite := hsub0.finite
    have hcompl : (Spos ∪ Sneg) = ({n : ℕ | g n = 0})ᶜ := by
      ext n
      simp only [Spos, Sneg, mem_union, mem_setOf_eq, mem_compl_iff]
      constructor
      · rintro (h | h) <;> linarith
      · intro h; exact (lt_or_gt_of_ne h).symm
    rw [hcompl, Set.compl_eq_univ_diff]
    exact Set.infinite_univ.diff hfin0
  rcases Set.infinite_union.mp hunion_inf with hpos_inf | hneg_inf
  · let ψ : ℕ → ℕ := Nat.nth (· ∈ Spos)
    have hψ_mono : StrictMono ψ := Nat.nth_strictMono hpos_inf
    have hψ_mem : ∀ n, ψ n ∈ Spos := fun n => Nat.nth_mem_of_infinite hpos_inf n
    refine ⟨fun n => g (ψ n), 1, L, one_ne_zero, fun n => hψ_mem n,
      hg_tend.comp hψ_mono.tendsto_atTop, fun n => ?_⟩
    simpa [g] using huA (φ (ψ n))
  · let ψ : ℕ → ℕ := Nat.nth (· ∈ Sneg)
    have hψ_mono : StrictMono ψ := Nat.nth_strictMono hneg_inf
    have hψ_mem : ∀ n, ψ n ∈ Sneg := fun n => Nat.nth_mem_of_infinite hneg_inf n
    refine ⟨fun n => -g (ψ n), -1, L, by norm_num, fun n => neg_pos.mpr (hψ_mem n),
      by simpa using (hg_tend.comp hψ_mono.tendsto_atTop).neg, fun n => ?_⟩
    simpa [g] using huA (φ (ψ n))

private noncomputable def thinIdx (v : ℕ → ℝ) (hv_pos : ∀ n, 0 < v n)
    (hv_tend : Tendsto v atTop (𝓝 0)) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := thinIdx v hv_pos hv_tend n
    have hε : 0 < v k / 2 ^ (n + 1) := by have := hv_pos k; positivity
    (Metric.tendsto_atTop.mp hv_tend (v k / 2 ^ (n + 1)) hε).choose

private lemma thinIdx_step (v : ℕ → ℝ) (hv_pos : ∀ n, 0 < v n)
    (hv_tend : Tendsto v atTop (𝓝 0)) (n : ℕ) :
    v (thinIdx v hv_pos hv_tend (n + 1)) ≤ v (thinIdx v hv_pos hv_tend n) / 2 ^ (n + 1) := by
  let k := thinIdx v hv_pos hv_tend n
  have hε : 0 < v k / 2 ^ (n + 1) := by have := hv_pos k; positivity
  have hspec := (Metric.tendsto_atTop.mp hv_tend (v k / 2 ^ (n + 1)) hε).choose_spec
  have hlt := hspec (thinIdx v hv_pos hv_tend (n + 1)) le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (hv_pos _)] at hlt
  exact hlt.le

end OMA.P_Erdos120_erdos_120_R4_H2

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R4.H2 := by
  intro A hA hbd
  obtain ⟨v, sgn, L, hsgn, hv_pos, hv_tend, hv_mem⟩ :=
    OMA.P_Erdos120_erdos_120_R4_H2.exists_one_sided_null hA hbd
  let idx := OMA.P_Erdos120_erdos_120_R4_H2.thinIdx v hv_pos hv_tend
  have hv0_pos : 0 < v (idx 0) := hv_pos (idx 0)
  let a : ℕ → ℝ := fun n => v (idx n) / v (idx 0)
  refine ⟨a, sgn * v (idx 0), L, mul_ne_zero hsgn hv0_pos.ne', ?_, ?_, ?_, ?_⟩
  · dsimp only [a]; exact div_self hv0_pos.ne'
  · intro n; exact div_pos (hv_pos (idx n)) hv0_pos
  · intro n
    dsimp only [a]
    have hstep := OMA.P_Erdos120_erdos_120_R4_H2.thinIdx_step v hv_pos hv_tend n
    have hdiv := div_le_div_of_nonneg_right hstep hv0_pos.le
    simpa [div_div, mul_comm] using hdiv
  · rintro y ⟨x, ⟨n, rfl⟩, rfl⟩
    dsimp only [a]
    have hsimp : sgn * v (idx 0) * (v (idx n) / v (idx 0)) + L = sgn * v (idx n) + L := by
      field_simp [hv0_pos.ne']
    rw [hsimp]
    exact hv_mem (idx n)
