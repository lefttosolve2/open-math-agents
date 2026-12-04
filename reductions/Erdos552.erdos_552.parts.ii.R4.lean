import FormalConjectures.ErdosProblems.«552»
import Mathlib

/-!
# Turán edge-count (`ex(N, C₄)`) reduction for Erdős Problem 552 (ii)

Reduces `R(C₄, K_{1,n}) ≤ n + √n - c` for infinitely many `n` to the pure-integer
Turán-deficit problem for `C₄`-free graphs: if for every `C : ℕ` there are
infinitely many `N` such that every `C₄`-free graph on `Fin N` has strictly fewer
than `N * (Nat.sqrt N - C) / 2` edges (`2 * |E(G)| < N * (Nat.sqrt N - C)`), then
handshaking forces a vertex of degree `< Nat.sqrt N - C`, whose non-neighbors form
a star `K_{1, n}` in `Gᶜ` with `n = N - (Nat.sqrt N - C)`, giving
`R(C₄, K_{1,n}) ≤ N ≤ n + √n - c`.

- `H1`: Handshaking and complement-star Ramsey upper-bound bridge (provable).
- `H2`: Open pure-`ℕ` Turán-deficit core for `C₄`-free graphs (no reals, no square
  roots in `ℝ`, no Ramsey numbers, no stars).
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R4

open SimpleGraph
open scoped Classical

/-- Handshaking and complement-star bridge: if every `C₄`-free graph on `Fin N` has
`2 * |E(G)| < N * d`, then `R(C₄, K_{1,n}) ≤ N` whenever `n + d = N` and `1 ≤ n`. -/
def H1 : Prop :=
  ∀ (N n d : ℕ), n + d = N → 1 ≤ n →
    (∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      ¬ (cycleGraph 4).IsContained G → 2 * G.edgeFinset.card < N * d) →
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) ≤ N

/-- Open Turán-deficit core: for every `C : ℕ`, infinitely many `N` satisfy that
every `C₄`-free graph on `Fin N` has `2 * |E(G)| < N * (Nat.sqrt N - C)`. -/
def H2 : Prop :=
  ∀ C : ℕ, Set.Infinite {N : ℕ |
    ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      ¬ (cycleGraph 4).IsContained G → 2 * G.edgeFinset.card < N * (Nat.sqrt N - C)}

theorem main : H1 → H2 → type_of% @Erdos552.erdos_552.parts.ii := by
  intro h1 h2 c hc
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨a, ha⟩ := exists_nat_ge c
  let C : ℕ := a + 2
  have hinf := h2 C
  rw [Set.infinite_iff_exists_gt] at hinf
  let M : ℕ := max ((C + 3) ^ 2) (2 * B + 10)
  obtain ⟨N, hN_turan, hNM⟩ := hinf M
  have hN_ge_sq : (C + 3) ^ 2 ≤ N := (le_max_left _ _).trans hNM.le
  have hN_gt_B : 2 * B + 10 < N := (le_max_right _ _).trans_lt hNM
  have hsq_ge : C + 3 ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    simpa [sq] using hN_ge_sq
  have hsq_le : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  let d : ℕ := Nat.sqrt N - C
  have hd_ge : 3 ≤ d := by omega
  have hd_le_sq : d ≤ Nat.sqrt N := Nat.sub_le _ _
  have hsq_lt_N : Nat.sqrt N < N := by
    have h3 : 3 ≤ Nat.sqrt N := by omega
    nlinarith
  let n : ℕ := N - d
  have hnd : n + d = N := Nat.sub_add_cancel (hd_le_sq.trans hsq_lt_N.le)
  have hn_pos : 1 ≤ n := by omega
  have hram : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) ≤ N :=
    h1 N n d hnd hn_pos hN_turan
  -- Show `(d + a)^2 ≤ n`, which yields `d + c ≤ √n` and hence `N ≤ n + √n - c`
  have hda_sq : (d + a) ^ 2 ≤ n := by
    have hda_eq : d + a + 2 = Nat.sqrt N := by omega
    have h1 : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using hsq_le
    nlinarith
  have hn_gt_B : B < n := by
    have : 2 * Nat.sqrt N ≤ N := by
      have h3 : 3 ≤ Nat.sqrt N := by omega
      nlinarith
    omega
  refine ⟨n, ?_, hn_gt_B⟩
  change (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) : ℝ) ≤
    (n : ℝ) + Real.sqrt n - c
  have hda_sq_R : ((d : ℝ) + (a : ℝ)) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hda_sq
  have hsqrt : (d : ℝ) + (a : ℝ) ≤ Real.sqrt n := by
    have h := Real.sqrt_le_sqrt hda_sq_R
    rwa [Real.sqrt_sq (by positivity)] at h
  have hram_R : (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) : ℝ) ≤
      (n : ℝ) + (d : ℝ) := by
    exact_mod_cast (hram.trans hnd.symm.le)
  linarith

end OMA.R_Erdos552_erdos_552_parts_ii_R4
