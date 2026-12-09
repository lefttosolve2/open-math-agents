import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R8 of Minimal graphs with a prescribed number of spanning trees
-- Credit: @zhongyuhaole
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R8

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

private lemma cheb_pair_strict (d : ℕ) (hd : 1 ≤ d) :
    ∀ k : ℕ,
      let p := Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
        (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) k
      1 ≤ p.1 ∧ p.1 < p.2 := by
  intro k
  induction k with
  | zero =>
    change 1 ≤ (1 : ℤ) ∧ (1 : ℤ) < (d : ℤ) + 1
    omega
  | succ k ih =>
    dsimp only at ih ⊢
    change 1 ≤ _ ∧ _ < ((d : ℤ) + 2) * _ - _
    constructor
    · omega
    · have h1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      nlinarith

private lemma cheb_delta_pos (d N : ℕ) (hd : 1 ≤ d) (hN : 2 ≤ N) :
    let cheb : ℕ → ℤ := fun k =>
      (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
        (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) k).1
    0 < ((d : ℤ) + 1) * cheb (N - 1) - cheb (N - 2) := by
  intro cheb
  have h1 : N - 1 = (N - 2) + 1 := by omega
  have hpair := cheb_pair_strict d hd (N - 2)
  have hprev : cheb (N - 1) = (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
      (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) (N - 2)).2 := by
    dsimp only [cheb]
    rw [h1]
  rw [hprev]
  have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  dsimp only [cheb] at hpair ⊢
  nlinarith

/-- Constant-degree hub-subset Chebyshev-Green integer identity: on the path `P_N` (`N ≥ 2`) plus
`s ≥ 2` independent hub vertices, where each path vertex `i` connects to a `d`-subset `S i ⊆ Fin s`
(`d ≥ 1`), the tridiagonal top-left block `d I_N + L(P_N)` has exact integer adjugate
`K i j = cheb (min i j) * cheb (N - 1 - max i j)` and determinant `Δ`, yielding the purely integral
Schur identity `τ(G) * Δ ^ (s - 2) = det (Δ • D - Bᵀ K B)` over `ℤ`. -/
def H1 : Prop :=
  ∀ (N d s : ℕ) (S : Fin N → Finset (Fin s)),
    2 ≤ N → 1 ≤ d → 2 ≤ s → (∀ i : Fin N, (S i).card = d) →
    let G : SimpleGraph (Fin (N + s)) :=
      SimpleGraph.fromRel (fun (a b : Fin (N + s)) =>
        if ha : a.val < N then
          if hb : b.val < N then a.val + 1 = b.val ∨ b.val + 1 = a.val
          else ⟨b.val - N, by omega⟩ ∈ S ⟨a.val, ha⟩
        else if hb : b.val < N then ⟨a.val - N, by omega⟩ ∈ S ⟨b.val, hb⟩
        else False)
    let cheb : ℕ → ℤ := fun k =>
      (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
        (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) k).1
    let Δ : ℤ := ((d : ℤ) + 1) * cheb (N - 1) - cheb (N - 2)
    let K : Matrix (Fin N) (Fin N) ℤ :=
      Matrix.of (fun i j => cheb (min i.val j.val) * cheb (N - 1 - max i.val j.val))
    let B : Matrix (Fin N) (Fin (s - 1)) ℤ :=
      Matrix.of (fun i a => if (⟨a.val, by omega⟩ : Fin s) ∈ S i then 1 else 0)
    let D : Matrix (Fin (s - 1)) (Fin (s - 1)) ℤ :=
      Matrix.diagonal (fun a =>
        ((Finset.univ.filter (fun i : Fin N => (⟨a.val, by omega⟩ : Fin s) ∈ S i)).card : ℤ))
    (numSpanningTrees G : ℤ) * Δ ^ (s - 2) = (Δ • D - B.transpose * K * B).det

/-- Purely integral Chebyshev-Green determinant coverage (zero graphs, zero rationals, zero matrix
inverses): for every `δ > 0`, there exist fixed `d ≥ 1`, `s ≥ 2`, and `N₀` such that every `n ≥ N₀`
satisfies `n * Δ ^ (s - 2) = det (Δ • D - Bᵀ K B)` for some `N ≥ 2` with `N + s ≤ δ * log n` and
some `d`-subset assignment `S : Fin N → Finset (Fin s)`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (d s N₀ : ℕ), 1 ≤ d ∧ 2 ≤ s ∧
    ∀ n ≥ N₀, ∃ (N : ℕ) (S : Fin N → Finset (Fin s)),
      2 ≤ N ∧ (∀ i : Fin N, (S i).card = d) ∧ ((N + s : ℕ) : ℝ) ≤ δ * Real.log (n : ℝ) ∧
      let cheb : ℕ → ℤ := fun k =>
        (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
          (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) k).1
      let Δ : ℤ := ((d : ℤ) + 1) * cheb (N - 1) - cheb (N - 2)
      let K : Matrix (Fin N) (Fin N) ℤ :=
        Matrix.of (fun i j => cheb (min i.val j.val) * cheb (N - 1 - max i.val j.val))
      let B : Matrix (Fin N) (Fin (s - 1)) ℤ :=
        Matrix.of (fun i a => if (⟨a.val, by omega⟩ : Fin s) ∈ S i then 1 else 0)
      let D : Matrix (Fin (s - 1)) (Fin (s - 1)) ℤ :=
        Matrix.diagonal (fun a =>
          ((Finset.univ.filter (fun i : Fin N => (⟨a.val, by omega⟩ : Fin s) ∈ S i)).card : ℤ))
      (n : ℤ) * Δ ^ (s - 2) = (Δ • D - B.transpose * K * B).det

open Filter Asymptotics in
theorem main : H1 → H2 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  intro hcheb hcov
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨d, s, N₀, hd, hs, hN₀⟩ := hcov ε hε
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hnN0 : N₀ ≤ n := le_trans (le_max_left N₀ 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨N, S, hN, hcard, hNs_le, hdet⟩ := hN₀ n hnN0
  let G : SimpleGraph (Fin (N + s)) :=
    SimpleGraph.fromRel (fun (a b : Fin (N + s)) =>
      if ha : a.val < N then
        if hb : b.val < N then a.val + 1 = b.val ∨ b.val + 1 = a.val
        else ⟨b.val - N, by omega⟩ ∈ S ⟨a.val, ha⟩
      else if hb : b.val < N then ⟨a.val - N, by omega⟩ ∈ S ⟨b.val, hb⟩
      else False)
  have h1 := hcheb N d s S hN hd hs hcard
  dsimp only at h1 hdet
  have hmul : (numSpanningTrees G : ℤ) *
      (((d : ℤ) + 1) * (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
        (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) (N - 1)).1 -
        (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
          (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) (N - 2)).1) ^ (s - 2) =
      (n : ℤ) *
      (((d : ℤ) + 1) * (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
        (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) (N - 1)).1 -
        (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
          (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) (N - 2)).1) ^ (s - 2) :=
    h1.trans hdet.symm
  have hΔpos : 0 < ((d : ℤ) + 1) * (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
      (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) (N - 1)).1 -
      (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
        (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) (N - 2)).1 :=
    cheb_delta_pos d N hd hN
  have hpow_ne : (((d : ℤ) + 1) * (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
      (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) (N - 1)).1 -
      (Nat.rec (motive := fun _ => ℤ × ℤ) (1, (d : ℤ) + 1)
        (fun _ ab => (ab.2, ((d : ℤ) + 2) * ab.2 - ab.1)) (N - 2)).1) ^ (s - 2) ≠ 0 :=
    pow_ne_zero _ hΔpos.ne'
  have htau_int : (numSpanningTrees G : ℤ) = (n : ℤ) := mul_right_cancel₀ hpow_ne hmul
  have htau : numSpanningTrees G = n := by exact_mod_cast htau_int
  have hα_le : α n ≤ N + s := Nat.sInf_le ⟨G, htau⟩
  have hα_bound : (α n : ℝ) ≤ ε * Real.log (n : ℝ) :=
    le_trans (by exact_mod_cast hα_le) hNs_le
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (α n : ℝ) by positivity),
    abs_of_nonneg hlog_pos.le]
  exact hα_bound

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R8
