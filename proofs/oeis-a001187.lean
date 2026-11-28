import OMAStatements.S_oeis_a001187

open MeasureTheory
open scoped ENNReal

private lemma connected_fin2_adj01 (G : SimpleGraph (Fin 2)) (hG : G.Connected) :
    G.Adj 0 1 := by
  rcases hG.preconnected 0 1 with ⟨p⟩
  cases p with
  | @cons _ w _ h_adj _ =>
    have hne : (0 : Fin 2) ≠ w := G.ne_of_adj h_adj
    match w, h_adj, hne with
    | ⟨0, _⟩, _, hne => exact absurd rfl hne
    | ⟨1, _⟩, h_adj, _ => exact h_adj

private lemma connected_fin2_subsingleton :
    Subsingleton {G : SimpleGraph (Fin 2) // G.Connected} := by
  constructor
  rintro ⟨G₁, h₁⟩ ⟨G₂, h₂⟩
  apply Subtype.ext
  ext u v
  have h1 := connected_fin2_adj01 G₁ h₁
  have h2 := connected_fin2_adj01 G₂ h₂
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    exact ⟨fun h => absurd h G₁.irrefl, fun h => absurd h G₂.irrefl⟩
  | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨fun _ => h2, fun _ => h1⟩
  | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨fun _ => G₂.adj_symm h2, fun _ => G₁.adj_symm h1⟩
  | ⟨1, _⟩, ⟨1, _⟩ =>
    exact ⟨fun h => absurd h G₁.irrefl, fun h => absurd h G₂.irrefl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001187.main) := by
  intro hmain
  have h3 := hmain 3 (by decide)
  have hsub : Set.univ.pi (fun _ : Fin 2 => Set.Icc (1 : ℝ) 2) ⊆
      OMA.S_oeis_a001187.cayleyPolytope 2 := by
    intro x hx
    refine ⟨fun i => (hx i (Set.mem_univ i)).1, fun i _ => (hx i (Set.mem_univ i)).2, ?_⟩
    intro i j _
    linarith [(hx j (Set.mem_univ j)).2, (hx i (Set.mem_univ i)).1]
  have hvol_box : volume (Set.univ.pi (fun _ : Fin 2 => Set.Icc (1 : ℝ) 2)) = 1 := by
    rw [volume_pi_pi]
    have h1 : ENNReal.ofReal ((2 : ℝ) - 1) = 1 := by norm_num
    simp [Real.volume_Icc, h1]
  have hvol_ge : (1 : ℝ≥0∞) ≤ volume (OMA.S_oeis_a001187.cayleyPolytope 2) := by
    rw [← hvol_box]
    exact measure_mono hsub
  have hlhs : (2 : ℝ≥0∞) ≤ ((3 - 1).factorial : ℝ≥0∞) *
      volume (OMA.S_oeis_a001187.cayleyPolytope (3 - 1)) := by
    have hfac : ((3 - 1).factorial : ℝ≥0∞) = 2 := by norm_num
    rw [hfac]
    calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * volume (OMA.S_oeis_a001187.cayleyPolytope (3 - 1)) :=
        mul_le_mul' le_rfl hvol_ge
  have hcard_nat : Nat.card {G : SimpleGraph (Fin 2) // G.Connected} ≤ 1 := by
    have : Subsingleton {G : SimpleGraph (Fin 2) // G.Connected} := connected_fin2_subsingleton
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  have hrhs : (Nat.card {G : SimpleGraph (Fin (3 - 1)) // G.Connected} : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast hcard_nat
  have hle : (2 : ℝ≥0∞) ≤ 1 := le_trans hlhs (h3.le.trans hrhs)
  have hnat : (2 : ℕ) ≤ 1 := by exact_mod_cast hle
  exact absurd hnat (by decide)
