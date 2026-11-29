import OMAStatements.S_oeis_a163029
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Proof of OEIS A163029 recurrence via an 8x8 transfer matrix

We prove `OMA.S_oeis_a163029.main`, establishing that for all `n ≥ 7`,
`(a n : ℤ) = 7 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3) + a (n - 4) - 7 * a (n - 5) + a (n - 6)`.

The proof classifies valid prefixes of height `n + 1` (binary `(n + 1) × 3` arrays with a nonempty
top row in which every 1-cell is connected to the bottom row) into 8 states according to their
bottom-row mask and whether the two cells `{0, 2}` are already connected. We show that
`(a (n + 1) : ℤ) = dotProduct (vInit ᵥ* M ^ n) fVec` for an explicit 8x8 transfer matrix `M`,
and verify by `decide` that `(M^6 - 7•M^5 + 11•M^4 - 6•M^3 - M^2 + 7•M - 1).mulVec fVec = 0`.
-/

namespace OMA.A163029Proof

open OMA.S_oeis_a163029 SimpleGraph Matrix

/-! ### Part 1: Transfer matrix algebra and recurrence -/

/-- The bottom-row 1-mask associated to each of the 8 transfer-matrix states. -/
def mask : Fin 8 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | 3 => {0, 1}
  | 4 => {1, 2}
  | 5 => {0, 1, 2}
  | 6 => {0, 2}
  | 7 => {0, 2}

/-- Allowed one-row transitions between the 8 prefix states. -/
def transBool (s₁ s₂ : Fin 8) : Bool :=
  if s₁ = 7 then
    (s₂ == 5) || (s₂ == 7)
  else if s₂ = 6 then
    ((0 : Fin 3) ∈ mask s₁) && ((2 : Fin 3) ∈ mask s₁)
  else if s₂ = 7 then
    (((0 : Fin 3) ∈ mask s₁) && !((2 : Fin 3) ∈ mask s₁)) ||
      (!((0 : Fin 3) ∈ mask s₁) && ((2 : Fin 3) ∈ mask s₁))
  else
    decide (mask s₁ ∩ mask s₂).Nonempty

/-- The 8x8 transfer matrix for valid `n × 3` prefixes. -/
def M : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun s₁ s₂ => if transBool s₁ s₂ then 1 else 0

/-- Initial state vector for height `1` (row `0`). -/
def vInit : Fin 8 → ℤ := ![1, 1, 1, 1, 1, 1, 0, 1]

/-- Final indicator vector selecting connected configurations (all states except `7`). -/
def fVec : Fin 8 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 0]

/-- Polynomial in `M` annihilating `fVec`. -/
def P : Matrix (Fin 8) (Fin 8) ℤ :=
  M ^ 6 - 7 • M ^ 5 + 11 • M ^ 4 - 6 • M ^ 3 - M ^ 2 + 7 • M - 1

lemma P_mulVec_fVec : P.mulVec fVec = 0 := by
  decide

lemma dotProduct_vecMul_pow (m k : ℕ) :
    dotProduct (vInit ᵥ* M ^ (m + k)) fVec =
      dotProduct (vInit ᵥ* M ^ m) ((M ^ k).mulVec fVec) := by
  rw [pow_add, ← Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]

lemma recurrence_from_matrix (g : ℕ → ℤ)
    (hg : ∀ n ≥ 1, g n = dotProduct (vInit ᵥ* M ^ (n - 1)) fVec) :
    ∀ n ≥ 7, g n = 7 * g (n - 1) - 11 * g (n - 2) + 6 * g (n - 3) +
      g (n - 4) - 7 * g (n - 5) + g (n - 6) := by
  intro n hn
  set m := n - 7
  have h0 : n - 6 ≥ 1 := by omega
  have h1 : n - 5 ≥ 1 := by omega
  have h2 : n - 4 ≥ 1 := by omega
  have h3 : n - 3 ≥ 1 := by omega
  have h4 : n - 2 ≥ 1 := by omega
  have h5 : n - 1 ≥ 1 := by omega
  have h6 : n ≥ 1 := by omega
  have e0 : n - 6 - 1 = m + 0 := by omega
  have e1 : n - 5 - 1 = m + 1 := by omega
  have e2 : n - 4 - 1 = m + 2 := by omega
  have e3 : n - 3 - 1 = m + 3 := by omega
  have e4 : n - 2 - 1 = m + 4 := by omega
  have e5 : n - 1 - 1 = m + 5 := by omega
  have e6 : n - 1 = m + 6 := by omega
  have hzero : dotProduct (vInit ᵥ* M ^ m) (P.mulVec fVec) = 0 := by
    rw [P_mulVec_fVec, dotProduct_zero]
  rw [hg n h6, hg (n - 1) h5, hg (n - 2) h4, hg (n - 3) h3,
    hg (n - 4) h2, hg (n - 5) h1, hg (n - 6) h0]
  rw [e0, e1, e2, e3, e4, e5, e6]
  simp only [dotProduct_vecMul_pow, pow_zero, pow_one, Matrix.one_mulVec]
  simp only [P, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul] at hzero
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hzero
  linarith

/-! ### Part 2: Grid graph adjacency helpers -/

lemma grid_adj_iff {n : ℕ} {u v : Fin n × Fin 3} :
    (grid n).Adj u v ↔
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
  simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  tauto

lemma grid_adj_horiz {n : ℕ} (r : Fin n) {c₁ c₂ : Fin 3}
    (h : c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val) :
    (grid n).Adj (r, c₁) (r, c₂) :=
  grid_adj_iff.mpr (Or.inl ⟨rfl, h⟩)

lemma grid_adj_vert {n : ℕ} (c : Fin 3) :
    (grid (n + 2)).Adj ((Fin.last n).castSucc, c) (Fin.last (n + 1), c) :=
  grid_adj_iff.mpr (Or.inr ⟨rfl, Or.inl (by simp)⟩)

lemma grid_adj_castSucc_iff {n : ℕ} {u v : Fin (n + 1) × Fin 3} :
    (grid (n + 2)).Adj (u.1.castSucc, u.2) (v.1.castSucc, v.2) ↔ (grid (n + 1)).Adj u v := by
  simp only [grid_adj_iff, Fin.val_castSucc, Fin.castSucc_inj]

lemma grid_adj_to_last {n : ℕ} {r : Fin (n + 1)} {c₁ c₂ : Fin 3}
    (h : (grid (n + 2)).Adj (r.castSucc, c₁) (Fin.last (n + 1), c₂)) :
    r = Fin.last n ∧ c₁ = c₂ := by
  rw [grid_adj_iff] at h
  rcases h with ⟨hr, _⟩ | ⟨hc, hr⟩
  · exfalso
    have := congrArg Fin.val hr
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  · refine ⟨Fin.ext ?_, hc⟩
    simp only [Fin.val_castSucc, Fin.val_last] at hr ⊢
    omega

lemma grid_adj_last_0_only {n : ℕ} {v : Fin (n + 2) × Fin 3}
    (h : (grid (n + 2)).Adj (Fin.last (n + 1), 0) v) :
    v = (Fin.last (n + 1), 1) ∨ v = ((Fin.last n).castSucc, 0) := by
  rw [grid_adj_iff] at h
  rcases h with ⟨hr, hc⟩ | ⟨hc, hr⟩
  · left
    refine Prod.ext hr.symm (Fin.ext ?_)
    simp only [Fin.val_zero] at hc
    change v.2.val = 1
    omega
  · right
    refine Prod.ext (Fin.ext ?_) hc.symm
    simp only [Fin.val_last, Fin.val_castSucc] at hr ⊢
    omega

/-! ### Part 3: Valid prefixes, states, and connection to `good` -/

/-- The set of 1-columns in the bottom row `Fin.last n` of `S`. -/
def botRow {n : ℕ} (S : Finset (Fin (n + 1) × Fin 3)) : Finset (Fin 3) :=
  Finset.univ.filter fun c => (Fin.last n, c) ∈ S

lemma mem_botRow {n : ℕ} {S : Finset (Fin (n + 1) × Fin 3)} {c : Fin 3} :
    c ∈ botRow S ↔ (Fin.last n, c) ∈ S := by
  simp [botRow]

/-- A valid prefix of height `n + 1`: row `0` is nonempty, and every 1-cell is connected in `ones S`
to some 1-cell in the bottom row `Fin.last n`. -/
def validPrefix {n : ℕ} (S : Finset (Fin (n + 1) × Fin 3)) : Prop :=
  (∃ c : Fin 3, (0, c) ∈ S) ∧
  ∀ u : (S : Set (Fin (n + 1) × Fin 3)),
    ∃ c : Fin 3, ∃ h : (Fin.last n, c) ∈ S,
      (ones S).Reachable u ⟨(Fin.last n, c), h⟩

/-- All 1-cells in the bottom row `Fin.last n` are mutually reachable in `ones S`. -/
def botConnected {n : ℕ} (S : Finset (Fin (n + 1) × Fin 3)) : Prop :=
  ∀ c₁ c₂ : Fin 3, ∀ (h₁ : (Fin.last n, c₁) ∈ S) (h₂ : (Fin.last n, c₂) ∈ S),
    (ones S).Reachable ⟨(Fin.last n, c₁), h₁⟩ ⟨(Fin.last n, c₂), h₂⟩

/-- `S` is a valid prefix in transfer-matrix state `s`. -/
def hasState {n : ℕ} (S : Finset (Fin (n + 1) × Fin 3)) (s : Fin 8) : Prop :=
  validPrefix S ∧ botRow S = mask s ∧ (if s = 7 then ¬botConnected S else botConnected S)

/-- Number of `(n + 1) × 3` valid prefixes in state `s`. -/
noncomputable def countState (n : ℕ) (s : Fin 8) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin (n + 1) × Fin 3))).filter (fun S => hasState S s)).card

lemma botConnected_of_ne_02 {n : ℕ} {S : Finset (Fin (n + 1) × Fin 3)}
    (hR : botRow S ≠ ({0, 2} : Finset (Fin 3))) : botConnected S := by
  intro c₁ c₂ h₁ h₂
  have h10 : ∀ (ha : (Fin.last n, 0) ∈ S) (hb : (Fin.last n, 1) ∈ S),
      (ones S).Reachable ⟨(Fin.last n, 0), ha⟩ ⟨(Fin.last n, 1), hb⟩ :=
    fun ha hb => Adj.reachable (grid_adj_horiz (Fin.last n) (Or.inl rfl))
  have h12 : ∀ (ha : (Fin.last n, 1) ∈ S) (hb : (Fin.last n, 2) ∈ S),
      (ones S).Reachable ⟨(Fin.last n, 1), ha⟩ ⟨(Fin.last n, 2), hb⟩ :=
    fun ha hb => Adj.reachable (grid_adj_horiz (Fin.last n) (Or.inl rfl))
  fin_cases c₁ <;> fin_cases c₂ <;> dsimp at h₁ h₂ ⊢
  · exact Reachable.refl _
  · exact h10 h₁ h₂
  · have hm1 : (Fin.last n, 1) ∈ S := by
      by_contra hnot
      apply hR
      ext c
      simp only [mem_botRow, Finset.mem_insert, Finset.mem_singleton]
      fin_cases c <;> dsimp
      · simp [h₁]
      · simp [hnot]
      · simp [h₂]
    exact (h10 h₁ hm1).trans (h12 hm1 h₂)
  · exact (h10 h₂ h₁).symm
  · exact Reachable.refl _
  · exact h12 h₁ h₂
  · have hm1 : (Fin.last n, 1) ∈ S := by
      by_contra hnot
      apply hR
      ext c
      simp only [mem_botRow, Finset.mem_insert, Finset.mem_singleton]
      fin_cases c <;> dsimp
      · simp [h₂]
      · simp [hnot]
      · simp [h₁]
    exact ((h10 h₂ hm1).trans (h12 hm1 h₁)).symm
  · exact (h12 h₂ h₁).symm
  · exact Reachable.refl _

lemma botConnected_iff_02 {n : ℕ} {S : Finset (Fin (n + 1) × Fin 3)}
    (hR : botRow S = ({0, 2} : Finset (Fin 3)))
    (h0 : (Fin.last n, 0) ∈ S) (h2 : (Fin.last n, 2) ∈ S) :
    botConnected S ↔
      (ones S).Reachable ⟨(Fin.last n, 0), h0⟩ ⟨(Fin.last n, 2), h2⟩ := by
  constructor
  · intro h
    exact h 0 2 h0 h2
  · intro h c₁ c₂ hc₁ hc₂
    have m₁ : c₁ ∈ ({0, 2} : Finset (Fin 3)) := hR ▸ mem_botRow.mpr hc₁
    have m₂ : c₂ ∈ ({0, 2} : Finset (Fin 3)) := hR ▸ mem_botRow.mpr hc₂
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp at m₁ m₂ hc₁ hc₂ ⊢ <;> simp at m₁ m₂
    · exact Reachable.refl _
    · exact h
    · exact h.symm
    · exact Reachable.refl _

lemma hasState_unique {n : ℕ} {S : Finset (Fin (n + 1) × Fin 3)} {s₁ s₂ : Fin 8}
    (h₁ : hasState S s₁) (h₂ : hasState S s₂) : s₁ = s₂ := by
  have hm : mask s₁ = mask s₂ := h₁.2.1.symm.trans h₂.2.1
  have hcases : ∀ a b : Fin 8, mask a = mask b →
      a = b ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) := by decide
  rcases hcases s₁ s₂ hm with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exfalso
    have hc₁ := h₁.2.2
    have hc₂ := h₂.2.2
    simp only [show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte] at hc₁ hc₂
    exact hc₂ hc₁
  · exfalso
    have hc₁ := h₁.2.2
    have hc₂ := h₂.2.2
    simp only [show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte] at hc₁ hc₂
    exact hc₁ hc₂

lemma exists_state_of_validPrefix {n : ℕ} {S : Finset (Fin (n + 1) × Fin 3)}
    (hS : validPrefix S) : ∃ s : Fin 8, hasState S s := by
  have hne : (botRow S).Nonempty := by
    rcases hS.1 with ⟨c₀, hc₀⟩
    rcases hS.2 ⟨(0, c₀), hc₀⟩ with ⟨c, hc, _⟩
    exact ⟨c, mem_botRow.mpr hc⟩
  by_cases h02 : botRow S = ({0, 2} : Finset (Fin 3))
  · by_cases hbc : botConnected S
    · exact ⟨6, hS, h02, by simp [hbc]⟩
    · exact ⟨7, hS, h02, by simp [hbc]⟩
  · have hbc : botConnected S := botConnected_of_ne_02 h02
    have hcases : ∃ s : Fin 8, s ≠ 7 ∧ botRow S = mask s := by
      have hsub : ∀ R : Finset (Fin 3), R.Nonempty → R ≠ {0, 2} →
          ∃ s : Fin 8, s ≠ 7 ∧ R = mask s := by
        decide
      exact hsub (botRow S) hne h02
    rcases hcases with ⟨s, hs7, hmask⟩
    exact ⟨s, hS, hmask, by simp [hs7, hbc]⟩

lemma good_iff_exists_state {n : ℕ} (S : Finset (Fin (n + 1) × Fin 3)) :
    good S ↔ ∃ s : Fin 8, s ≠ 7 ∧ hasState S s := by
  constructor
  · intro ⟨hconn, p, q, hp, hq, _⟩
    have hp0 : p.1.1 = 0 := Fin.ext hp
    have hqn : q.1.1 = Fin.last n := Fin.ext (by simpa using hq)
    have hp_mem : (0, p.1.2) ∈ S := by
      have : (0, p.1.2) = p.1 := Prod.ext hp0.symm rfl
      rw [this]; exact p.2
    have hq_mem : (Fin.last n, q.1.2) ∈ S := by
      have : (Fin.last n, q.1.2) = q.1 := Prod.ext hqn.symm rfl
      rw [this]; exact q.2
    have hvp : validPrefix S := by
      refine ⟨⟨p.1.2, hp_mem⟩, fun u => ⟨q.1.2, hq_mem, ?_⟩⟩
      have hqeq : (⟨(Fin.last n, q.1.2), hq_mem⟩ : (S : Set _)) = q :=
        Subtype.ext (Prod.ext hqn.symm rfl)
      rw [hqeq]
      exact hconn.preconnected u q
    rcases exists_state_of_validPrefix hvp with ⟨s, hs⟩
    have hbc : botConnected S := fun c₁ c₂ h₁ h₂ => hconn.preconnected _ _
    have hs7 : s ≠ 7 := by
      intro h7
      have := hs.2.2
      simp [h7] at this
      exact this hbc
    exact ⟨s, hs7, hs⟩
  · rintro ⟨s, hs7, hvp, _, hbc⟩
    simp [hs7] at hbc
    rcases hvp.1 with ⟨c₀, hc₀⟩
    rcases hvp.2 ⟨(0, c₀), hc₀⟩ with ⟨cb, hcb, hreach⟩
    have hconn : (ones S).Connected := by
      have : Nonempty (S : Set (Fin (n + 1) × Fin 3)) := ⟨⟨(0, c₀), hc₀⟩⟩
      refine ⟨fun u v => ?_⟩
      rcases hvp.2 u with ⟨cu, hcu, hu⟩
      rcases hvp.2 v with ⟨cv, hcv, hv⟩
      exact hu.trans ((hbc cu cv hcu hcv).trans hv.symm)
    exact ⟨hconn, ⟨(0, c₀), hc₀⟩, ⟨(Fin.last n, cb), hcb⟩, rfl, by simp, hreach⟩

lemma a_eq_dotProduct_countState (n : ℕ) :
    (a (n + 1) : ℤ) = dotProduct (fun s => (countState n s : ℤ)) fVec := by
  classical
  have hpart :
      (Finset.univ.filter (fun S : Finset (Fin (n + 1) × Fin 3) => good S)) =
        (Finset.univ.filter (fun s : Fin 8 => s ≠ 7)).biUnion
          (fun s => Finset.univ.filter (fun S => hasState S s)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      good_iff_exists_state]
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ.filter (fun s : Fin 8 => s ≠ 7)))
        (fun s => Finset.univ.filter (fun S : Finset (Fin (n + 1) × Fin 3) => hasState S s)) := by
    intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (hasState_unique h₁ h₂)
  have hcard : a (n + 1) = ∑ s ∈ Finset.univ.filter (fun s : Fin 8 => s ≠ 7), countState n s := by
    rw [a]
    simp only [countState]
    rw [hpart, Finset.card_biUnion hdisj]
  rw [hcard]
  push_cast
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin 8 => s ≠ 7)]
  have htail : ∑ s ∈ Finset.univ.filter (fun s : Fin 8 => ¬s ≠ 7), (countState n s : ℤ) * fVec s = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
    subst hs
    simp [fVec]
  rw [htail, add_zero]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hf : fVec s = 1 := by
    fin_cases s <;> dsimp at hs ⊢ <;> first | rfl | exact absurd rfl hs
  rw [hf, mul_one]

/-! ### Part 4: Base case `n = 0` (height `1`) -/

lemma countState_zero (s : Fin 8) : (countState 0 s : ℤ) = vInit s := by
  classical
  have hbot02 : ∀ S : Finset (Fin 1 × Fin 3), botRow S = ({0, 2} : Finset (Fin 3)) →
      ¬botConnected S := by
    intro S hR hbc
    have h0 : (Fin.last 0, (0 : Fin 3)) ∈ S := mem_botRow.mp (by simp [hR])
    have h2 : (Fin.last 0, (2 : Fin 3)) ∈ S := mem_botRow.mp (by simp [hR])
    have hr := hbc 0 2 h0 h2
    rcases hr with ⟨w⟩
    cases w with
    | @cons _ v _ hadj _ =>
      have hv : (grid 1).Adj (Fin.last 0, 0) v.1 := hadj
      rw [grid_adj_iff] at hv
      rcases hv with ⟨hr1, hc⟩ | ⟨_, hr1⟩
      · have hv1 : v.1.2 = 1 := by
          ext; simp only [Fin.val_zero] at hc; omega
        have hv0 : v.1.1 = Fin.last 0 := hr1.symm
        have hmem : (1 : Fin 3) ∈ botRow S := by
          rw [mem_botRow, ← hv0, ← hv1]
          exact v.2
        rw [hR] at hmem
        revert hmem; decide
      · omega
  have hvalid0 : ∀ S : Finset (Fin 1 × Fin 3), validPrefix S ↔ (botRow S).Nonempty := by
    intro S
    constructor
    · rintro ⟨⟨c, hc⟩, _⟩
      exact ⟨c, mem_botRow.mpr hc⟩
    · rintro ⟨c, hc⟩
      refine ⟨⟨c, mem_botRow.mp hc⟩, fun u => ?_⟩
      rcases u with ⟨⟨r, c'⟩, hu⟩
      have hr : r = Fin.last 0 := Fin.ext (by omega)
      subst hr
      exact ⟨c', hu, Reachable.refl _⟩
  have huniq : ∀ R : Finset (Fin 3),
      ∃! S : Finset (Fin 1 × Fin 3), botRow S = R := by
    intro R
    refine ⟨R.image (fun c => ((0 : Fin 1), c)), ?_, ?_⟩
    · ext c
      simp [mem_botRow]
    · intro S hS
      ext ⟨r, c⟩
      have hr : r = Fin.last 0 := Fin.ext (by omega)
      subst hr
      simp [← hS, mem_botRow]
  have hne_mask : (mask s).Nonempty := by fin_cases s <;> decide
  by_cases hs6 : s = 6
  · subst hs6
    have hemp : (Finset.univ.filter (fun S : Finset (Fin 1 × Fin 3) => hasState S 6)) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, hR, hbc⟩
      simp at hbc
      exact hbot02 S hR hbc
    simp [countState, hemp, vInit]
  · rcases huniq (mask s) with ⟨S₀, hS₀, hS₀_uniq⟩
    have hsing : (Finset.univ.filter (fun S : Finset (Fin 1 × Fin 3) => hasState S s)) = {S₀} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        exact hS₀_uniq S h.2.1
      · intro h
        subst h
        refine ⟨(hvalid0 S).mpr (hS₀.symm ▸ hne_mask), hS₀, ?_⟩
        by_cases hs7 : s = 7
        · subst hs7
          simp [hbot02 S hS₀]
        · simp only [hs7, ↓reduceIte]
          apply botConnected_of_ne_02
          rw [hS₀]
          fin_cases s <;> dsimp at hs6 hs7 ⊢ <;>
            first | decide | exact absurd rfl hs6 | exact absurd rfl hs7
    have hv : vInit s = 1 := by
      fin_cases s <;> dsimp at hs6 ⊢ <;> first | rfl | exact absurd rfl hs6
    simp [countState, hsing, hv]

/-! ### Part 5: Inductive step (`n → n + 1`) -/

/-- The top `n + 1` rows of an `(n + 2) × 3` array `S`. -/
def topPart {n : ℕ} (S : Finset (Fin (n + 2) × Fin 3)) : Finset (Fin (n + 1) × Fin 3) :=
  Finset.univ.filter fun u => (u.1.castSucc, u.2) ∈ S

/-- Combine an `(n + 1) × 3` top part `T` and a bottom row `R ⊆ Fin 3` into an `(n + 2) × 3` array. -/
def joinPrefix {n : ℕ} (T : Finset (Fin (n + 1) × Fin 3)) (R : Finset (Fin 3)) :
    Finset (Fin (n + 2) × Fin 3) :=
  T.image (fun u => (u.1.castSucc, u.2)) ∪ R.image (fun c => (Fin.last (n + 1), c))

lemma mem_joinPrefix_castSucc {n : ℕ} {T : Finset (Fin (n + 1) × Fin 3)} {R : Finset (Fin 3)}
    {r : Fin (n + 1)} {c : Fin 3} :
    (r.castSucc, c) ∈ joinPrefix T R ↔ (r, c) ∈ T := by
  simp only [joinPrefix, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, Fin.castSucc_inj]
  constructor
  · rintro (⟨⟨r', c'⟩, hT, rfl, rfl⟩ | ⟨c', _, hr, _⟩)
    · exact hT
    · exact absurd hr (Fin.castSucc_ne_last r).symm
  · intro hT
    exact Or.inl ⟨(r, c), hT, rfl, rfl⟩

lemma mem_joinPrefix_last {n : ℕ} {T : Finset (Fin (n + 1) × Fin 3)} {R : Finset (Fin 3)}
    {c : Fin 3} :
    (Fin.last (n + 1), c) ∈ joinPrefix T R ↔ c ∈ R := by
  simp only [joinPrefix, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨⟨r', c'⟩, _, h⟩ | ⟨c', hR, h⟩)
    · exact absurd (congrArg Prod.fst h) (Fin.castSucc_ne_last r')
    · rcases Prod.mk.inj h with ⟨_, rfl⟩
      exact hR
  · intro hR
    exact Or.inr ⟨c, hR, rfl⟩

lemma topPart_joinPrefix {n : ℕ} (T : Finset (Fin (n + 1) × Fin 3)) (R : Finset (Fin 3)) :
    topPart (joinPrefix T R) = T := by
  ext ⟨r, c⟩
  simp [topPart, mem_joinPrefix_castSucc]

lemma botRow_joinPrefix {n : ℕ} (T : Finset (Fin (n + 1) × Fin 3)) (R : Finset (Fin 3)) :
    botRow (joinPrefix T R) = R := by
  ext c
  simp [mem_botRow, mem_joinPrefix_last]

lemma joinPrefix_topPart_botRow {n : ℕ} (S : Finset (Fin (n + 2) × Fin 3)) :
    joinPrefix (topPart S) (botRow S) = S := by
  ext ⟨r, c⟩
  refine Fin.lastCases ?_ (fun i => ?_) r
  · simp [mem_joinPrefix_last, mem_botRow]
  · simp [mem_joinPrefix_castSucc, topPart]

/-- Graph Lemma A: Lifting reachability from `ones T` into `ones (joinPrefix T R)`. -/
lemma reachable_lift {n : ℕ} {T : Finset (Fin (n + 1) × Fin 3)} {R : Finset (Fin 3)}
    {u v : (T : Set (Fin (n + 1) × Fin 3))}
    (h : (ones T).Reachable u v) :
    (ones (joinPrefix T R)).Reachable
      ⟨(u.1.1.castSucc, u.1.2), mem_joinPrefix_castSucc.mpr u.2⟩
      ⟨(v.1.1.castSucc, v.1.2), mem_joinPrefix_castSucc.mpr v.2⟩ := by
  let f : ones T →g ones (joinPrefix T R) :=
    { toFun := fun x => ⟨(x.1.1.castSucc, x.1.2), mem_joinPrefix_castSucc.mpr x.2⟩
      map_rel' := fun hadj => grid_adj_castSucc_iff.mpr hadj }
  rcases h with ⟨w⟩
  exact ⟨w.map f⟩

lemma mem_T_of_castSucc {n : ℕ} {T : Finset (Fin (n + 1) × Fin 3)} {R : Finset (Fin 3)}
    {x : ((joinPrefix T R : Finset _) : Set (Fin (n + 2) × Fin 3))}
    {r : Fin (n + 1)} (hr : r.castSucc = x.1.1) :
    (r, x.1.2) ∈ T := by
  apply (mem_joinPrefix_castSucc (R := R)).mp
  have h1 : (r.castSucc, x.1.2) = x.1 := Prod.ext hr rfl
  rw [h1]
  exact x.2

/-- Graph Lemma B: Any walk in `ones (joinPrefix T R)` from a top-part vertex to a bottom-row
vertex must exit `T` via some `(Fin.last n, c) ∈ T` with `c ∈ R`. -/
lemma walk_to_last_exits_botRow {n : ℕ} {T : Finset (Fin (n + 1) × Fin 3)} {R : Finset (Fin 3)}
    {x y : ((joinPrefix T R : Finset _) : Set (Fin (n + 2) × Fin 3))}
    (w : (ones (joinPrefix T R)).Walk x y)
    (hx : x.1.1 ≠ Fin.last (n + 1)) (hy : y.1.1 = Fin.last (n + 1)) :
    ∃ r : Fin (n + 1), ∃ (hr : r.castSucc = x.1.1),
      ∃ c : Fin 3, ∃ (hcT : (Fin.last n, c) ∈ T),
        c ∈ R ∧
        (ones T).Reachable
          ⟨(r, x.1.2), mem_T_of_castSucc hr⟩
          ⟨(Fin.last n, c), hcT⟩ := by
  induction w with
  | nil => exact absurd hy hx
  | @cons a b d hadj w' ih =>
    obtain ⟨ra, hra⟩ := Fin.exists_castSucc_eq.mpr hx
    have haT : (ra, a.1.2) ∈ T := mem_T_of_castSucc hra
    by_cases hb : b.1.1 = Fin.last (n + 1)
    · have hadj' : (grid (n + 2)).Adj (ra.castSucc, a.1.2) (Fin.last (n + 1), b.1.2) := by
        have h1 : a.1 = (ra.castSucc, a.1.2) := Prod.ext hra.symm rfl
        have h2 : b.1 = (Fin.last (n + 1), b.1.2) := Prod.ext hb rfl
        rw [← h1, ← h2]
        exact hadj
      obtain ⟨rfl, hc_eq⟩ := grid_adj_to_last hadj'
      have hbR : a.1.2 ∈ R := mem_joinPrefix_last.mp (by
        have h2 : b.1 = (Fin.last (n + 1), a.1.2) := Prod.ext hb hc_eq.symm
        rw [← h2]; exact b.2)
      exact ⟨Fin.last n, hra, a.1.2, haT, hbR, Reachable.refl _⟩
    · obtain ⟨rb, hrb, c, hcT, hcR, hreach⟩ := ih hb hy
      have habT : (ones T).Adj
          ⟨(ra, a.1.2), haT⟩
          ⟨(rb, b.1.2), mem_T_of_castSucc hrb⟩ := by
        dsimp only [ones, SimpleGraph.induce, SimpleGraph.comap, Function.Embedding.subtype_apply]
        apply grid_adj_castSucc_iff.mp
        have h1 : (ra.castSucc, a.1.2) = a.1 := Prod.ext hra rfl
        have h2 : (rb.castSucc, b.1.2) = b.1 := Prod.ext hrb rfl
        rw [h1, h2]
        exact hadj
      exact ⟨ra, hra, c, hcT, hcR, habT.reachable.trans hreach⟩

/-- Helper for Graph Lemma C: A walk in `ones (joinPrefix T {0, 2})` from a top-part vertex to
`(Fin.last (n + 1), 2)` that avoids `(Fin.last (n + 1), 0)` stays in `T` until `(Fin.last n, 2)`. -/
lemma walk_to_last2_avoiding_last0 {n : ℕ} {T : Finset (Fin (n + 1) × Fin 3)}
    {h0 : (Fin.last (n + 1), (0 : Fin 3)) ∈ joinPrefix T {0, 2}}
    {h2 : (Fin.last (n + 1), (2 : Fin 3)) ∈ joinPrefix T {0, 2}}
    {x y : ((joinPrefix T {0, 2} : Finset _) : Set (Fin (n + 2) × Fin 3))}
    (w : (ones (joinPrefix T {0, 2})).Walk x y)
    (hy : y = ⟨(Fin.last (n + 1), 2), h2⟩)
    (hx : x.1.1 ≠ Fin.last (n + 1))
    (havoid : (⟨(Fin.last (n + 1), 0), h0⟩ : ((joinPrefix T {0, 2} : Finset _) : Set _)) ∉ w.support) :
    ∃ r : Fin (n + 1), ∃ (hr : r.castSucc = x.1.1),
      ∃ (ht2 : (Fin.last n, (2 : Fin 3)) ∈ T),
        (ones T).Reachable
          ⟨(r, x.1.2), mem_T_of_castSucc hr⟩
          ⟨(Fin.last n, 2), ht2⟩ := by
  induction w with
  | nil =>
    subst hy
    exact absurd rfl hx
  | @cons a b _ hadj w' ih =>
    obtain ⟨ra, hra⟩ := Fin.exists_castSucc_eq.mpr hx
    have haT : (ra, a.1.2) ∈ T := mem_T_of_castSucc hra
    have havoid' : (⟨(Fin.last (n + 1), 0), h0⟩ : ((joinPrefix T {0, 2} : Finset _) : Set _)) ∉ w'.support :=
      fun hm => havoid (List.mem_cons_of_mem _ hm)
    by_cases hb : b.1.1 = Fin.last (n + 1)
    · have hbR : b.1.2 ∈ ({0, 2} : Finset (Fin 3)) := mem_joinPrefix_last.mp (by
        have h2b : b.1 = (Fin.last (n + 1), b.1.2) := Prod.ext hb rfl
        rw [← h2b]; exact b.2)
      have hb_ne0 : b.1.2 ≠ 0 := by
        intro hc0
        apply havoid'
        have hbeq : b = ⟨(Fin.last (n + 1), 0), h0⟩ := Subtype.ext (Prod.ext hb hc0)
        rw [← hbeq]
        exact SimpleGraph.Walk.start_mem_support w'
      have hb2 : b.1.2 = 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbR
        exact hbR.resolve_left hb_ne0
      have hadj' : (grid (n + 2)).Adj (ra.castSucc, a.1.2) (Fin.last (n + 1), 2) := by
        have h1 : a.1 = (ra.castSucc, a.1.2) := Prod.ext hra.symm rfl
        have h2b : b.1 = (Fin.last (n + 1), 2) := Prod.ext hb hb2
        rw [← h1, ← h2b]
        exact hadj
      obtain ⟨rfl, ha2⟩ := grid_adj_to_last hadj'
      have ht2 : (Fin.last n, (2 : Fin 3)) ∈ T := by rw [← ha2]; exact haT
      refine ⟨Fin.last n, hra, ht2, ?_⟩
      have heq : (⟨(Fin.last n, a.1.2), mem_T_of_castSucc hra⟩ : (T : Set _)) =
          ⟨(Fin.last n, 2), ht2⟩ := Subtype.ext (Prod.ext rfl ha2)
      rw [heq]
    · obtain ⟨rb, hrb, ht2, hreach⟩ := ih hy hb havoid'
      have habT : (ones T).Adj
          ⟨(ra, a.1.2), haT⟩
          ⟨(rb, b.1.2), mem_T_of_castSucc hrb⟩ := by
        dsimp only [ones, SimpleGraph.induce, SimpleGraph.comap, Function.Embedding.subtype_apply]
        apply grid_adj_castSucc_iff.mp
        have h1 : (ra.castSucc, a.1.2) = a.1 := Prod.ext hra rfl
        have h2b : (rb.castSucc, b.1.2) = b.1 := Prod.ext hrb rfl
        rw [h1, h2b]
        exact hadj
      exact ⟨ra, hra, ht2, habT.reachable.trans hreach⟩

/-- Graph Lemma C: When the bottom row is `{0, 2}`, `(Fin.last (n + 1), 0)` and
`(Fin.last (n + 1), 2)` are connected in `ones (joinPrefix T {0, 2})` iff `(Fin.last n, 0)` and
`(Fin.last n, 2)` both lie in `T` and are connected in `ones T`. -/
lemma reachable_last_02_iff {n : ℕ} {T : Finset (Fin (n + 1) × Fin 3)}
    (h0 : (Fin.last (n + 1), (0 : Fin 3)) ∈ joinPrefix T {0, 2})
    (h2 : (Fin.last (n + 1), (2 : Fin 3)) ∈ joinPrefix T {0, 2}) :
    (ones (joinPrefix T {0, 2})).Reachable
        ⟨(Fin.last (n + 1), 0), h0⟩ ⟨(Fin.last (n + 1), 2), h2⟩ ↔
      ∃ (ht0 : (Fin.last n, (0 : Fin 3)) ∈ T) (ht2 : (Fin.last n, (2 : Fin 3)) ∈ T),
        (ones T).Reachable ⟨(Fin.last n, 0), ht0⟩ ⟨(Fin.last n, 2), ht2⟩ := by
  constructor
  · intro hr
    obtain ⟨p, hp⟩ := hr.exists_isPath
    cases p with
    | @cons _ b _ hadj w' =>
      have hnodup : (SimpleGraph.Walk.cons hadj w').support.Nodup := hp.support_nodup
      have havoid : (⟨(Fin.last (n + 1), 0), h0⟩ : ((joinPrefix T {0, 2} : Finset _) : Set _)) ∉ w'.support :=
        (List.nodup_cons.mp hnodup).1
      have hadj' : (grid (n + 2)).Adj (Fin.last (n + 1), 0) b.1 := hadj
      rcases grid_adj_last_0_only hadj' with hb1 | hb0
      · exfalso
        have h1in : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) :=
          mem_joinPrefix_last.mp (hb1 ▸ b.2)
        revert h1in; decide
      · have hb_ne : b.1.1 ≠ Fin.last (n + 1) := by
          rw [hb0]; exact Fin.castSucc_ne_last (Fin.last n)
        obtain ⟨rb, hrb, ht2, hreach⟩ := walk_to_last2_avoiding_last0 w' rfl hb_ne havoid
        have hrb_eq : rb = Fin.last n := Fin.castSucc_injective _ (hrb.trans (congrArg Prod.fst hb0))
        have hbc_eq : b.1.2 = 0 := congrArg Prod.snd hb0
        have ht0 : (Fin.last n, (0 : Fin 3)) ∈ T := by
          simpa [hrb_eq, hbc_eq] using mem_T_of_castSucc hrb
        refine ⟨ht0, ht2, ?_⟩
        convert hreach using 1
        exact Subtype.ext (Prod.ext hrb_eq.symm hbc_eq.symm)
  · rintro ⟨ht0, ht2, hreach⟩
    have hlift := reachable_lift (R := ({0, 2} : Finset (Fin 3))) hreach
    have e0 : (ones (joinPrefix T {0, 2})).Adj
        ⟨(Fin.last (n + 1), 0), h0⟩
        ⟨((Fin.last n).castSucc, 0), mem_joinPrefix_castSucc.mpr ht0⟩ :=
      (grid_adj_vert 0).symm
    have e2 : (ones (joinPrefix T {0, 2})).Adj
        ⟨((Fin.last n).castSucc, 2), mem_joinPrefix_castSucc.mpr ht2⟩
        ⟨(Fin.last (n + 1), 2), h2⟩ :=
      grid_adj_vert 2
    exact e0.reachable.trans (hlift.trans e2.reachable)

/-- Key transition lemma: `joinPrefix T R` has state `s₂` iff `R = mask s₂` and `T` has a state
`s₁` with `transBool s₁ s₂ = true`. -/
lemma hasState_joinPrefix_iff {n : ℕ} (T : Finset (Fin (n + 1) × Fin 3)) (R : Finset (Fin 3))
    (s₂ : Fin 8) :
    hasState (joinPrefix T R) s₂ ↔
      R = mask s₂ ∧ ∃ s₁ : Fin 8, hasState T s₁ ∧ transBool s₁ s₂ = true := by
  constructor
  · rintro ⟨hvpS, hRS, hbcS⟩
    have hR : R = mask s₂ := by simpa [botRow_joinPrefix] using hRS
    subst hR
    have hvpT : validPrefix T := by
      refine ⟨?_, ?_⟩
      · rcases hvpS.1 with ⟨c, hc⟩
        exact ⟨c, mem_joinPrefix_castSucc.mp (by simpa using hc)⟩
      · intro u
        rcases hvpS.2 ⟨(u.1.1.castSucc, u.1.2), mem_joinPrefix_castSucc.mpr u.2⟩ with ⟨c_end, hc_end, ⟨w⟩⟩
        obtain ⟨r, hr, c, hcT, _, hreach⟩ :=
          walk_to_last_exits_botRow w (Fin.castSucc_ne_last u.1.1) rfl
        have hru : r = u.1.1 := Fin.castSucc_injective _ hr
        refine ⟨c, hcT, ?_⟩
        convert hreach using 1
        exact Subtype.ext (Prod.ext hru.symm rfl)
    obtain ⟨s₁, hs₁⟩ := exists_state_of_validPrefix hvpT
    refine ⟨rfl, s₁, hs₁, ?_⟩
    by_cases h17 : s₁ = 7
    · subst h17
      have hT02 : botRow T = ({0, 2} : Finset (Fin 3)) := hs₁.2.1
      have hTnc : ¬botConnected T := by simpa using hs₁.2.2
      have ht0 : (Fin.last n, (0 : Fin 3)) ∈ T := mem_botRow.mp (by simp [hT02])
      have ht2 : (Fin.last n, (2 : Fin 3)) ∈ T := mem_botRow.mp (by simp [hT02])
      have h0in : (0 : Fin 3) ∈ mask s₂ := by
        rcases hvpS.2 ⟨((Fin.last n).castSucc, 0), mem_joinPrefix_castSucc.mpr ht0⟩ with ⟨c_end, hc_end, ⟨w⟩⟩
        obtain ⟨r, hr, c, hcT, hcR, hreach⟩ :=
          walk_to_last_exits_botRow w (Fin.castSucc_ne_last _) rfl
        have hreq : r = Fin.last n := Fin.castSucc_injective _ hr
        have hcmem : c ∈ ({0, 2} : Finset (Fin 3)) := hT02 ▸ mem_botRow.mpr hcT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcmem
        rcases hcmem with rfl | rfl
        · exact hcR
        · exfalso
          apply hTnc
          rw [botConnected_iff_02 hT02 ht0 ht2]
          convert hreach using 1
          exact Subtype.ext (Prod.ext hreq.symm rfl)
      have h2in : (2 : Fin 3) ∈ mask s₂ := by
        rcases hvpS.2 ⟨((Fin.last n).castSucc, 2), mem_joinPrefix_castSucc.mpr ht2⟩ with ⟨c_end, hc_end, ⟨w⟩⟩
        obtain ⟨r, hr, c, hcT, hcR, hreach⟩ :=
          walk_to_last_exits_botRow w (Fin.castSucc_ne_last _) rfl
        have hreq : r = Fin.last n := Fin.castSucc_injective _ hr
        have hcmem : c ∈ ({0, 2} : Finset (Fin 3)) := hT02 ▸ mem_botRow.mpr hcT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcmem
        rcases hcmem with rfl | rfl
        · exfalso
          apply hTnc
          rw [botConnected_iff_02 hT02 ht0 ht2]
          have hrev := hreach.symm
          convert hrev using 1
          exact Subtype.ext (Prod.ext hreq.symm rfl)
        · exact hcR
      have hs₂_ne6 : s₂ ≠ 6 := by
        intro h6
        subst h6
        simp only [show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte] at hbcS
        dsimp only [mask] at hbcS
        have h0s : (Fin.last (n + 1), (0 : Fin 3)) ∈ joinPrefix T {0, 2} :=
          mem_joinPrefix_last.mpr (by decide)
        have h2s : (Fin.last (n + 1), (2 : Fin 3)) ∈ joinPrefix T {0, 2} :=
          mem_joinPrefix_last.mpr (by decide)
        have hr02 : (ones (joinPrefix T {0, 2})).Reachable
            ⟨(Fin.last (n + 1), 0), h0s⟩ ⟨(Fin.last (n + 1), 2), h2s⟩ :=
          hbcS 0 2 h0s h2s
        obtain ⟨ht0', ht2', hreachT⟩ := (reachable_last_02_iff h0s h2s).mp hr02
        exact hTnc ((botConnected_iff_02 hT02 ht0' ht2').mpr hreachT)
      fin_cases s₂ <;> dsimp at h0in h2in hs₂_ne6 ⊢ <;>
        simp [mask] at h0in h2in <;> first | decide | exact absurd rfl hs₂_ne6
    · have hTc : botConnected T := by simpa [h17] using hs₁.2.2
      have hne_inter : (mask s₁ ∩ mask s₂).Nonempty := by
        rcases hvpT.1 with ⟨c₀, hc₀⟩
        rcases hvpS.2 ⟨((0 : Fin (n + 1)).castSucc, c₀), mem_joinPrefix_castSucc.mpr hc₀⟩ with
          ⟨c_end, hc_end, ⟨w⟩⟩
        obtain ⟨_, _, c, hcT, hcR, _⟩ :=
          walk_to_last_exits_botRow w (Fin.castSucc_ne_last _) rfl
        exact ⟨c, Finset.mem_inter.mpr ⟨hs₁.2.1 ▸ mem_botRow.mpr hcT, hcR⟩⟩
      by_cases h26 : s₂ = 6
      · subst h26
        simp only [show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte] at hbcS
        dsimp only [mask] at hbcS
        have h0s : (Fin.last (n + 1), (0 : Fin 3)) ∈ joinPrefix T {0, 2} :=
          mem_joinPrefix_last.mpr (by decide)
        have h2s : (Fin.last (n + 1), (2 : Fin 3)) ∈ joinPrefix T {0, 2} :=
          mem_joinPrefix_last.mpr (by decide)
        obtain ⟨ht0, ht2, _⟩ := (reachable_last_02_iff h0s h2s).mp (hbcS 0 2 h0s h2s)
        have m0 : (0 : Fin 3) ∈ mask s₁ := hs₁.2.1 ▸ mem_botRow.mpr ht0
        have m2 : (2 : Fin 3) ∈ mask s₁ := hs₁.2.1 ▸ mem_botRow.mpr ht2
        simp [transBool, h17, m0, m2]
      · by_cases h27 : s₂ = 7
        · subst h27
          simp only [↓reduceIte] at hbcS
          dsimp only [mask] at hbcS
          have h0s : (Fin.last (n + 1), (0 : Fin 3)) ∈ joinPrefix T {0, 2} :=
            mem_joinPrefix_last.mpr (by decide)
          have h2s : (Fin.last (n + 1), (2 : Fin 3)) ∈ joinPrefix T {0, 2} :=
            mem_joinPrefix_last.mpr (by decide)
          have hnotboth : ¬((0 : Fin 3) ∈ mask s₁ ∧ (2 : Fin 3) ∈ mask s₁) := by
            rintro ⟨m0, m2⟩
            have ht0 : (Fin.last n, (0 : Fin 3)) ∈ T := mem_botRow.mp (hs₁.2.1.symm ▸ m0)
            have ht2 : (Fin.last n, (2 : Fin 3)) ∈ T := mem_botRow.mp (hs₁.2.1.symm ▸ m2)
            apply hbcS
            rw [botConnected_iff_02 (botRow_joinPrefix T {0, 2}) h0s h2s]
            exact (reachable_last_02_iff h0s h2s).mpr ⟨ht0, ht2, hTc 0 2 ht0 ht2⟩
          rcases hne_inter with ⟨c, hc⟩
          rw [Finset.mem_inter] at hc
          have hc02 : c = 0 ∨ c = 2 := by
            have := hc.2
            simp [mask] at this
            exact this
          rcases hc02 with rfl | rfl
          · have hm0 : (0 : Fin 3) ∈ mask s₁ := hc.1
            have hm2 : (2 : Fin 3) ∉ mask s₁ := fun h => hnotboth ⟨hm0, h⟩
            simp [transBool, h17, hm0, hm2]
          · have hm2 : (2 : Fin 3) ∈ mask s₁ := hc.1
            have hm0 : (0 : Fin 3) ∉ mask s₁ := fun h => hnotboth ⟨h, hm2⟩
            simp [transBool, h17, hm0, hm2]
        · simp [transBool, h17, h26, h27, hne_inter]
  · rintro ⟨rfl, s₁, hs₁, htr⟩
    have hvpT := hs₁.1
    have hmaskT := hs₁.2.1
    have hbcT := hs₁.2.2
    have hvpS : validPrefix (joinPrefix T (mask s₂)) := by
      refine ⟨?_, ?_⟩
      · rcases hvpT.1 with ⟨c, hc⟩
        exact ⟨c, by simpa using mem_joinPrefix_castSucc.mpr hc⟩
      · rintro ⟨⟨row, col⟩, hu⟩
        refine Fin.lastCases (motive := fun row =>
          ∀ (hu : (row, col) ∈ joinPrefix T (mask s₂)),
            ∃ c, ∃ h : (Fin.last (n + 1), c) ∈ joinPrefix T (mask s₂),
              (ones (joinPrefix T (mask s₂))).Reachable ⟨(row, col), hu⟩ ⟨(Fin.last (n + 1), c), h⟩)
          ?_ (fun r => ?_) row hu
        · intro hu'
          exact ⟨col, hu', Reachable.refl _⟩
        · intro hu'
          have huT : (r, col) ∈ T := mem_joinPrefix_castSucc.mp hu'
          rcases hvpT.2 ⟨(r, col), huT⟩ with ⟨c, hcT, hreachT⟩
          by_cases h17 : s₁ = 7
          · subst h17
            have hmask7 : botRow T = ({0, 2} : Finset (Fin 3)) := hmaskT
            have hc02 : c ∈ ({0, 2} : Finset (Fin 3)) := hmask7 ▸ mem_botRow.mpr hcT
            have hcR : c ∈ mask s₂ := by
              fin_cases s₂ <;> dsimp at htr ⊢ <;> simp [transBool] at htr <;>
                (simp [mask] at hc02 ⊢; tauto)
            have hclast : (Fin.last (n + 1), c) ∈ joinPrefix T (mask s₂) :=
              mem_joinPrefix_last.mpr hcR
            refine ⟨c, hclast, ?_⟩
            have hlift := reachable_lift (R := mask s₂) hreachT
            have hvert : (ones (joinPrefix T (mask s₂))).Adj
                ⟨((Fin.last n).castSucc, c), mem_joinPrefix_castSucc.mpr hcT⟩
                ⟨(Fin.last (n + 1), c), hclast⟩ :=
              grid_adj_vert c
            exact hlift.trans hvert.reachable
          · have hTc : botConnected T := by simpa [h17] using hbcT
            have hne_inter : (mask s₁ ∩ mask s₂).Nonempty := by
              have : ∀ a b : Fin 8, transBool a b = true → (mask a ∩ mask b).Nonempty := by
                decide
              exact this s₁ s₂ htr
            rcases hne_inter with ⟨c', hc'⟩
            rw [Finset.mem_inter] at hc'
            have hc'T : (Fin.last n, c') ∈ T := mem_botRow.mp (hmaskT.symm ▸ hc'.1)
            have hc'last : (Fin.last (n + 1), c') ∈ joinPrefix T (mask s₂) :=
              mem_joinPrefix_last.mpr hc'.2
            refine ⟨c', hc'last, ?_⟩
            have hreachT' : (ones T).Reachable ⟨(r, col), huT⟩ ⟨(Fin.last n, c'), hc'T⟩ :=
              hreachT.trans (hTc c c' hcT hc'T)
            have hlift := reachable_lift (R := mask s₂) hreachT'
            have hvert : (ones (joinPrefix T (mask s₂))).Adj
                ⟨((Fin.last n).castSucc, c'), mem_joinPrefix_castSucc.mpr hc'T⟩
                ⟨(Fin.last (n + 1), c'), hc'last⟩ :=
              grid_adj_vert c'
            exact hlift.trans hvert.reachable
    refine ⟨hvpS, botRow_joinPrefix T (mask s₂), ?_⟩
    by_cases h27 : s₂ = 7
    · subst h27
      simp only [↓reduceIte]
      dsimp only [mask]
      have h0s : (Fin.last (n + 1), (0 : Fin 3)) ∈ joinPrefix T {0, 2} :=
        mem_joinPrefix_last.mpr (by decide)
      have h2s : (Fin.last (n + 1), (2 : Fin 3)) ∈ joinPrefix T {0, 2} :=
        mem_joinPrefix_last.mpr (by decide)
      rw [botConnected_iff_02 (botRow_joinPrefix T {0, 2}) h0s h2s,
        reachable_last_02_iff h0s h2s]
      rintro ⟨ht0, ht2, hreachT⟩
      by_cases h17 : s₁ = 7
      · subst h17
        simp only [↓reduceIte] at hbcT
        exact hbcT ((botConnected_iff_02 hmaskT ht0 ht2).mpr hreachT)
      · have m0 : (0 : Fin 3) ∈ mask s₁ := hmaskT ▸ mem_botRow.mpr ht0
        have m2 : (2 : Fin 3) ∈ mask s₁ := hmaskT ▸ mem_botRow.mpr ht2
        simp [transBool, h17, m0, m2] at htr
    · simp only [h27, ↓reduceIte]
      by_cases h26 : s₂ = 6
      · subst h26
        dsimp only [mask]
        have h17 : s₁ ≠ 7 := by
          intro h; subst h; simp [transBool] at htr
        have hTc : botConnected T := by simpa [h17] using hbcT
        have hm02 : (0 : Fin 3) ∈ mask s₁ ∧ (2 : Fin 3) ∈ mask s₁ := by
          simp [transBool, h17] at htr
          exact htr
        have ht0 : (Fin.last n, (0 : Fin 3)) ∈ T := mem_botRow.mp (hmaskT.symm ▸ hm02.1)
        have ht2 : (Fin.last n, (2 : Fin 3)) ∈ T := mem_botRow.mp (hmaskT.symm ▸ hm02.2)
        have h0s : (Fin.last (n + 1), (0 : Fin 3)) ∈ joinPrefix T {0, 2} :=
          mem_joinPrefix_last.mpr (by decide)
        have h2s : (Fin.last (n + 1), (2 : Fin 3)) ∈ joinPrefix T {0, 2} :=
          mem_joinPrefix_last.mpr (by decide)
        rw [botConnected_iff_02 (botRow_joinPrefix T {0, 2}) h0s h2s,
          reachable_last_02_iff h0s h2s]
        exact ⟨ht0, ht2, hTc 0 2 ht0 ht2⟩
      · apply botConnected_of_ne_02
        rw [botRow_joinPrefix]
        fin_cases s₂ <;> dsimp at h26 h27 ⊢ <;>
          first | decide | exact absurd rfl h26 | exact absurd rfl h27

lemma countState_succ (n : ℕ) (s₂ : Fin 8) :
    (countState (n + 1) s₂ : ℤ) = ((fun s => (countState n s : ℤ)) ᵥ* M) s₂ := by
  classical
  let A : Finset (Finset (Fin (n + 1) × Fin 3)) :=
    Finset.univ.filter fun T => ∃ s₁ : Fin 8, hasState T s₁ ∧ transBool s₁ s₂ = true
  let B : Finset (Finset (Fin (n + 2) × Fin 3)) :=
    Finset.univ.filter fun S => hasState S s₂
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun T _ => joinPrefix T (mask s₂)) ?_ ?_ ?_
    · intro T hT
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact (hasState_joinPrefix_iff T (mask s₂) s₂).mpr ⟨rfl, hT⟩
    · intro T₁ _ T₂ _ heq
      have := congrArg topPart heq
      simpa [topPart_joinPrefix] using this
    · intro S hS
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have hS' : hasState (joinPrefix (topPart S) (botRow S)) s₂ := by
        simpa [joinPrefix_topPart_botRow] using hS
      obtain ⟨hR, hT⟩ := (hasState_joinPrefix_iff (topPart S) (botRow S) s₂).mp hS'
      exact ⟨topPart S, hT, by rw [← hR, joinPrefix_topPart_botRow]⟩
  have hA : A = (Finset.univ.filter fun s₁ : Fin 8 => transBool s₁ s₂ = true).biUnion
      (fun s₁ => Finset.univ.filter fun T => hasState T s₁) := by
    ext T
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    tauto
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter fun s₁ : Fin 8 => transBool s₁ s₂ = true))
      (fun s₁ => Finset.univ.filter fun T : Finset (Fin (n + 1) × Fin 3) => hasState T s₁) := by
    intro s₁ _ s₁' _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (hasState_unique h₁ h₂)
  have hcard : countState (n + 1) s₂ =
      ∑ s₁ ∈ Finset.univ.filter (fun s₁ : Fin 8 => transBool s₁ s₂ = true), countState n s₁ := by
    show B.card = _
    rw [← hbij, hA, Finset.card_biUnion hdisj]
    rfl
  rw [hcard]
  push_cast
  simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]

lemma countState_eq_vecMul_pow (n : ℕ) :
    (fun s => (countState n s : ℤ)) = vInit ᵥ* M ^ n := by
  induction n with
  | zero =>
    ext s
    simp [countState_zero]
  | succ n ih =>
    ext s
    rw [countState_succ, ih, pow_succ, Matrix.vecMul_vecMul]

lemma a_eq_transfer (n : ℕ) (hn : n ≥ 1) :
    (a n : ℤ) = dotProduct (vInit ᵥ* M ^ (n - 1)) fVec := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [a_eq_dotProduct_countState, countState_eq_vecMul_pow]
  simp

end OMA.A163029Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a163029.main := by
  exact OMA.A163029Proof.recurrence_from_matrix
    (fun n => (OMA.S_oeis_a163029.a n : ℤ))
    OMA.A163029Proof.a_eq_transfer
