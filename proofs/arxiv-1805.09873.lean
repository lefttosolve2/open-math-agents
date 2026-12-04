import OMAStatements.S_arxiv_1805_09873
import Mathlib

open OMA.S_arxiv_1805_09873 in
theorem OMA.a1805_proj {n : ℕ} (K : Set (Sample n)) (hc : IsClosed K) (hcv : Convex ℝ K)
    (hne : K.Nonempty) (y : Sample n) : ∃! r, bestFit y K r := by
  haveI : Nonempty K := hne.to_subtype
  have hbdd : BddBelow (Set.range fun w : K => ‖y - (w : Sample n)‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have key : ∀ r, bestFit y K r ↔ r ∈ K ∧ ‖y - r‖ = ⨅ w : K, ‖y - (w : Sample n)‖ := by
    intro r
    constructor
    · rintro ⟨hr, h⟩
      refine ⟨hr, le_antisymm ?_ (ciInf_le hbdd ⟨r, hr⟩)⟩
      refine le_ciInf fun w => ?_
      have := h w w.2
      nlinarith [norm_nonneg (y - r), norm_nonneg (y - (w : Sample n))]
    · rintro ⟨hr, h⟩
      refine ⟨hr, fun s hs => ?_⟩
      have h1 : ‖y - r‖ ≤ ‖y - s‖ := h ▸ ciInf_le hbdd ⟨s, hs⟩
      have h2 := norm_nonneg (y - r)
      have : ‖y - r‖ ^ 2 ≤ ‖y - s‖ ^ 2 := by nlinarith
      linarith
  obtain ⟨v, hv, hvn⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hcv y
  refine ⟨v, (key v).2 ⟨hv, hvn⟩, ?_⟩
  intro w hw
  obtain ⟨hw, hwn⟩ := (key w).1 hw
  have i1 := (norm_eq_iInf_iff_real_inner_le_zero hcv hv).1 hvn w hw
  have i2 := (norm_eq_iInf_iff_real_inner_le_zero hcv hw).1 hwn v hv
  have : inner ℝ (w - v) (w - v) ≤ (0 : ℝ) := by
    have e : w - v = (y - v) - (y - w) := by abel
    have e2 : v - w = -(w - v) := by abel
    rw [e2, inner_neg_right] at i2
    calc inner ℝ (w - v) (w - v) = inner ℝ (y - v) (w - v) - inner ℝ (y - w) (w - v) := by
          rw [← inner_sub_left]; congr 1
      _ ≤ 0 := by linarith
  have h0 : w - v = 0 := by
    have := real_inner_self_nonneg (x := w - v)
    exact inner_self_eq_zero.1 (le_antisymm ‹_› this)
  exact sub_eq_zero.1 h0

open OMA.S_arxiv_1805_09873 in
theorem OMA.a1805_closed {n : ℕ} (x : Fin n → ℝ) : IsClosed (concaveValues x) := by
  have : concaveValues x = ⋂ i, ⋂ j, ⋂ k, {r : Sample n | i < j → j < k →
      (r j - r i) * (x k - x j) ≥ (r k - r j) * (x j - x i)} := by
    ext r; simp [concaveValues]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k => ?_
  by_cases hij : i < j
  · by_cases hjk : j < k
    · simp only [hij, hjk, forall_const]
      exact isClosed_le (by fun_prop) (by fun_prop)
    · simp [hjk]
  · simp [hij]

open OMA.S_arxiv_1805_09873 in
theorem OMA.a1805_convex {n : ℕ} (x : Fin n → ℝ) : Convex ℝ (concaveValues x) := by
  intro r hr s hs a b ha hb hab i j k hij hjk
  have h1 := hr i j k hij hjk
  have h2 := hs i j k hij hjk
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

open OMA.S_arxiv_1805_09873 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09873.main := by
  refine ⟨fun n x _ y => OMA.a1805_proj _ (OMA.a1805_closed x) (OMA.a1805_convex x)
    ⟨0, by intro i j k _ _; simp⟩ y, fun n x _ y k0 => OMA.a1805_proj _ ?_ ?_ ?_ y⟩
  · exact (OMA.a1805_closed x).inter (isClosed_eq (by fun_prop) continuous_const)
  · refine (OMA.a1805_convex x).inter ?_
    intro r hr s hs a b _ _ _
    simp only [Set.mem_setOf_eq] at hr hs ⊢
    simp [PiLp.add_apply, PiLp.smul_apply, hr, hs]
  · exact ⟨0, fun i j k _ _ => by simp, by simp⟩
