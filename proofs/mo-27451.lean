import OMAStatements.S_mo_27451
import Mathlib

-- Problem: mo-27451
-- Upstream: https://mathoverflow.net/questions/27451
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux27451

open OMA.S_mo_27451

lemma total_mul {n : ℕ} (pool : Finset (Fin n)) (a : ℝ) (x : Fin n → ℝ) :
    total pool (fun p => a * x p) = a * total pool x := by
  unfold total
  rw [Finset.mul_sum]

lemma fwd {n m : ℕ} (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
    (j : Fin n) (c : ℝ) (s : Ordering) (x y : Fin n → ℝ)
    (hF : Fits P r x y) (hy : 0 < y j) (hrel : Relation s (x j / y j) c) :
    LinearTest P r j c s := by
  obtain ⟨hI, hT⟩ := hF
  have hS : 0 ≤ ∑ i, 1 / total (P i) y :=
    Finset.sum_nonneg (fun i _ => by have := (hT i).1; positivity)
  have hd : 0 ≤ 1 / |x j - c * y j| := by positivity
  have hyj : 0 ≤ 1 / y j := by positivity
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 1 + 1 / y j + ∑ i, 1 / total (P i) y + 1 / |x j - c * y j| :=
    ⟨_, rfl⟩
  have hL : 0 < L := by linarith
  have hLd : ∀ d : ℝ, d = x j - c * y j → d ≠ 0 → 1 ≤ L * |d| := by
    intro d hdd hd0
    have hpos : 0 < |d| := abs_pos.mpr hd0
    have h1 : 1 / |d| ≤ L := by rw [hdd]; linarith
    have h2 : 1 / |d| * |d| = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le]
  refine ⟨fun p => L * x p, fun p => L * y p, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨mul_nonneg hL.le (hI p).1.1, mul_nonneg hL.le (hI p).2.1⟩
  · have h1 : 1 / y j ≤ L := by linarith
    have h2 : 1 / y j * y j = 1 := by field_simp
    show 1 ≤ L * y j
    nlinarith [mul_le_mul_of_nonneg_right h1 hy.le]
  · intro i
    rw [total_mul, total_mul]
    obtain ⟨hpos, hratio⟩ := hT i
    have hle : 1 / total (P i) y ≤ ∑ i, 1 / total (P i) y :=
      Finset.single_le_sum (f := fun i => 1 / total (P i) y)
        (fun i _ => by have := (hT i).1; positivity) (Finset.mem_univ i)
    have h1 : 1 / total (P i) y ≤ L := by linarith
    have h2 : 1 / total (P i) y * total (P i) y = 1 := by field_simp
    have h3 : total (P i) x = r i * total (P i) y := by
      rw [div_eq_iff hpos.ne'] at hratio; exact hratio
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le], ?_⟩
    rw [h3]; ring
  · have heq : L * x j - c * (L * y j) = L * (x j - c * y j) := by ring
    show UnitTest s (L * x j - c * (L * y j))
    rw [heq]
    cases s with
    | lt =>
      have h : x j / y j < c := hrel
      rw [div_lt_iff₀ hy] at h
      have hneg : x j - c * y j < 0 := by linarith
      have := hLd _ rfl hneg.ne
      rw [abs_of_neg hneg] at this
      show L * (x j - c * y j) ≤ -1
      linarith
    | eq =>
      have h : x j / y j = c := hrel
      rw [div_eq_iff hy.ne'] at h
      show L * (x j - c * y j) = 0
      rw [h]; ring
    | gt =>
      have h : c < x j / y j := hrel
      rw [lt_div_iff₀ hy] at h
      have hpos : 0 < x j - c * y j := by linarith
      have := hLd _ rfl hpos.ne'
      rw [abs_of_pos hpos] at this
      show 1 ≤ L * (x j - c * y j)
      linarith

lemma bwd {n m : ℕ} (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
    (j : Fin n) (c : ℝ) (s : Ordering) (h : LinearTest P r j c s) :
    ∃ x y, Fits P r x y ∧ 0 < y j ∧ Relation s (x j / y j) c := by
  obtain ⟨X, Y, hnn, hYj, hT, hU⟩ := h
  have hS : 0 ≤ ∑ p, (X p + Y p) :=
    Finset.sum_nonneg (fun p _ => add_nonneg (hnn p).1 (hnn p).2)
  have hle : ∀ p, X p + Y p ≤ ∑ p, (X p + Y p) := fun p =>
    Finset.single_le_sum (f := fun p => X p + Y p)
      (fun p _ => add_nonneg (hnn p).1 (hnn p).2) (Finset.mem_univ p)
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = 1 / (1 + ∑ p, (X p + Y p)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; positivity
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ ∑ p, (X p + Y p) → μ * t ∈ Set.Icc (0:ℝ) 1 := by
    intro t ht0 ht
    refine ⟨mul_nonneg hμ.le ht0, ?_⟩
    rw [hμdef, one_div_mul_eq_div, div_le_one (by linarith)]
    linarith
  have hYjpos : 0 < Y j := by linarith
  refine ⟨fun p => μ * X p, fun p => μ * Y p, ⟨?_, ?_⟩, mul_pos hμ hYjpos, ?_⟩
  · intro p
    exact ⟨key _ (hnn p).1 (by linarith [hle p, (hnn p).2]),
      key _ (hnn p).2 (by linarith [hle p, (hnn p).1])⟩
  · intro i
    rw [total_mul, total_mul]
    obtain ⟨h1, h2⟩ := hT i
    have hpos : 0 < total (P i) Y := by linarith
    refine ⟨mul_pos hμ hpos, ?_⟩
    rw [h2]
    field_simp
  · show Relation s (μ * X j / (μ * Y j)) c
    rw [mul_div_mul_left _ _ hμ.ne']
    cases s with
    | lt =>
      have h : X j - c * Y j ≤ -1 := hU
      show X j / Y j < c
      rw [div_lt_iff₀ hYjpos]; linarith
    | eq =>
      have h : X j - c * Y j = 0 := hU
      show X j / Y j = c
      rw [div_eq_iff hYjpos.ne']; linarith
    | gt =>
      have h : 1 ≤ X j - c * Y j := hU
      show c < X j / Y j
      rw [lt_div_iff₀ hYjpos]; linarith

end OMA.Aux27451

theorem OMA.solution : type_of% @OMA.S_mo_27451.main := by
  intro n m P r j c
  have h1 : ∀ s, (∃ x y, OMA.S_mo_27451.Fits P r x y ∧ 0 < y j ∧
      OMA.S_mo_27451.Relation s (x j / y j) c) ↔ OMA.S_mo_27451.LinearTest P r j c s := by
    intro s
    constructor
    · rintro ⟨x, y, hF, hy, hrel⟩
      exact OMA.Aux27451.fwd P r j c s x y hF hy hrel
    · exact OMA.Aux27451.bwd P r j c s
  refine ⟨h1, ?_⟩
  constructor
  · rintro ⟨⟨x, y, hF, hy⟩, hall⟩
    refine ⟨(h1 .eq).1 ⟨x, y, hF, hy, hall x y hF hy⟩, ?_, ?_⟩
    · intro h
      obtain ⟨x', y', hF', hy', hr⟩ := (h1 .lt).2 h
      have h2 := hall x' y' hF' hy'
      have h3 : x' j / y' j < c := hr
      linarith
    · intro h
      obtain ⟨x', y', hF', hy', hr⟩ := (h1 .gt).2 h
      have h2 := hall x' y' hF' hy'
      have h3 : c < x' j / y' j := hr
      linarith
  · rintro ⟨he, hl, hg⟩
    obtain ⟨x, y, hF, hy, _⟩ := (h1 .eq).2 he
    refine ⟨⟨x, y, hF, hy⟩, ?_⟩
    intro x' y' hF' hy'
    rcases lt_trichotomy (x' j / y' j) c with h | h | h
    · exact absurd ((h1 .lt).1 ⟨x', y', hF', hy', h⟩) hl
    · exact h
    · exact absurd ((h1 .gt).1 ⟨x', y', hF', hy', h⟩) hg
