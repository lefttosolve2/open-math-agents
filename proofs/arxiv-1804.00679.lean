import OMAStatements.S_arxiv_1804_00679
-- Problem: The line classes on the degree one del Pezzo surface (arXiv:1804.00679, Section 2)
-- Upstream: lefttosolve statements/arxiv-1804.00679.lean (declaration OMA.S_arxiv_1804_00679.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
-- The list of line classes is classical (the 240 (-1)-curves on the blowup of the plane at 8
-- points; e.g. Manin, "Cubic Forms", Ch. IV, and Choi-van Garrel-Katz-Takahashi, arXiv:1804.00679).
-- Proof: Cauchy-Schwarz bounds -1 ≤ d ≤ 7, and Cauchy-Schwarz on the other seven coordinates gives
-- 7(aᵢ-3)(aᵢ+1) ≤ -(2d-3aᵢ-3)², so aᵢ ∈ [-1, 3]; the counts of each value then satisfy a linear system which `omega` solves for each
-- d, and equal value counts give the permutation via `Equiv.ofFiberEquiv`.

namespace OMA.P_arxiv_1804_00679

open Finset

/-- The window of possible coefficient values. -/
def S : Finset ℤ := {-1, 0, 1, 2, 3}

/-- Number of coordinates of `a` equal to `v`. -/
def cnt (a : Fin 8 → ℤ) (v : ℤ) : ℕ := #{i | a i = v}

lemma sum_eq_cnt (a : Fin 8 → ℤ) (ha : ∀ i, a i ∈ S) (F : ℤ → ℤ) :
    ∑ i, F (a i) = ∑ v ∈ S, (cnt a v : ℤ) * F v := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := S) (g := a) (fun i _ => ha i)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_congr rfl (g := fun _ => F v) (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
  simp [cnt, Finset.sum_const]

lemma sum_S (F : ℤ → ℤ) : ∑ v ∈ S, F v = F (-1) + F 0 + F 1 + F 2 + F 3 := by
  simp [S]
  ring

lemma cnt_eq_zero (a : Fin 8 → ℤ) (ha : ∀ i, a i ∈ S) (v : ℤ) (hv : v ∉ S) : cnt a v = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact hv (hi ▸ ha i)

lemma perm_of (f g : Fin 8 → ℤ) (hf : ∀ i, f i ∈ S) (hg : ∀ i, g i ∈ S)
    (h : cnt f (-1) = cnt g (-1) ∧
      cnt f 0 = cnt g 0 ∧
      cnt f 1 = cnt g 1 ∧
      cnt f 2 = cnt g 2 ∧
      cnt f 3 = cnt g 3) :
    ∃ σ : Equiv.Perm (Fin 8), f ∘ σ = g := by
  have hc : ∀ v, cnt f v = cnt g v := by
    intro v
    by_cases hv : v ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl <;> omega
    · rw [cnt_eq_zero f hf v hv, cnt_eq_zero g hg v hv]
  have e : ∀ c, {i // g i = c} ≃ {i // f i = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact (hc c).symm)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => Equiv.ofFiberEquiv_map e i⟩

lemma cnts0 : cnt ![-1, 0, 0, 0, 0, 0, 0, 0] (-1) = 1 ∧ cnt ![-1, 0, 0, 0, 0, 0, 0, 0] 0 = 7 ∧ cnt ![-1, 0, 0, 0, 0, 0, 0, 0] 1 = 0 ∧ cnt ![-1, 0, 0, 0, 0, 0, 0, 0] 2 = 0 ∧ cnt ![-1, 0, 0, 0, 0, 0, 0, 0] 3 = 0 := by decide

lemma cnts1 : cnt ![0, 0, 0, 0, 0, 0, 1, 1] (-1) = 0 ∧ cnt ![0, 0, 0, 0, 0, 0, 1, 1] 0 = 6 ∧ cnt ![0, 0, 0, 0, 0, 0, 1, 1] 1 = 2 ∧ cnt ![0, 0, 0, 0, 0, 0, 1, 1] 2 = 0 ∧ cnt ![0, 0, 0, 0, 0, 0, 1, 1] 3 = 0 := by decide

lemma cnts2 : cnt ![0, 0, 0, 1, 1, 1, 1, 1] (-1) = 0 ∧ cnt ![0, 0, 0, 1, 1, 1, 1, 1] 0 = 3 ∧ cnt ![0, 0, 0, 1, 1, 1, 1, 1] 1 = 5 ∧ cnt ![0, 0, 0, 1, 1, 1, 1, 1] 2 = 0 ∧ cnt ![0, 0, 0, 1, 1, 1, 1, 1] 3 = 0 := by decide

lemma cnts3 : cnt ![0, 1, 1, 1, 1, 1, 1, 2] (-1) = 0 ∧ cnt ![0, 1, 1, 1, 1, 1, 1, 2] 0 = 1 ∧ cnt ![0, 1, 1, 1, 1, 1, 1, 2] 1 = 6 ∧ cnt ![0, 1, 1, 1, 1, 1, 1, 2] 2 = 1 ∧ cnt ![0, 1, 1, 1, 1, 1, 1, 2] 3 = 0 := by decide

lemma cnts4 : cnt ![1, 1, 1, 1, 1, 2, 2, 2] (-1) = 0 ∧ cnt ![1, 1, 1, 1, 1, 2, 2, 2] 0 = 0 ∧ cnt ![1, 1, 1, 1, 1, 2, 2, 2] 1 = 5 ∧ cnt ![1, 1, 1, 1, 1, 2, 2, 2] 2 = 3 ∧ cnt ![1, 1, 1, 1, 1, 2, 2, 2] 3 = 0 := by decide

lemma cnts5 : cnt ![1, 1, 2, 2, 2, 2, 2, 2] (-1) = 0 ∧ cnt ![1, 1, 2, 2, 2, 2, 2, 2] 0 = 0 ∧ cnt ![1, 1, 2, 2, 2, 2, 2, 2] 1 = 2 ∧ cnt ![1, 1, 2, 2, 2, 2, 2, 2] 2 = 6 ∧ cnt ![1, 1, 2, 2, 2, 2, 2, 2] 3 = 0 := by decide

lemma cnts6 : cnt ![2, 2, 2, 2, 2, 2, 2, 3] (-1) = 0 ∧ cnt ![2, 2, 2, 2, 2, 2, 2, 3] 0 = 0 ∧ cnt ![2, 2, 2, 2, 2, 2, 2, 3] 1 = 0 ∧ cnt ![2, 2, 2, 2, 2, 2, 2, 3] 2 = 7 ∧ cnt ![2, 2, 2, 2, 2, 2, 2, 3] 3 = 1 := by decide

set_option maxHeartbeats 1000000 in
theorem fwd (d : ℤ) (a : Fin 8 → ℤ) (h1 : d ^ 2 - ∑ i, a i ^ 2 = -1) (h2 : 3 * d - ∑ i, a i = 1) :
    ∃ σ : Equiv.Perm (Fin 8),
        (d = 0 ∧ a ∘ σ = ![-1, 0, 0, 0, 0, 0, 0, 0]) ∨
        (d = 1 ∧ a ∘ σ = ![0, 0, 0, 0, 0, 0, 1, 1]) ∨
        (d = 2 ∧ a ∘ σ = ![0, 0, 0, 1, 1, 1, 1, 1]) ∨
        (d = 3 ∧ a ∘ σ = ![0, 1, 1, 1, 1, 1, 1, 2]) ∨
        (d = 4 ∧ a ∘ σ = ![1, 1, 1, 1, 1, 2, 2, 2]) ∨
        (d = 5 ∧ a ∘ σ = ![1, 1, 2, 2, 2, 2, 2, 2]) ∨
        (d = 6 ∧ a ∘ σ = ![2, 2, 2, 2, 2, 2, 2, 3]) := by
  have hs : ∑ i, a i = 3 * d - 1 := by linarith
  have hq : ∑ i, a i ^ 2 = d ^ 2 + 1 := by linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 8))) (f := a)
  rw [hs, hq] at hcs
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  push_cast at hcs
  have hd1 : -1 ≤ d := by nlinarith
  have hd2 : d ≤ 7 := by nlinarith
  have hloc : ∀ i, (3 * d - 1 - a i) ^ 2 ≤ 7 * (d ^ 2 + 1 - a i ^ 2) := by
    intro i
    have h := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := a)
    rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin] at h
    have e1 := Finset.add_sum_erase univ a (mem_univ i)
    have e2 := Finset.add_sum_erase univ (fun j => a j ^ 2) (mem_univ i)
    have e1' : ∑ j ∈ univ.erase i, a j = 3 * d - 1 - a i := by linarith
    have e2' : ∑ j ∈ univ.erase i, a j ^ 2 = d ^ 2 + 1 - a i ^ 2 := by linarith
    rw [e1', e2'] at h
    norm_num at h
    linarith
  have ha : ∀ i, a i ∈ S := by
    intro i
    have k := hloc i
    have k1 : (a i - 3) * (a i + 1) ≤ 0 := by nlinarith [sq_nonneg (2 * d - 3 * a i - 3)]
    have k3 : -1 ≤ a i := by nlinarith
    have k4 : a i ≤ 3 := by nlinarith
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    omega
  have E0 : ∑ i, (fun _ => (1 : ℤ)) (a i) = _ := sum_eq_cnt a ha (fun _ => 1)
  have E1 : ∑ i, (fun x => x) (a i) = _ := sum_eq_cnt a ha (fun x => x)
  have E2 : ∑ i, (fun x => x ^ 2) (a i) = _ := sum_eq_cnt a ha (fun x => x ^ 2)
  rw [sum_S] at E0 E1 E2
  simp only [hs, hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at E0 E1 E2
  norm_num at E0 E1 E2
  have hB : 2 * (cnt a (-1) : ℤ) + 2 * cnt a 2 + 6 * cnt a 3 = (d - 1) * (d - 2) := by linarith
  have hC : 2 * (cnt a (-1) : ℤ) + cnt a 0 - cnt a 2 - 2 * cnt a 3 = 9 - 3 * d := by linarith
  clear h1 h2 hcs hloc
  generalize hm1 : cnt a (-1) = m1 at E0 E1 E2 hB hC
  generalize hm3 : cnt a 3 = m3 at E0 E1 E2 hB hC
  interval_cases d
  · omega
  · obtain ⟨σ, hσ⟩ := perm_of a ![-1, 0, 0, 0, 0, 0, 0, 0] ha (by decide) (by
      have := cnts0
      have : m1 ≤ 1 := by omega
      have : m3 ≤ 0 := by omega
      interval_cases m1 <;> interval_cases m3 <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    exact ⟨σ, Or.inl ⟨rfl, hσ⟩⟩
  · obtain ⟨σ, hσ⟩ := perm_of a ![0, 0, 0, 0, 0, 0, 1, 1] ha (by decide) (by
      have := cnts1
      have : m1 ≤ 0 := by omega
      have : m3 ≤ 0 := by omega
      interval_cases m1 <;> interval_cases m3 <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    exact ⟨σ, Or.inr (Or.inl ⟨rfl, hσ⟩)⟩
  · obtain ⟨σ, hσ⟩ := perm_of a ![0, 0, 0, 1, 1, 1, 1, 1] ha (by decide) (by
      have := cnts2
      have : m1 ≤ 0 := by omega
      have : m3 ≤ 0 := by omega
      interval_cases m1 <;> interval_cases m3 <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    exact ⟨σ, Or.inr (Or.inr (Or.inl ⟨rfl, hσ⟩))⟩
  · obtain ⟨σ, hσ⟩ := perm_of a ![0, 1, 1, 1, 1, 1, 1, 2] ha (by decide) (by
      have := cnts3
      have : m1 ≤ 1 := by omega
      have : m3 ≤ 0 := by omega
      interval_cases m1 <;> interval_cases m3 <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hσ⟩)))⟩
  · obtain ⟨σ, hσ⟩ := perm_of a ![1, 1, 1, 1, 1, 2, 2, 2] ha (by decide) (by
      have := cnts4
      have : m1 ≤ 3 := by omega
      have : m3 ≤ 1 := by omega
      interval_cases m1 <;> interval_cases m3 <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hσ⟩))))⟩
  · obtain ⟨σ, hσ⟩ := perm_of a ![1, 1, 2, 2, 2, 2, 2, 2] ha (by decide) (by
      have := cnts5
      have : m1 ≤ 6 := by omega
      have : m3 ≤ 2 := by omega
      interval_cases m1 <;> interval_cases m3 <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hσ⟩)))))⟩
  · obtain ⟨σ, hσ⟩ := perm_of a ![2, 2, 2, 2, 2, 2, 2, 3] ha (by decide) (by
      have := cnts6
      have : m1 ≤ 8 := by omega
      have : m3 ≤ 3 := by omega
      interval_cases m1 <;> interval_cases m3 <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, hσ⟩))))))⟩
  · omega

theorem bwd (d : ℤ) (a : Fin 8 → ℤ) :
    (∃ σ : Equiv.Perm (Fin 8),
        (d = 0 ∧ a ∘ σ = ![-1, 0, 0, 0, 0, 0, 0, 0]) ∨
        (d = 1 ∧ a ∘ σ = ![0, 0, 0, 0, 0, 0, 1, 1]) ∨
        (d = 2 ∧ a ∘ σ = ![0, 0, 0, 1, 1, 1, 1, 1]) ∨
        (d = 3 ∧ a ∘ σ = ![0, 1, 1, 1, 1, 1, 1, 2]) ∨
        (d = 4 ∧ a ∘ σ = ![1, 1, 1, 1, 1, 2, 2, 2]) ∨
        (d = 5 ∧ a ∘ σ = ![1, 1, 2, 2, 2, 2, 2, 2]) ∨
        (d = 6 ∧ a ∘ σ = ![2, 2, 2, 2, 2, 2, 2, 3])) →
      d ^ 2 - ∑ i, a i ^ 2 = -1 ∧ 3 * d - ∑ i, a i = 1 := by
  rintro ⟨σ, h⟩
  have k1 : ∑ i, a i = ∑ i, (a ∘ σ) i := (Equiv.sum_comp σ a).symm
  have k2 : ∑ i, a i ^ 2 = ∑ i, (a ∘ σ) i ^ 2 := (Equiv.sum_comp σ (fun i => a i ^ 2)).symm
  rw [k1, k2]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    · rw [h]; decide

end OMA.P_arxiv_1804_00679

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_00679.main := fun d a =>
  ⟨fun h => OMA.P_arxiv_1804_00679.fwd d a h.1 h.2, OMA.P_arxiv_1804_00679.bwd d a⟩
