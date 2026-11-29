import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2
import Mathlib

namespace OMAProof62560
open scoped Classical

lemma descF (m : ℕ) : m ^ 5 ≤ m.descFactorial 5 + 10 * m ^ 4 := by
  rcases Nat.lt_or_ge m 4 with h | h
  · interval_cases m <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show k + 4 - 4 = k by omega, show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 2 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega,
      show k + 4 - 0 = k + 4 by omega]
    ring_nf
    nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4)]

theorem main : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2.H1 := by
  intro τ hτ
  refine ⟨τ ^ 5 / 2, by positivity, ⌈20 / τ ^ 5⌉₊ + 1, ?_⟩
  intro A E _ _ G hN hE hG
  set n := Fintype.card A with hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left 1 _) hN)
  have hnpos : (0 : ℝ) < n := by linarith
  have hτ5 : 0 < τ ^ 5 := by positivity
  have hn20 : 20 ≤ τ ^ 5 * n := by
    have h1 : 20 / τ ^ 5 ≤ (⌈20 / τ ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈20 / τ ^ 5⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
    push_cast at h2
    have h3 : 20 / τ ^ 5 ≤ (n : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left h3 hτ5.le
    rwa [mul_div_cancel₀ _ hτ5.ne'] at this
  set Nb : E → Finset A := fun e => Finset.univ.filter (fun a => (a, e) ∈ G) with hNb
  set c : (Fin 5 → A) → ℕ := fun f => (Finset.univ.filter (fun e => ∀ i, (f i, e) ∈ G)).card
    with hc
  -- (1) degrees sum
  have h1 : G.card ≤ ∑ e, (Nb e).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum (fun e _ => ?_)
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have : (a.1, e) = a := Prod.ext rfl ha'.2.symm
      rw [this]; exact ha'.1
    · intro a ha b hb hab
      exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  -- (2) fifth powers count 5-tuples
  have h2 : ∑ e, (Nb e).card ^ 5 = ∑ f, c f := by
    have hh : ∀ e, (Nb e).card ^ 5 =
        (Finset.univ.filter (fun f : Fin 5 → A => ∀ i, (f i, e) ∈ G)).card := by
      intro e
      rw [← Fintype.card_piFinset_const]
      congr 1
      ext f
      simp [Fintype.mem_piFinset, hNb]
    simp only [hh, hc, Finset.card_filter]
    exact Finset.sum_comm
  -- (3) power mean
  have h3 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset E))
    (f := fun e => ((Nb e).card : ℝ)) (fun _ _ => by positivity) 4
  have hEn : ((Finset.univ : Finset E).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Finset.card_univ]; exact_mod_cast hE
  have hsum1 : τ * (n : ℝ) ^ 3 ≤ ∑ e, ((Nb e).card : ℝ) := by
    have : (G.card : ℝ) ≤ ((∑ e, (Nb e).card : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  have hS5 : τ ^ 5 * (n : ℝ) ^ 7 ≤ ((∑ f, c f : ℕ) : ℝ) := by
    rw [← h2]; push_cast
    have hP0 : 0 ≤ ∑ e, ((Nb e).card : ℝ) ^ 5 := Finset.sum_nonneg (fun _ _ => by positivity)
    have hA : (τ * (n : ℝ) ^ 3) ^ 5 ≤ (∑ e, ((Nb e).card : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hsum1 5
    have hB : ((Finset.univ : Finset E).card : ℝ) ^ 4 ≤ ((n : ℝ) ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hEn 4
    have hC : (τ * (n : ℝ) ^ 3) ^ 5 ≤ ((n : ℝ) ^ 2) ^ 4 * ∑ e, ((Nb e).card : ℝ) ^ 5 :=
      hA.trans (h3.trans (mul_le_mul_of_nonneg_right hB hP0))
    have hD : ((n : ℝ) ^ 8) * (τ ^ 5 * (n : ℝ) ^ 7) ≤ ((n : ℝ) ^ 8) * ∑ e, ((Nb e).card : ℝ) ^ 5 := by
      have e1 : (τ * (n : ℝ) ^ 3) ^ 5 = (n : ℝ) ^ 8 * (τ ^ 5 * (n : ℝ) ^ 7) := by ring
      have e2 : ((n : ℝ) ^ 2) ^ 4 = (n : ℝ) ^ 8 := by ring
      rw [e1, e2] at hC; exact hC
    exact le_of_mul_le_mul_left hD (by positivity)
  -- (4) split injective tuples
  set I := (Finset.univ : Finset (Fin 5 → A)).filter (fun f => Function.Injective f) with hI
  set J := (Finset.univ : Finset (Fin 5 → A)).filter (fun f => ¬ Function.Injective f) with hJ
  have hsplit : ∑ f, c f = ∑ f ∈ I, c f + ∑ f ∈ J, c f :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hIcard : I.card = n.descFactorial 5 := by
    rw [hI, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin]
  have hIJ : I.card + J.card = n ^ 5 := by
    rw [hI, hJ, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have hJcard : J.card ≤ 10 * n ^ 4 := by
    have := descF n; omega
  have hcE : ∀ f, c f ≤ n ^ 2 := fun f => (Finset.card_filter_le _ _).trans
    (by rw [Finset.card_univ]; exact hE)
  have hJsum : ∑ f ∈ J, c f ≤ 10 * n ^ 6 := by
    calc ∑ f ∈ J, c f ≤ J.card * n ^ 2 := by
          simpa using Finset.sum_le_card_nsmul J c (n ^ 2) (fun f _ => hcE f)
      _ ≤ 10 * n ^ 4 * n ^ 2 := Nat.mul_le_mul_right _ hJcard
      _ = 10 * n ^ 6 := by ring
  have hIsum : τ ^ 5 * (n : ℝ) ^ 7 / 2 ≤ ∑ f ∈ I, (c f : ℝ) := by
    have hJr : ((∑ f ∈ J, c f : ℕ) : ℝ) ≤ 10 * (n : ℝ) ^ 6 := by exact_mod_cast hJsum
    rw [hsplit] at hS5
    push_cast at hS5 hJr
    have : 10 * (n : ℝ) ^ 6 ≤ τ ^ 5 * (n : ℝ) ^ 7 / 2 := by
      have := mul_le_mul_of_nonneg_left hn20 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 6 / 2)
      nlinarith
    linarith
  have hIle : (I.card : ℝ) ≤ (n : ℝ) ^ 5 := by
    have : I.card ≤ n ^ 5 := by omega
    exact_mod_cast this
  have hIne : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.sum_empty] at hIsum
    have : 0 < τ ^ 5 * (n : ℝ) ^ 7 / 2 := by positivity
    linarith
  have hcmp : ∑ f ∈ I, (τ ^ 5 / 2 * (n : ℝ) ^ 2) ≤ ∑ f ∈ I, (c f : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (I.card : ℝ) * (τ ^ 5 / 2 * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ 5 * (τ ^ 5 / 2 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hIle (by positivity)
    nlinarith
  obtain ⟨f, hfI, hf⟩ := Finset.exists_le_of_sum_le hIne hcmp
  have hfinj : Function.Injective f := (Finset.mem_filter.mp hfI).2
  refine ⟨Finset.univ.image f, ?_, Finset.univ.filter (fun e => ∀ i, (f i, e) ∈ G), hf, ?_⟩
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  · intro a ha e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp he).2 i

end OMAProof62560

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2.H1 := OMAProof62560.main
