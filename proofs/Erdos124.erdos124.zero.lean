import FormalConjectures.ErdosProblems.«124»

open Finset

namespace OMA

theorem brown {α : Type*} [DecidableEq α] (w : α → ℕ) (s : Finset α) :
    (∀ a ∈ s, w a ≤ ∑ b ∈ s.filter (fun b => w b < w a), w b + 1) →
      ∀ n ≤ ∑ b ∈ s, w b, ∃ t ⊆ s, ∑ b ∈ t, w b = n := by
  induction s using induction_on_max_value w with
  | empty => simp
  | insert a s ha hmax ih =>
    intro h n hn
    replace ih := ih fun x hx => by
      simpa [filter_insert, (hmax x hx).not_gt] using h x (mem_insert_of_mem hx)
    have ha' := h a (mem_insert_self a s)
    rw [filter_insert, if_neg (lt_irrefl _)] at ha'
    have hle : ∑ b ∈ s.filter (fun b => w b < w a), w b ≤ ∑ b ∈ s, w b :=
      sum_le_sum_of_subset (filter_subset _ _)
    rw [sum_insert ha] at hn
    by_cases hns : n ≤ ∑ b ∈ s, w b
    · obtain ⟨t, hts, rfl⟩ := ih n hns
      exact ⟨t, hts.trans (subset_insert _ _), rfl⟩
    · obtain ⟨t, hts, ht⟩ := ih (n - w a) (by omega)
      exact ⟨insert a t, insert_subset_insert _ hts, by rw [sum_insert (ha <| hts ·), ht]; omega⟩

theorem geo (e x X : ℕ) (he : 3 ≤ e) (hx : x < X) :
    (x - 1 : ℚ) * (e - 1 : ℚ)⁻¹ ≤ ∑ j ∈ (range X).filter (fun j => e ^ j < X ∧ e ^ j < x), (e : ℚ) ^ j := by
  have h : 1 < e := by omega
  have : (range X).filter (fun j => e ^ j < X ∧ e ^ j < x) = range (Nat.clog e x) := by
    ext j
    simp only [mem_filter, mem_range, Nat.lt_clog_iff_pow_lt h]
    have : j < e ^ j := Nat.lt_pow_self h
    omega
  rw [this, ← div_eq_mul_inv, div_le_iff₀ (sub_pos.2 (by exact_mod_cast h))]
  have := geom_sum_mul (e : ℚ) (Nat.clog e x)
  have : (x : ℚ) ≤ e ^ Nat.clog e x := by exact_mod_cast Nat.le_pow_clog h x
  linarith

theorem key (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d) (hsum : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (x X : ℕ) (hx1 : 1 ≤ x) (hx : x < X) :
    x ≤ ∑ b ∈ ((D ×ˢ range X).filter (fun p : ℕ × ℕ => p.1 ^ p.2 < X)).filter
      (fun b : ℕ × ℕ => b.1 ^ b.2 < x), b.1 ^ b.2 + 1 := by
  rw [filter_filter, sum_filter, sum_product]
  simp_rw [← sum_filter]
  have : (x - 1 : ℚ) ≤ ∑ e ∈ D, ∑ j ∈ (range X).filter (fun j => e ^ j < X ∧ e ^ j < x), (e : ℚ) ^ j :=
    (le_mul_of_one_le_right (by simpa using hx1) hsum).trans
      ((mul_sum ..).trans_le (sum_le_sum fun e he => geo e x X (hD e he) hx))
  exact_mod_cast sub_le_iff_le_add.1 this

end OMA

theorem OMA.solution : type_of% @Erdos124.erdos124.zero := by
  intro D hD hsum
  refine Filter.Eventually.of_forall fun n => ?_
  classical
  obtain ⟨t, hts, htn⟩ := OMA.brown (fun p : ℕ × ℕ => p.1 ^ p.2)
    ((D ×ˢ range (n + 2)).filter fun p => p.1 ^ p.2 < n + 2)
    (fun a ha => OMA.key D hD hsum _ _ (Nat.one_le_pow _ _
      (by have := hD a.1 (mem_product.1 (mem_filter.1 ha).1).1; omega)) (mem_filter.1 ha).2) n
    ((Nat.le_of_add_le_add_right (OMA.key D hD hsum (n + 1) (n + 2) (by omega) (by omega))).trans
      (sum_le_sum_of_subset (filter_subset _ _)))
  rw [Set.mem_finsetSum]
  have hmaps : ∀ p ∈ t, p.1 ∈ D := fun p hp => (mem_product.1 (mem_filter.1 (hts hp)).1).1
  refine ⟨fun d => ∑ p ∈ t.filter (·.1 = d), p.1 ^ p.2, ?_, ?_⟩
  · intro d _
    refine ⟨(t.filter (·.1 = d)).image Prod.snd, fun _ _ => Nat.zero_le _, ?_⟩
    rw [sum_image]
    · exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
    · exact fun p hp q hq h => Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
  · rwa [sum_fiberwise_of_maps_to hmaps]
