import OMAStatements.S_arxiv_2209_04597
import Mathlib

-- Proof against a statement another account has sent (pull request 133210); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_04597.main)`.

lemma prod_dvd_cop (n : ℕ) : ∀ (t : Finset ℕ), (t : Set ℕ).Pairwise Nat.Coprime →
    (∀ c ∈ t, c ∣ n) → ∏ c ∈ t, c ∣ n := by
  intro t
  induction t using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a t hat ih =>
    intro hp hd
    rw [Finset.prod_insert hat]
    have hcop : Nat.Coprime a (∏ c ∈ t, c) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact hp (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
        (fun h => hat (h ▸ hi))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a t))
      (ih (hp.mono (by simp)) (fun c hc => hd c (Finset.mem_insert_of_mem hc)))

lemma count_mult (d m : ℕ) (hm : 0 < m) (hmd : m ∣ d) :
    ((Finset.range d).filter (fun j => m ∣ j)).card = d / m := by
  have e : (Finset.range d).filter (fun j => m ∣ j) = (Finset.range (d / m)).image (fun i => m * i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      rw [Nat.lt_div_iff_mul_lt' hmd]
      linarith [mul_comm m k]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right m k⟩
      rw [Nat.lt_div_iff_mul_lt' hmd] at hk
      linarith [mul_comm m k]
  rw [e, Finset.card_image_of_injective _ (mul_right_injective₀ hm.ne'), Finset.card_range]

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main := by
  intro C d hne hpos hcop hd hdiv
  classical
  have e1 : ∀ j, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1)
      = ∏ c ∈ C, ((if c ∣ j then (c : ℤ) else 0) + (-1)) := by
    intro j
    apply Finset.prod_congr rfl
    intro c _
    split_ifs <;> ring
  simp_rw [e1, Finset.prod_add]
  rw [Finset.sum_comm]
  have e2 : ∀ t ∈ C.powerset, ∑ j ∈ Finset.range d,
      (∏ c ∈ t, (if c ∣ j then (c : ℤ) else 0)) * ∏ c ∈ C \ t, (-1 : ℤ)
        = (d : ℤ) * (-1) ^ (C \ t).card := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    have htc : (t : Set ℕ).Pairwise Nat.Coprime := hcop.mono (by exact_mod_cast ht)
    have htd : ∀ c ∈ t, c ∣ d := fun c hc => hdiv c (ht hc)
    have hmpos : 0 < ∏ c ∈ t, c := Finset.prod_pos (fun c hc => hpos c (ht hc))
    have hprod : ∀ j, ∏ c ∈ t, (if c ∣ j then (c : ℤ) else 0)
        = if (∏ c ∈ t, c) ∣ j then ((∏ c ∈ t, c : ℕ) : ℤ) else 0 := by
      intro j
      by_cases h : (∏ c ∈ t, c) ∣ j
      · rw [if_pos h, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro c hc
        rw [if_pos (dvd_trans (Finset.dvd_prod_of_mem _ hc) h)]
      · rw [if_neg h]
        have : ∃ c ∈ t, ¬ c ∣ j := by
          by_contra hall
          push Not at hall
          exact h (prod_dvd_cop j t htc hall)
        obtain ⟨c, hc, hcj⟩ := this
        exact Finset.prod_eq_zero hc (if_neg hcj)
    simp_rw [hprod, Finset.prod_const]
    rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      count_mult d _ hmpos (prod_dvd_cop d t htc htd), nsmul_eq_mul]
    congr 1
    have := Nat.div_mul_cancel (prod_dvd_cop d t htc htd)
    exact_mod_cast this
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
  have hz : ∑ t ∈ C.powerset, (-1 : ℤ) ^ (C \ t).card = 0 := by
    rw [← Finset.sum_powerset_neg_one_pow_card_of_nonempty hne]
    refine Finset.sum_nbij' (fun t => C \ t) (fun t => C \ t) ?_ ?_ ?_ ?_ ?_
    · intro t _
      simp
    · intro t _
      simp
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_powerset] at ht
      exact Finset.sdiff_sdiff_eq_self ht
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_powerset] at ht
      exact Finset.sdiff_sdiff_eq_self ht
    · intro t _
      rfl
  rw [hz, mul_zero]
