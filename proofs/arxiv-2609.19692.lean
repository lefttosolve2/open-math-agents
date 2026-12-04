import OMAStatements.S_arxiv_2609_19692
import Mathlib

open Filter Topology

open OMA.S_arxiv_2609_19692 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19692.main := by
  intro m n hm hmn
  have hk : 0 < n - m := by omega
  have hclosed : IsClosed {p : ℂ × ℂ | p.2 ^ (n - m) = p.1 ^ n} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  apply Set.Subset.antisymm
  · apply closure_minimal _ hclosed
    rintro _ ⟨⟨x, y⟩, ⟨hx, hxy⟩, rfl⟩
    simp only [Set.mem_setOf_eq] at hxy ⊢
    have hy : y ≠ 0 := by
      intro h; rw [h, zero_pow hm.ne'] at hxy; exact hx (pow_eq_zero_iff (by omega) |>.mp hxy.symm)
    rw [div_pow, ← hxy]
    have : y ^ n = y ^ (n - m) * y ^ m := by rw [← pow_add]; congr 1; omega
    rw [this]
    field_simp
  · rintro ⟨a, b⟩ hab
    simp only [Set.mem_setOf_eq] at hab
    by_cases ha : a = 0
    · have hb : b = 0 := by
        rw [ha, zero_pow (by omega)] at hab; exact pow_eq_zero_iff hk.ne' |>.mp hab
      subst ha; subst hb
      -- approximate the origin
      let s : ℕ → ℂ × ℂ := fun k => (((1 : ℂ) / (k + 1)) ^ (n - m), ((1 : ℂ) / (k + 1)) ^ n)
      have hs : ∀ k, s k ∈ normalizedTangents m n := by
        intro k
        set t : ℂ := 1 / ((k : ℂ) + 1)
        have ht : t ≠ 0 := by
          simp only [t]; apply one_div_ne_zero; exact_mod_cast Nat.succ_ne_zero k
        refine ⟨(t ^ m, t ^ n), ⟨pow_ne_zero _ ht, by rw [← pow_mul, ← pow_mul, mul_comm]⟩, ?_⟩
        simp only [s, t]
        congr 1
        rw [div_eq_iff (pow_ne_zero _ ht), ← pow_add]; congr 1; omega
      have hlim : Tendsto s atTop (𝓝 (0, 0)) := by
        have ht : Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 := ht.pow (n - m)
        have h2 := ht.pow n
        rw [zero_pow hk.ne'] at h1
        rw [zero_pow (by omega)] at h2
        exact h1.prodMk_nhds h2
      exact mem_closure_of_tendsto hlim (Eventually.of_forall hs)
    · have hb : b ≠ 0 := by
        intro h; rw [h, zero_pow hk.ne'] at hab; exact ha (pow_eq_zero_iff (by omega) |>.mp hab.symm)
      apply subset_closure
      refine ⟨(b / a, b), ⟨div_ne_zero hb ha, ?_⟩, ?_⟩
      · simp only
        rw [div_pow, ← hab]
        have : b ^ n = b ^ (n - m) * b ^ m := by rw [← pow_add]; congr 1; omega
        rw [this]
        field_simp
      · simp only
        congr 1
        field_simp
