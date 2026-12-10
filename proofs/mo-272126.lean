import OMAStatements.S_mo_272126

lemma mo272126_pow {E : Type*} [Ring E] [Algebra ℚ E] (r : E →ₗ[ℚ] E)
    (hm : ∀ x y, r (x * y) = r y * r x) (h1 : r 1 = 1) (x : E) (n : ℕ) :
    r (x ^ n) = (r x) ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih => rw [pow_succ, hm, ih, pow_succ']

theorem OMA.solution : type_of% @OMA.S_mo_272126.main := by
  intro E _ _ F V a b hb r hr hm h1 hF ha
  have hgen : ∀ k : Fin 4 × Fin 4,
      F ^ k.1.val * a ^ k.2.val + (a ^ 4) ^ k.2.val * V ^ k.1.val = b k + r (b k) := by
    intro k
    rw [hb k, hm, mo272126_pow r hm h1, mo272126_pow r hm h1, hF, ha]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro hx
    have hsum : x + r x = ∑ k, b.repr x k • (b k + r (b k)) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      simp only [map_smul, smul_add, Finset.sum_add_distrib]
    have hx2 : x = (1/2 : ℚ) • (x + r x) := by
      rw [hx, ← two_smul ℚ x, smul_smul]
      norm_num
    rw [hx2, hsum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hgen k⟩))
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      dsimp only
      rw [hgen k, map_add, hr]
      exact add_comm _ _
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz]
    | smul c y _ hy => rw [map_smul, hy]
