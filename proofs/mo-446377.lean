import OMAStatements.S_mo_446377

/-!
Proof. Put `B a := f⁻¹ (∑ i, a.w i • f (a.x i))`. The barycenter lies in `Set.range f`
because that range is convex, and `f` is injective because it is bi-Lipschitz, so `B` is
well defined with `f (B a) = ∑ i, a.w i • f (a.x i)`.

* `B (point x) = x` since the barycenter of a Dirac mass is `f x`.
* For a coupling `c` of `a` and `b`, `f (B a) - f (B b) = ∑ i j, c i j • (f (a.x i) - f (b.x j))`,
  so `dist (B a) (B b) ≤ L * ‖…‖ ≤ L * ∑ c i j * K * dist (a.x i) (b.x j)`.
* Since each `g` acts on `f`-coordinates by the affine map `T g · + v g`, the barycenter of
  `conv m a` is `∑ g, m.w g • (T g (f (B a)) + v g)`, which is also the barycenter of
  `conv m (point (B a))`; injectivity of `f` gives the equality.
-/

open OMA.S_mo_446377

theorem OMA.solution : type_of% @OMA.S_mo_446377.main := by
  intro X E G _ _ _ _ _ _ f K L hK hL hf1 hf2 hconv hiso haff
  have hmem : ∀ a : Law X, (∑ i, a.w i • f (a.x i)) ∈ Set.range f := fun a =>
    hconv.sum_mem (fun i _ => a.pos i) a.mass (fun i _ => ⟨a.x i, rfl⟩)
  choose B hB using hmem
  have hinj : ∀ x y, f x = f y → x = y := by
    intro x y h
    have h1 := hf2 x y
    rw [h, dist_self, mul_zero] at h1
    exact dist_le_zero.mp h1
  choose T v hTv using haff
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x
    apply hinj
    rw [hB]
    show ∑ _ : Fin 1, (1:ℝ) • f x = f x
    simp
  · intro a b c hc ha hb
    have key : f (B a) - f (B b) = ∑ i, ∑ j, c i j • (f (a.x i) - f (b.x j)) := by
      rw [hB, hB]
      simp only [smul_sub, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul, ha]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul, hb]
    calc dist (B a) (B b) ≤ L * dist (f (B a)) (f (B b)) := hf2 _ _
      _ = L * ‖∑ i, ∑ j, c i j • (f (a.x i) - f (b.x j))‖ := by rw [dist_eq_norm, key]
      _ ≤ L * ∑ i, ∑ j, c i j * (K * dist (a.x i) (b.x j)) := by
          apply mul_le_mul_of_nonneg_left _ hL.le
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_smul, Real.norm_of_nonneg (hc i j), ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hf1 _ _) (hc i j)
      _ = (L * K) * ∑ i, ∑ j, c i j * dist (a.x i) (b.x j) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
  · intro m a
    apply hinj
    rw [hB, hB]
    show ∑ t : m.I × a.I, (m.w t.1 * a.w t.2) • f (m.x t.1 • a.x t.2) =
      ∑ t : m.I × Fin 1, (m.w t.1 * 1) • f (m.x t.1 • B a)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [hTv, hB, mul_smul, ← Finset.smul_sum, smul_add, Finset.sum_add_distrib, map_sum,
      map_smul, ← Finset.sum_smul, a.mass, one_smul, Finset.univ_unique, Finset.sum_singleton,
      mul_one]
