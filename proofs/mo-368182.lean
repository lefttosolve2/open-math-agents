import OMAStatements.S_mo_368182

/-!
# Multivariate Cauchy-type expansion by colored bipartite graphs

We prove `OMA.S_mo_368182.main`: expanding the product over `Fin m × Fin n` of
`1 + ∑ k, x i k * y j k` over maps `c : Fin m × Fin n → Option (Fin d)` and grouping
by the color degree pair `degrees c`.
-/

open OMA.S_mo_368182 Finset

namespace OMA.P_mo_368182

private def termX {R : Type} [CommSemiring R] {m d : ℕ} (x : Fin m → Fin d → R)
    (i : Fin m) : Option (Fin d) → R
  | none => 1
  | some k => x i k

private def termY {R : Type} [CommSemiring R] {n d : ℕ} (y : Fin n → Fin d → R)
    (j : Fin n) : Option (Fin d) → R
  | none => 1
  | some k => y j k

private lemma termX_eq_prod {R : Type} [CommSemiring R] {m d : ℕ}
    (x : Fin m → Fin d → R) (i : Fin m) (o : Option (Fin d)) :
    termX x i o = ∏ k : Fin d, if o = some k then x i k else 1 := by
  cases o with
  | none => simp [termX]
  | some k₀ =>
    simp only [termX]
    rw [Finset.prod_eq_single k₀]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · simp

private lemma termY_eq_prod {R : Type} [CommSemiring R] {n d : ℕ}
    (y : Fin n → Fin d → R) (j : Fin n) (o : Option (Fin d)) :
    termY y j o = ∏ k : Fin d, if o = some k then y j k else 1 := by
  cases o with
  | none => simp [termY]
  | some k₀ =>
    simp only [termY]
    rw [Finset.prod_eq_single k₀]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · simp

private lemma prod_termX {R : Type} [CommSemiring R] {m n d : ℕ}
    (x : Fin m → Fin d → R) (c : Fin m × Fin n → Option (Fin d)) :
    (∏ p : Fin m × Fin n, termX x p.1 (c p)) =
      ∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ (degrees c).1 ik := by
  simp_rw [termX_eq_prod]
  rw [Fintype.prod_prod_type]
  simp_rw [Finset.prod_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin d)))]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
  simp [degrees, Finset.prod_ite, Finset.prod_const]

private lemma prod_termY {R : Type} [CommSemiring R] {m n d : ℕ}
    (y : Fin n → Fin d → R) (c : Fin m × Fin n → Option (Fin d)) :
    (∏ p : Fin m × Fin n, termY y p.2 (c p)) =
      ∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ (degrees c).2 jk := by
  simp_rw [termY_eq_prod]
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  simp_rw [Finset.prod_comm (s := (univ : Finset (Fin m))) (t := (univ : Finset (Fin d)))]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
  simp [degrees, Finset.prod_ite, Finset.prod_const]

end OMA.P_mo_368182

/-- Proof of `OMA.S_mo_368182.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_368182.main := by
  intro R _ m n d x y
  have hfactor : ∀ p : Fin m × Fin n,
      (1 + ∑ k : Fin d, x p.1 k * y p.2 k) =
        ∑ o : Option (Fin d), OMA.P_mo_368182.termX x p.1 o * OMA.P_mo_368182.termY y p.2 o := by
    intro p
    rw [Fintype.sum_option]
    simp [OMA.P_mo_368182.termX, OMA.P_mo_368182.termY]
  have hprod :
      (∏ i : Fin m, ∏ j : Fin n, (1 + ∑ k : Fin d, x i k * y j k)) =
        ∏ p : Fin m × Fin n,
          ∑ o : Option (Fin d), OMA.P_mo_368182.termX x p.1 o * OMA.P_mo_368182.termY y p.2 o := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => hfactor (i, j)
  rw [hprod, Fintype.prod_sum]
  have hterm : ∀ c : Fin m × Fin n → Option (Fin d),
      (∏ p : Fin m × Fin n, OMA.P_mo_368182.termX x p.1 (c p) * OMA.P_mo_368182.termY y p.2 (c p)) =
        (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ (degrees c).1 ik) *
          (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ (degrees c).2 jk) := by
    intro c
    rw [Finset.prod_mul_distrib, OMA.P_mo_368182.prod_termX, OMA.P_mo_368182.prod_termY]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin m × Fin n → Option (Fin d))))
    (t := univ.image (degrees (m := m) (n := n) (d := d)))
    (g := degrees) (fun c _ => Finset.mem_image_of_mem _ (Finset.mem_univ c))]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hconst : ∀ c ∈ univ.filter (fun c => degrees c = e),
      (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ (degrees c).1 ik) *
        (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ (degrees c).2 jk) =
      (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ e.1 ik) *
        (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ e.2 jk) := by
    intro c hc
    rw [(Finset.mem_filter.mp hc).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
