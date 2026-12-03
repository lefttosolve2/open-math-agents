import OMAStatements.S_mo_365822

namespace OMA.X_mo_365822
open Polynomial

theorem separating {k B : Type} [Field k] [Infinite k] [CommRing B] [Algebra k B] {m : ℕ}
    (qs : Fin m → (B →ₐ[k] k)) (hinj : Function.Injective qs) :
    ∃ b : B, Function.Injective (fun i => qs i b) := by
  classical
  have hsep : ∀ e : Fin m × Fin m, ∃ c : B, e.1 ≠ e.2 → qs e.1 c ≠ qs e.2 c := by
    intro e
    by_cases h : e.1 = e.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · have hne : qs e.1 ≠ qs e.2 := fun h' => h (hinj h')
      obtain ⟨c, hc⟩ := DFunLike.ne_iff.mp hne
      exact ⟨c, fun _ => hc⟩
  choose c hc using hsep
  let ι : Fin (m * m) ≃ Fin m × Fin m := finProdFinEquiv.symm
  let d : Fin m → Fin m → Fin m × Fin m → k := fun i j e => qs i (c e) - qs j (c e)
  let P : Fin m → Fin m → k[X] := fun i j =>
    ∑ n : Fin (m * m), C (d i j (ι n)) * X ^ n.val
  have hcoeff : ∀ i j (n0 : Fin (m * m)), (P i j).coeff n0.val = d i j (ι n0) := by
    intro i j n0
    simp only [P, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n0]
    · simp
    · intro n _ hn; rw [if_neg]; intro h; exact hn (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ n0) h
  have hP : ∀ i j, i ≠ j → P i j ≠ 0 := by
    intro i j hij hz
    have := hcoeff i j (ι.symm (i, j))
    rw [hz, coeff_zero, Equiv.apply_symm_apply] at this
    exact hc (i, j) hij (sub_eq_zero.mp this.symm)
  let Q : k[X] := ∏ ij ∈ (Finset.univ.filter (fun ij : Fin m × Fin m => ij.1 ≠ ij.2)), P ij.1 ij.2
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ij hij
    exact hP _ _ (Finset.mem_filter.mp hij).2
  obtain ⟨t, ht⟩ : ∃ t : k, Q.eval t ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (Polynomial.funext (fun t => by rw [h t, eval_zero]))
  refine ⟨∑ n : Fin (m * m), t ^ n.val • c (ι n), ?_⟩
  intro i j hij
  by_contra hne
  have hev : ∀ i' j', (P i' j').eval t = qs i' (∑ n : Fin (m * m), t ^ n.val • c (ι n)) -
      qs j' (∑ n : Fin (m * m), t ^ n.val • c (ι n)) := by
    intro i' j'
    simp only [P, d, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_smul,
      smul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  have h0 : (P i j).eval t = 0 := by rw [hev]; exact sub_eq_zero.mpr hij
  apply ht
  rw [eval_prod]
  exact Finset.prod_eq_zero (i := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) h0

end OMA.X_mo_365822

open OMA.X_mo_365822 in
theorem OMA.solution : type_of% @OMA.S_mo_365822.main := by
  intro k A B K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m q
  classical
  let qs : Fin m → (B →ₐ[k] k) := fun i => (q i).1
  have hinj : Function.Injective qs := fun i j h => q.injective (Subtype.ext h)
  obtain ⟨b, hb⟩ := separating qs hinj
  have hint : IsIntegral A b := Algebra.IsIntegral.isIntegral b
  have hmon := minpoly.monic hint
  let f : Polynomial k := (minpoly A b).map (p : A →+* k)
  have hfmon : f.Monic := hmon.map _
  have hf0 : f ≠ 0 := hfmon.ne_zero
  have hroot : ∀ i, f.IsRoot (qs i b) := by
    intro i
    have h1 := minpoly.aeval A b
    have h2 := congrArg (qs i) h1
    rw [map_zero, Polynomial.aeval_def] at h2
    have h3 : (qs i : B →+* k) (Polynomial.eval₂ (algebraMap A B) b (minpoly A b)) = 0 := h2
    rw [Polynomial.hom_eval₂] at h3
    have hcomp : ((qs i : B →+* k).comp (algebraMap A B)) = (p : A →+* k) := by
      ext a; exact (q i).2 a
    rw [hcomp] at h3
    simp only [f, Polynomial.IsRoot, Polynomial.eval_map]
    exact h3
  have hcard : m ≤ f.natDegree := by
    calc m = (Finset.univ.image (fun i => qs i b)).card := by
            rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
      _ ≤ f.roots.toFinset.card := by
            apply Finset.card_le_card
            intro x hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
            exact hroot i
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
  have hdeg : f.natDegree = (minpoly A b).natDegree := hmon.natDegree_map _
  have hK := minpoly.isIntegrallyClosed_eq_field_fractions K L hint
  have hdeg2 : (minpoly K (algebraMap B L b)).natDegree = (minpoly A b).natDegree := by
    rw [hK, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A K)]
  have hle := minpoly.natDegree_le (A := K) (B := L) (algebraMap B L b)
  omega
