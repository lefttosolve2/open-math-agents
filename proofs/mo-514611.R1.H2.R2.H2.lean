import OMAReductions.R_mo_514611_R1_H2_R2

-- Credit: @billylubanski
open Polynomial NumberField
open scoped Classical NumberField

theorem OMA.solution : OMA.R_mo_514611_R1_H2_R2.H2 := by
  intro K _ _ _ q u hq hu P hP hlie F t hsplit he hd
  let J : Ideal ℤ := Ideal.span {q}
  have hJ : J.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have hn : J ≠ ⊥ := by simpa only [J, ne_eq, Ideal.span_singleton_eq_bot] using hq.ne_zero
  have hqP : (q : 𝓞 K) ∈ P :=
    (Ideal.mem_of_liesOver P J q).mp (Ideal.subset_span (Set.mem_singleton q))
  have hprod : (q : 𝓞 K) * (u : 𝓞 K) ∈ P ^ 2 := by
    obtain ⟨I, hI, a, hF⟩ := hsplit
    let π := Ideal.Quotient.mk P
    have hzero : ∏ i, π (t - a i) = 0 := by
      rw [← map_prod]
      have hval : ∏ i, (t - a i) = F.eval t := by simp [hF, eval_prod]
      rw [hval, he, map_mul, show π (q : 𝓞 K) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hqP,
        zero_mul]
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
    have ht : t - a i ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hi
    obtain ⟨g, hg⟩ : X - C (a i) ∣ F := by
      rw [hF]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [hg, derivative_mul, derivative_sub, derivative_X, derivative_C,
        sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C] at hd
    have hgP : g.eval t ∈ P :=
      (P.add_mem_iff_left (P.mul_mem_right _ ht)).mp hd
    rw [← he, hg, eval_mul, eval_sub, eval_X, eval_C, sq]
    exact Ideal.mul_mem_mul ht hgP
  have hq2 : (q : 𝓞 K) ∈ P^2 := by
    obtain ⟨a,b,hb⟩ := hu.map (Int.castRingHom (𝓞 K))
    change a * (q : 𝓞 K) + b * (u : 𝓞 K) = 1 at hb
    have hsq : (q : 𝓞 K) * (q : 𝓞 K) ∈ P^2 := by rw [sq]; exact Ideal.mul_mem_mul hqP hqP
    have hid : (q : 𝓞 K) = a * ((q:𝓞 K)*q) + b * ((q:𝓞 K)*u) := by
      linear_combination -(q : 𝓞 K) * hb
    exact hid.symm ▸ (P^2).add_mem ((P^2).mul_mem_left a hsq) ((P^2).mul_mem_left b hprod)
  have hle : J.map (algebraMap ℤ (𝓞 K)) ≤ P^2 := by
    rw [show J = Ideal.span {q} from rfl, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem]
    exact hq2
  let G := K ≃ₐ[ℚ] K
  have hc : Nat.card (P.inertia G) ≠ 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn J P, Ideal.ramificationIdxIn_eq_ramificationIdx J P G,
      ← Ideal.ramificationIdx'_eq_ramificationIdx J P hn]
    exact (Ideal.ramificationIdx'_ne_one_iff
      (hle.trans (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)))).mpr hle
  by_contra! h
  apply hc
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun x y => Subtype.ext ((h x x.property).trans (h y y.property).symm)⟩, ⟨1⟩⟩
