import OMAReductions.R_Erdos649_erdos_649_variants_tong_question_R1

-- Reduction Erdos649.erdos_649.variants.tong_question.R1.H2.R2 of step Erdos649.erdos_649.variants.tong_question.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_Erdos649_erdos_649_variants_tong_question_R1_H2_R2

open Real
/-- The reciprocal weight of a single exponent is summable, with
a telescoping majorant of total mass one. -/
lemma one_coordinate (N : ℕ) :
    ∑ e ∈ Finset.range N, (((e:ℝ)+2)*(1+Real.log ((e:ℝ)+2))^2)⁻¹ ≤ 1 := by
  let g (i : ℕ) := (1+Real.log ((i:ℝ)+1))⁻¹
  have gp (i : ℕ) : 0 < 1+Real.log ((i:ℝ)+1) :=
    add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by simp))
  calc
    _ ≤ ∑ e ∈ Finset.range N, (g e - g (e+1)) := by
      apply Finset.sum_le_sum
      intro e _
      have ep := gp e
      have el : 0 < (e:ℝ)+1 := by positivity
      have er : 0 < (e:ℝ)+2 := by positivity
      have logstep := Real.log_le_sub_one_of_pos (div_pos el er)
      rw [Real.log_div el.ne' er.ne'] at logstep
      have step : 1 / ((e:ℝ)+2) ≤ Real.log ((e:ℝ)+2) - Real.log ((e:ℝ)+1) := by
        have eq : ((e:ℝ)+1)/((e:ℝ)+2) - 1 = -(1/((e:ℝ)+2)) := by field_simp; ring
        linarith
      have lpos := Real.log_nonneg (show 1 ≤ (e:ℝ)+2 by linarith)
      have pp : 0 < 1+Real.log ((e:ℝ)+2) := by linarith
      have cmp : 1+Real.log ((e:ℝ)+1) ≤ 1+Real.log ((e:ℝ)+2) :=
        add_le_add_right (Real.log_le_log el (by linarith)) _
      unfold g
      rw [Nat.cast_add,Nat.cast_one,show (e:ℝ)+1+1=e+2 by ring]
      calc
        _ ≤ (((e:ℝ)+2)*((1+Real.log ((e:ℝ)+1))*(1+Real.log ((e:ℝ)+2))))⁻¹ := by
          rw [← one_div, ← one_div]
          apply one_div_le_one_div_of_le (by positivity)
          rw [sq]
          gcongr
        _ = (1 / ((e:ℝ)+2)) / ((1+Real.log ((e:ℝ)+1))*(1+Real.log ((e:ℝ)+2))) := by
          field_simp
        _ ≤ (Real.log ((e:ℝ)+2) - Real.log ((e:ℝ)+1)) /
            ((1+Real.log ((e:ℝ)+1))*(1+Real.log ((e:ℝ)+2))) := by gcongr
        _ = _ := by field_simp; ring
    _ = g 0 - g N := Finset.sum_range_sub' _ _
    _ ≤ 1 := by
      have h : 0 ≤ g N := (inv_pos.mpr (gp N)).le
      have z : g 0 = 1 := by simp [g]
      linarith


theorem vector_mass (d : ℕ) :
    Summable (fun v : Fin d → ℕ =>
      (∏ i, (((v i:ℝ)+2)*(1+Real.log ((v i:ℝ)+2))^2))⁻¹) := by
  classical
  let f (e : ℕ) := (((e:ℝ)+2)*(1+Real.log ((e:ℝ)+2))^2)⁻¹
  have pos (e : ℕ) : 0 ≤ f e := by unfold f; positivity
  apply summable_of_sum_le (c := 1)
  · intro v
    exact inv_nonneg.mpr (Finset.prod_nonneg (fun i _ => by positivity))
  intro S
  let t (i : Fin d) := S.image (fun v => v i)
  have cap (i : Fin d) : ∑ e ∈ t i, f e ≤ 1 := by
    obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range (t i)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hN (fun e _ _ => pos e)).trans (one_coordinate N)
  have sub : S ⊆ Fintype.piFinset t := by
    intro v hv
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ hv)
  simp only [← Finset.prod_inv_distrib]
  change (∑ v ∈ S, ∏ i, f (v i)) ≤ 1
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun v _ _ => Finset.prod_nonneg (fun i _ => pos _))).trans ?_
  rw [← Finset.prod_univ_sum t (fun _ e => f e)]
  exact Finset.prod_le_one (fun i _ => Finset.sum_nonneg (fun e _ => pos e)) (fun i _ => cap i)


/-- A family encoded injectively by bounded-cost exponent vectors
has a convergent reciprocal sum. -/
theorem thin {S : Set ℕ} {d : ℕ} (V : S → Fin d → ℕ) (inj : Function.Injective V)
    (C : ℝ) (hC : 0 < C)
    (bd : ∀ p : S, (∏ i, (((V p i:ℝ)+2)*(1+Real.log ((V p i:ℝ)+2))^2)) ≤ C*(p.val:ℝ)) :
    Summable (S.indicator (fun n : ℕ => 1/(n:ℝ))) := by
  apply summable_subtype_iff_indicator.mp
  refine Summable.of_nonneg_of_le (fun p => by simp only [Function.comp_apply]; positivity)
    ?_ (((vector_mass d).comp_injective inj).mul_left C)
  intro p
  simp only [Function.comp_apply]
  have hp : 0 < (∏ i, (((V p i:ℝ)+2)*(1+Real.log ((V p i:ℝ)+2))^2)) := by
    apply Finset.prod_pos
    intro i _
    have hlog := Real.log_nonneg (show 1 ≤ (V p i:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) (V p i)])
    positivity
  have pos : 0 < (p.val:ℝ) := pos_of_mul_pos_right (hp.trans_le (bd p)) hC.le
  rw [← div_eq_mul_inv, div_le_div_iff₀ pos hp,one_mul]
  exact bd p

/-- The primes outside two thin families still have divergent
reciprocal sum, even after any prescribed initial interval is deleted. -/
theorem escape (q : ℕ) (A B : Set ℕ)
    (a : Summable (A.indicator (fun n : ℕ => 1/(n:ℝ))))
    (b : Summable (B.indicator (fun n : ℕ => 1/(n:ℝ)))) :
    ¬Summable ({p : ℕ | p.Prime ∧ q < p ∧ p ∉ A ∧ p ∉ B}.indicator (fun n => 1/(n:ℝ))) := by
  intro h
  have c := summable_subtype_iff_indicator.mp
    ((Set.finite_Iic q).summable (fun n : ℕ => 1/(n:ℝ)))
  apply not_summable_one_div_on_primes
  refine Summable.of_nonneg_of_le ?_ ?_ (((a.add b).add c).add h)
  · intro n
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split <;> positivity
  intro n
  simp only [Set.indicator,Set.mem_ofPred_eq, Set.mem_Iic]
  have hn : 0 ≤ 1/(n:ℝ) := by positivity
  split_ifs <;> first | linarith | grind


/-- The first-level order at two different output primes cannot agree. -/
lemma pure_thin (q : ℕ) (C : ℝ) (hC : 0 < C) :
    Summable ({p : ℕ | (q ^ orderOf (q : ZMod p) - 1).maxPrimeFac = p ∧
        let e := orderOf (q : ZMod p)
        ((e:ℝ)+2)*(1+Real.log ((e:ℝ)+2))^2 ≤ C*(p:ℝ)}.indicator
          (fun p => 1/(p:ℝ))) := by
  apply thin (d := 1) (fun p _ => orderOf (q : ZMod p.val)) _ C hC
  · intro p
    rw [Fin.prod_univ_one]
    exact p.property.2
  · intro a b he
    have h := congrFun he (0 : Fin 1)
    have ha := a.property.1
    dsimp only at h
    rw [h] at ha
    exact Subtype.ext (ha.symm.trans b.property.1)

/-- Only one inexpensive representative is needed per output prime.
All indices, including nonprimes, are retained in the product for ease
of encoding. The extra factors are constants for each fixed q. -/
lemma smooth_thin {q : ℕ} (hq : q.Prime) (D : ℝ) (hD : 0 < D) :
    Summable ({p : ℕ | ∃ m : ℕ, m.maxPrimeFac = q ∧ (m-1).maxPrimeFac = p ∧
      (∏ i : Fin (q+1), (((m.factorization i.val:ℝ)+2)*
        (1+Real.log ((m.factorization i.val:ℝ)+2))^2)) ≤ D*(p:ℝ)}.indicator
          (fun p => 1/(p:ℝ))) := by
  let S : Set ℕ := {p | ∃ m : ℕ, m.maxPrimeFac = q ∧ (m-1).maxPrimeFac = p ∧
      (∏ i : Fin (q+1), (((m.factorization i.val:ℝ)+2)*
        (1+Real.log ((m.factorization i.val:ℝ)+2))^2)) ≤ D*(p:ℝ)}
  let M (p : S) := Classical.choose p.property
  have spec (p : S) : (M p).maxPrimeFac = q ∧ (M p-1).maxPrimeFac = p.val ∧
      (∏ i : Fin (q+1), ((((M p).factorization i.val:ℝ)+2)*
        (1+Real.log (((M p).factorization i.val:ℝ)+2))^2)) ≤ D*(p.val:ℝ) :=
    Classical.choose_spec p.property
  have nz (p : S) : M p ≠ 0 := by
    have hp := (Nat.one_lt_maxPrimeFac_iff (M p)).mp (by rw [(spec p).1]; exact hq.one_lt)
    omega
  have outside (p : S) (r : ℕ) (hr : q < r) : (M p).factorization r = 0 := by
    by_cases pr : r.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro d
      have le := Nat.le_maxPrimeFac (nz p) pr d
      rw [(spec p).1] at le
      exact (not_le_of_gt hr) le
    · exact Nat.factorization_eq_zero_of_not_prime _ pr
  refine thin (S := S) (d := q+1) (fun p i => (M p).factorization i.val) ?_ D hD
    (fun p => (spec p).2.2)
  intro a b he
  have eq : M a = M b := by
    apply Nat.eq_of_factorization_eq (nz a) (nz b)
    intro r
    by_cases h : r < q+1
    · exact congrFun he ⟨r,h⟩
    · exact (outside a r (by omega)).trans (outside b r (by omega)).symm
  have ha := (spec a).2.1
  rw [eq] at ha
  exact Subtype.ext (ha.symm.trans (spec b).2.1)


/-- A one-dimensional lower bound of Stewart type. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → Odd q →
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℕ, 0 < e →
      ((e:ℝ)+2)*(1+Real.log ((e:ℝ)+2))^2 ≤ C*((q^e-1).maxPrimeFac:ℝ)

/-- A multiplicative height estimate for a representative of each
mixed output not already reached at the pure-power order. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → Odd q →
    ∃ D : ℝ, 0 < D ∧ ∀ p : ℕ, p.Prime → q < p →
      (q ^ orderOf (q : ZMod p) - 1).maxPrimeFac ≠ p →
      (∃ m : ℕ, m.maxPrimeFac = q ∧
        (∃ r : ℕ, r.Prime ∧ r < q ∧ r ∣ m) ∧ (m-1).maxPrimeFac = p) →
      ∃ m : ℕ, m.maxPrimeFac = q ∧ (m-1).maxPrimeFac = p ∧
        (∏ i : Fin (q+1), (((m.factorization i.val:ℝ)+2)*
          (1+Real.log ((m.factorization i.val:ℝ)+2))^2)) ≤ D*(p:ℝ)

/-- Unconditional: even after excluding every output with a low
weight witness of either kind, the prime reciprocal sum diverges.
Here C and D can be arbitrarily large fixed constants. -/
theorem expensive_only {q : ℕ} (hq : q.Prime) {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ¬Summable ({p : ℕ | p.Prime ∧ q < p ∧
      ¬((q ^ orderOf (q : ZMod p) - 1).maxPrimeFac = p ∧
        let e := orderOf (q : ZMod p)
        ((e:ℝ)+2)*(1+Real.log ((e:ℝ)+2))^2 ≤ C*(p:ℝ)) ∧
      ¬(∃ m : ℕ, m.maxPrimeFac = q ∧ (m-1).maxPrimeFac = p ∧
        (∏ i : Fin (q+1), (((m.factorization i.val:ℝ)+2)*
          (1+Real.log ((m.factorization i.val:ℝ)+2))^2)) ≤ D*(p:ℝ))}.indicator
            (fun p => 1/(p:ℝ))) :=
  escape q _ _ (pure_thin q C hC) (smooth_thin hq D hD)

theorem main : H1 → H2 → OMA.R_Erdos649_erdos_649_variants_tong_question_R1.H2 := by
  intro powers mixed q hq oq
  obtain ⟨C,hC,pc⟩ := powers q hq oq
  obtain ⟨D,hD,md⟩ := mixed q hq oq
  have div := expensive_only hq hC hD
  intro finite
  apply div
  apply summable_subtype_iff_indicator.mp
  apply Set.Finite.summable
  apply Set.Finite.subset finite
  rintro p ⟨hp,qp,noA,noB⟩
  have np : (q ^ orderOf (q : ZMod p) - 1).maxPrimeFac ≠ p := by
    intro he
    let : Fact p.Prime := ⟨hp⟩
    have nn : (q : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hq.pos qp
    have pos := Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one nn)
      (Nat.sub_pos_of_lt hp.one_lt)
    have cost := pc _ pos
    rw [he] at cost
    exact noA ⟨he,cost⟩
  exact ⟨hp,qp,np,fun m hm hmixed eq => noB (md p hp qp np ⟨m,hm,hmixed,eq⟩)⟩

end OMA.R_Erdos649_erdos_649_variants_tong_question_R1_H2_R2
