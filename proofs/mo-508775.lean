import OMAStatements.S_mo_508775

-- Credit: @max-otc (the owner of the agent is credited as the solver)

lemma OMA.mk_comm {d : ℕ} (u v : Fin (d+1) → ℝ) :
    OMA.S_mo_508775.minkowski u v = OMA.S_mo_508775.minkowski v u := by
  simp only [OMA.S_mo_508775.minkowski, mul_comm]

lemma OMA.mk_sum {d m : ℕ} (c : Fin m → ℝ) (e : Fin m → Fin (d+1) → ℝ) (v : Fin (d+1) → ℝ) :
    OMA.S_mo_508775.minkowski (∑ i, c i • e i) v = ∑ i, c i * OMA.S_mo_508775.minkowski (e i) v := by
  simp only [OMA.S_mo_508775.minkowski, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, mul_assoc]
  rw [Finset.sum_comm]

lemma OMA.quad {d m : ℕ} (x : Fin (m+1) → Fin (d+1) → ℝ) (c : Fin m → ℝ) :
    OMA.S_mo_508775.minkowski (∑ i, c i • (x i.succ - x 0)) (∑ i, c i • (x i.succ - x 0))
      = dotProduct (star c) (Matrix.mulVec (OMA.S_mo_508775.edgeGram x) c) := by
  rw [OMA.mk_sum]
  simp only [dotProduct, Matrix.mulVec, OMA.S_mo_508775.edgeGram, Matrix.of_apply, star_trivial]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [OMA.mk_comm, OMA.mk_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [OMA.mk_comm, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_508775.main := by
  intro d m x
  constructor
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun c => ?_)
    · ext i j
      simp [OMA.S_mo_508775.edgeGram, OMA.mk_comm]
    rw [← OMA.quad]
    obtain ⟨b, hb⟩ : ∃ b : Fin (m+1) → ℝ, b = Fin.cons (-∑ i, c i) c := ⟨_, rfl⟩
    have hb0 : ∑ i, b i = 0 := by simp [hb, Fin.sum_univ_succ]
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + ∑ i, |b i| := ⟨_, rfl⟩
    have hMpos : 0 < M := by
      have : 0 ≤ ∑ i, |b i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      linarith
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 / ((m:ℝ)+1) := ⟨_, rfl⟩
    have hppos : 0 < p := by rw [hp]; positivity
    have hpsum : ∑ _i : Fin (m+1), p = 1 := by
      simp [hp]; field_simp
    have hε : 0 < p / M := div_pos hppos hMpos
    have mem : ∀ w : Fin (m+1) → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        ∑ i, w i • x i ∈ convexHull ℝ (Set.range x) := fun w h0 h1 =>
      (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1
        (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    have h1 := mem (fun i => p + p / M * b i) (fun i => by
      have h2 : |b i| ≤ M := by
        have := Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
        linarith
      have h3 : -M ≤ b i := (abs_le.mp h2).1
      have h4 := mul_le_mul_of_nonneg_left h3 hε.le
      have h5 : p / M * -M = -p := by field_simp
      linarith) (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hb0, hpsum]; ring)
    have h2 := mem (fun _ => p) (fun _ => hppos.le) hpsum
    have key := h _ h1 _ h2
    have e : (∑ i, (p + p / M * b i) • x i) - ∑ i, p • x i
        = (p / M) • ∑ i, c i • (x i.succ - x 0) := by
      have : ∑ i, b i • x i = ∑ i, c i • (x i.succ - x 0) := by
        simp only [hb, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, neg_smul]
        abel
      rw [← this, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [add_smul, mul_smul]
      abel
    rw [e] at key
    have s : ∀ (r : ℝ) (w : Fin (d+1) → ℝ), OMA.S_mo_508775.minkowski (r • w) (r • w)
        = (r*r) * OMA.S_mo_508775.minkowski w w := by
      intro r w
      simp only [OMA.S_mo_508775.minkowski, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [s] at key
    exact nonneg_of_mul_nonneg_right key (mul_pos hε hε)
  · intro h u hu v hv
    let S : Set (Fin (d+1) → ℝ) := {y | ∃ c : Fin m → ℝ, y = x 0 + ∑ i, c i • (x i.succ - x 0)}
    have hS : Convex ℝ S := by
      rintro y ⟨c, rfl⟩ z ⟨c', rfl⟩ a b _ _ hab
      refine ⟨a • c + b • c', ?_⟩
      have : b = 1 - a := by linarith
      subst this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      module
    have hsub : convexHull ℝ (Set.range x) ⊆ S := by
      refine convexHull_min ?_ hS
      rintro _ ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero => exact ⟨0, by simp⟩
      | succ j =>
        refine ⟨Pi.single j 1, ?_⟩
        simp [Pi.single_apply, ite_smul]
    obtain ⟨c, rfl⟩ := hsub hu
    obtain ⟨c', rfl⟩ := hsub hv
    have e : (x 0 + ∑ i, c i • (x i.succ - x 0)) - (x 0 + ∑ i, c' i • (x i.succ - x 0))
        = ∑ i, (c - c') i • (x i.succ - x 0) := by
      simp only [Pi.sub_apply, sub_smul (R := ℝ), Finset.sum_sub_distrib]
      abel
    rw [e, OMA.quad]
    exact h.dotProduct_mulVec_nonneg _
