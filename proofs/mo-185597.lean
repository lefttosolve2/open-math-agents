import OMAStatements.S_mo_185597

open OMA.S_mo_185597

namespace OMA.P_mo_185597

open Module

lemma charTwo_add_self_V {k V : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
    (v : V) : v + v = 0 := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  calc
    v + v = (1 : k) • v + (1 : k) • v := by simp
    _ = ((1 : k) + 1) • v := (add_smul (1 : k) 1 v).symm
    _ = (2 : k) • v := by norm_num
    _ = 0 := by rw [h2, zero_smul]

lemma charTwo_sub_symm_V {k V : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
    (u v : V) : u - v = v - u := by
  have hneg : ∀ x : V, -x = x := fun x => neg_eq_iff_add_eq_zero.mpr (charTwo_add_self_V (k := k) x)
  rw [sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, add_comm]

lemma inv_sub_step {k V : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
    (T : V →ₗ[k] V) {v : V} (hv : T (T v) = v) :
    T (T v - v) = T v - v := by
  rw [map_sub, hv, charTwo_sub_symm_V (k := k)]

lemma exists_fixed_ne_zero {k G V : Type} [Field k] [CharP k 2] [Group G]
    [AddCommGroup V] [Module k V] [Nontrivial V]
    (ρ : Representation k G V) (r s z : G)
    (hz2 : z * z = 1) (hzr : z * r = r * z) (hzs : z * s = s * z)
    (hr2 : r * r = z) (hs2 : s * s = 1 ∨ s * s = z) (hsr : r * s * z = s * r)
    (hgen : ∀ v : V, ρ r v = v → ρ s v = v → ∀ g : G, ρ g v = v) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : G, ρ g v = v := by
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  have hz_step : ∀ u : V, ρ z (ρ z u) = u := fun u => by
    calc
      ρ z (ρ z u) = ρ (z * z) u := by rw [map_mul]; rfl
      _ = u := by rw [hz2, map_one]; rfl
  obtain ⟨v1, hv1_ne, hv1_z⟩ : ∃ v1 : V, v1 ≠ 0 ∧ ρ z v1 = v1 := by
    by_cases h : ρ z v0 - v0 = 0
    · refine ⟨v0, hv0, sub_eq_zero.mp h⟩
    · refine ⟨ρ z v0 - v0, h, inv_sub_step (ρ z) (hz_step v0)⟩
  have hzr_comm : ∀ u : V, ρ z (ρ r u) = ρ r (ρ z u) := fun u => by
    calc
      ρ z (ρ r u) = ρ (z * r) u := by rw [map_mul]; rfl
      _ = ρ (r * z) u := by rw [hzr]
      _ = ρ r (ρ z u) := by rw [map_mul]; rfl
  have hr_step : ρ r (ρ r v1) = v1 := by
    calc
      ρ r (ρ r v1) = ρ (r * r) v1 := by rw [map_mul]; rfl
      _ = ρ z v1 := by rw [hr2]
      _ = v1 := hv1_z
  obtain ⟨v2, hv2_ne, hv2_z, hv2_r⟩ : ∃ v2 : V, v2 ≠ 0 ∧ ρ z v2 = v2 ∧ ρ r v2 = v2 := by
    by_cases h : ρ r v1 - v1 = 0
    · refine ⟨v1, hv1_ne, hv1_z, sub_eq_zero.mp h⟩
    · refine ⟨ρ r v1 - v1, h, ?_, inv_sub_step (ρ r) hr_step⟩
      rw [map_sub, hzr_comm, hv1_z]
  have hzs_comm : ∀ u : V, ρ z (ρ s u) = ρ s (ρ z u) := fun u => by
    calc
      ρ z (ρ s u) = ρ (z * s) u := by rw [map_mul]; rfl
      _ = ρ (s * z) u := by rw [hzs]
      _ = ρ s (ρ z u) := by rw [map_mul]; rfl
  have hrs_v2 : ρ r (ρ s v2) = ρ s v2 := by
    calc
      ρ r (ρ s v2) = ρ (r * s) v2 := by rw [map_mul]; rfl
      _ = ρ (r * s) (ρ z v2) := by rw [hv2_z]
      _ = ρ (r * s * z) v2 := (by rw [map_mul]; rfl : ρ (r * s * z) v2 = ρ (r * s) (ρ z v2)).symm
      _ = ρ (s * r) v2 := by rw [hsr]
      _ = ρ s (ρ r v2) := by rw [map_mul]; rfl
      _ = ρ s v2 := by rw [hv2_r]
  have hs_step : ρ s (ρ s v2) = v2 := by
    rcases hs2 with hs1 | hsz
    · calc
        ρ s (ρ s v2) = ρ (s * s) v2 := by rw [map_mul]; rfl
        _ = v2 := by rw [hs1, map_one]; rfl
    · calc
        ρ s (ρ s v2) = ρ (s * s) v2 := by rw [map_mul]; rfl
        _ = ρ z v2 := by rw [hsz]
        _ = v2 := hv2_z
  obtain ⟨v3, hv3_ne, hv3_r, hv3_s⟩ : ∃ v3 : V, v3 ≠ 0 ∧ ρ r v3 = v3 ∧ ρ s v3 = v3 := by
    by_cases h : ρ s v2 - v2 = 0
    · refine ⟨v2, hv2_ne, hv2_r, sub_eq_zero.mp h⟩
    · refine ⟨ρ s v2 - v2, h, ?_, inv_sub_step (ρ s) hs_step⟩
      rw [map_sub, hrs_v2, hv2_r]
  exact ⟨v3, hv3_ne, hgen v3 hv3_r hv3_s⟩

lemma unitriangularForm_aux {k G : Type} [Field k] [CharP k 2] [Group G]
    (r s z : G)
    (hz2 : z * z = 1) (hzr : z * r = r * z) (hzs : z * s = s * z)
    (hr2 : r * r = z) (hs2 : s * s = 1 ∨ s * s = z) (hsr : r * s * z = s * r)
    (hgen : ∀ (P : G → Prop), P 1 → (∀ x y, P x → P y → P (x * y)) → P r → P s → ∀ g, P g) :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), finrank k V = n →
      ∃ basis : Basis (Fin n) k V,
        ∀ g, Unitriangular (LinearMap.toMatrix basis basis (ρ g)) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ ρ hn
    refine ⟨basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin 0 => Fin.elim0 i)
      linearIndependent_empty_type (by simp [hn]), ?_⟩
    intro g
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro V _ _ _ ρ hn
    haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    have hgenV : ∀ v : V, ρ r v = v → ρ s v = v → ∀ g : G, ρ g v = v := by
      intro v hr hv g
      exact hgen (fun x => ρ x v = v) (by simp)
        (fun x y hx hy => by rw [map_mul]; change ρ x (ρ y v) = v; rw [hy, hx]) hr hv g
    obtain ⟨v0, hv0_ne, hv0_fix⟩ :=
      exists_fixed_ne_zero ρ r s z hz2 hzr hzs hr2 hs2 hsr hgenV
    let S : Submodule k V := Submodule.span k {v0}
    have hS : ∀ g : G, S ≤ Submodule.comap (ρ g) S := by
      intro g x hx
      rw [Submodule.mem_comap]
      rw [Submodule.mem_span_singleton] at hx ⊢
      rcases hx with ⟨c, rfl⟩
      exact ⟨c, by rw [map_smul, hv0_fix]⟩
    let ρQ : Representation k G (V ⧸ S) :=
      { toFun := fun g => S.mapQ S (ρ g) (hS g)
        map_one' := LinearMap.ext fun q => by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
          simp [Submodule.mapQ_apply]
        map_mul' := fun g h => LinearMap.ext fun q => by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
          simp [Submodule.mapQ_apply, map_mul] }
    have hfinQ : finrank k (V ⧸ S) = n := by
      have hadd := S.finrank_quotient_add_finrank
      have hS1 : finrank k S = 1 := finrank_span_singleton hv0_ne
      omega
    obtain ⟨bQ, hbQ⟩ := ih (V ⧸ S) ρQ hfinQ
    let u : Fin n → V := fun i => Classical.choose (Submodule.Quotient.mk_surjective S (bQ i))
    have hu : ∀ i, S.mkQ (u i) = bQ i :=
      fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective S (bQ i))
    let v : Fin (n + 1) → V := Fin.cons v0 u
    have hv_ind : LinearIndependent k v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      have hq : S.mkQ (c 0 • v 0 + ∑ i : Fin n, c (Fin.succ i) • v (Fin.succ i)) = 0 := by
        rw [hc, map_zero]
      have hv0_mk : S.mkQ (v 0) = 0 := by
        change S.mkQ v0 = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span rfl
      have hv_succ : ∀ i : Fin n, S.mkQ (v (Fin.succ i)) = bQ i := fun i => by
        change S.mkQ (u i) = bQ i
        exact hu i
      rw [map_add, map_smul, hv0_mk, smul_zero, zero_add, map_sum] at hq
      simp_rw [map_smul, hv_succ] at hq
      have hc_succ : ∀ i : Fin n, c (Fin.succ i) = 0 :=
        (Fintype.linearIndependent_iff.mp bQ.linearIndependent) (fun i => c (Fin.succ i)) hq
      have hc0 : c 0 • v0 = 0 := by
        simpa [v, hc_succ] using hc
      have hc0' : c 0 = 0 := (smul_eq_zero.mp hc0).resolve_right hv0_ne
      intro j
      refine Fin.cases hc0' hc_succ j
    let b : Basis (Fin (n + 1)) k V :=
      basisOfLinearIndependentOfCardEqFinrank hv_ind (by simp [hn])
    have hb_coe : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hv_ind (by simp [hn])
    have hb0 : b 0 = v0 := by rw [hb_coe]; rfl
    have hbu : ∀ i : Fin n, b (Fin.succ i) = u i := fun i => by rw [hb_coe]; rfl
    refine ⟨b, fun g => ?_⟩
    let A := LinearMap.toMatrix bQ bQ (ρQ g)
    have hA := hbQ g
    have h_col_zero : ∀ i : Fin (n + 1),
        LinearMap.toMatrix b b (ρ g) i 0 = if i = 0 then 1 else 0 := by
      intro i
      rw [LinearMap.toMatrix_apply, hb0, hv0_fix, ← hb0, b.repr_self, Finsupp.single_apply]
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, Ne.symm hi]
    have h_col_succ : ∀ j' : Fin n, ∃ c0 : k,
        ρ g (b (Fin.succ j')) = c0 • b 0 + ∑ i' : Fin n, A i' j' • b (Fin.succ i') := by
      intro j'
      have hq_eq : S.mkQ (ρ g (u j')) = S.mkQ (∑ i' : Fin n, A i' j' • u i') := by
        have h1 : S.mkQ (ρ g (u j')) = ρQ g (bQ j') := by
          change S.mkQ (ρ g (u j')) = S.mapQ S (ρ g) (hS g) (bQ j')
          rw [← hu j', Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
        have h2 : ρQ g (bQ j') = ∑ i' : Fin n, A i' j' • bQ i' := by
          rw [← bQ.sum_repr (ρQ g (bQ j'))]
          refine Finset.sum_congr rfl fun i' _ => ?_
          congr 1
          exact (LinearMap.toMatrix_apply bQ bQ (ρQ g) i' j').symm
        have h3 : S.mkQ (∑ i' : Fin n, A i' j' • u i') = ∑ i' : Fin n, A i' j' • bQ i' := by
          simp_rw [map_sum, map_smul, hu]
        rw [h1, h2, h3]
      have hmem : ρ g (u j') - ∑ i' : Fin n, A i' j' • u i' ∈ S := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change S.mkQ (ρ g (u j') - ∑ i' : Fin n, A i' j' • u i') = 0
        rw [map_sub, hq_eq, sub_self]
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c0, hc0⟩
      refine ⟨c0, ?_⟩
      rw [hbu j', hb0]
      simp_rw [hbu]
      exact eq_add_of_sub_eq hc0.symm
    have h_entry_succ : ∀ i' j' : Fin n,
        LinearMap.toMatrix b b (ρ g) (Fin.succ i') (Fin.succ j') = A i' j' := by
      intro i' j'
      obtain ⟨c0, hc0⟩ := h_col_succ j'
      rw [LinearMap.toMatrix_apply, hc0, map_add, map_smul, map_sum, b.repr_self]
      simp_rw [map_smul, b.repr_self]
      simp [Finsupp.single_apply, Fin.succ_ne_zero]
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [h_col_zero]
      · intro i'
        rw [h_entry_succ]
        exact hA.1 i'
    · intro i j hji
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · have hi0 : i ≠ 0 := ne_of_gt hji
        simp [h_col_zero, hi0]
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · simp at hji
        · rw [h_entry_succ]
          exact hA.2 i' j' (Fin.succ_lt_succ_iff.mp hji)

lemma shear_mul {k : Type} [Field k] (x y : k) : shear x * shear y = shear (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma shear_zero {k : Type} [Field k] : shear (0 : k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear]

lemma unitriangular_two_eq_shear {k : Type} [Field k] (A : Matrix (Fin 2) (Fin 2) k)
    (hA : Unitriangular A) : A = shear (A 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact hA.1 0
  · rfl
  · exact hA.2 1 0 (by decide)
  · exact hA.1 1

lemma dimTwoNormalForms_of_gen {k G : Type} [Field k] [CharP k 2] [Group G] (r s : G)
    (hUF : UnitriangularForm k G)
    (h2 : ∀ a b : k, ∃ ρ : Representation k G (Fin 2 → k), HasDimTwoForm ρ r s a b)
    (hgen : ∀ (P : G → Prop), P 1 → (∀ x y, P x → P y → P (x * y)) → P r → P s → ∀ g, P g) :
    DimTwoNormalForms k G r s := by
  refine ⟨?_, h2, ?_, ?_⟩
  · intro ρ
    obtain ⟨b0, hb0⟩ := hUF (Fin 2 → k) ρ
    let eFin : Fin (finrank k (Fin 2 → k)) ≃ Fin 2 := finCongr (Module.finrank_fin_fun k)
    let b : Basis (Fin 2) k (Fin 2 → k) := b0.reindex eFin
    have hb : ∀ g, Unitriangular (LinearMap.toMatrix b b (ρ g)) := by
      intro g
      have hbg : ∀ i j, LinearMap.toMatrix b b (ρ g) i j =
          LinearMap.toMatrix b0 b0 (ρ g) (eFin.symm i) (eFin.symm j) := fun i j => by
        simp [LinearMap.toMatrix_apply, b, Basis.reindex_apply, Basis.repr_reindex]
      refine ⟨fun i => ?_, fun i j hji => ?_⟩
      · rw [hbg]
        exact (hb0 g).1 (eFin.symm i)
      · rw [hbg]
        exact (hb0 g).2 (eFin.symm i) (eFin.symm j) (by change (eFin.symm j).val < (eFin.symm i).val; exact hji)
    let f : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) := b.equivFun
    let σ : Representation k G (Fin 2 → k) :=
      { toFun := fun g => f.toLinearMap ∘ₗ ρ g ∘ₗ f.symm.toLinearMap
        map_one' := by
          ext v i
          simp
        map_mul' := fun g h => by
          ext v i
          simp [map_mul] }
    have hσ : ∀ g, LinearMap.toMatrix' (σ g) = LinearMap.toMatrix b b (ρ g) := fun g => by
      rfl
    have hσ_r : LinearMap.toMatrix' (σ r) = shear ((LinearMap.toMatrix' (σ r)) 0 1) :=
      unitriangular_two_eq_shear _ (by rw [hσ]; exact hb r)
    have hσ_s : LinearMap.toMatrix' (σ s) = shear ((LinearMap.toMatrix' (σ s)) 0 1) :=
      unitriangular_two_eq_shear _ (by rw [hσ]; exact hb s)
    refine ⟨(LinearMap.toMatrix' (σ r)) 0 1, (LinearMap.toMatrix' (σ s)) 0 1, σ,
      ⟨hσ_r, hσ_s⟩, f, fun g v => ?_⟩
    simp [σ]
  · intro ρ a b ⟨hr, hs⟩
    constructor
    · intro hInd
      by_contra hab
      rw [not_or, not_ne_iff, not_ne_iff] at hab
      rcases hab with ⟨ha0, hb0⟩
      have hρr1 : ρ r = 1 := by
        apply LinearMap.toMatrix'.injective
        rw [hr, ha0, shear_zero, LinearMap.toMatrix'_one]
      have hρs1 : ρ s = 1 := by
        apply LinearMap.toMatrix'.injective
        rw [hs, hb0, shear_zero, LinearMap.toMatrix'_one]
      have hρall : ∀ g, ρ g = 1 := hgen (fun g => ρ g = 1) (map_one ρ)
        (fun x y hx hy => by rw [map_mul, hx, hy, mul_one]) hρr1 hρs1
      let E : Module.End k (Fin 2 → k) := Matrix.toLin' !![(1 : k), 0; 0, 0]
      have hEE : E * E = E := by
        apply LinearMap.toMatrix'.injective
        rw [LinearMap.toMatrix'_mul]
        simp only [E, LinearMap.toMatrix'_toLin']
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hComm : ∀ g, Commute E (ρ g) := fun g => by
        rw [hρall g]
        exact Commute.one_right E
      rcases hInd E hEE hComm with hE0 | hE1
      · have hM := congrArg LinearMap.toMatrix' hE0
        simp only [E, LinearMap.toMatrix'_toLin', map_zero] at hM
        have h00 := congrFun (congrFun hM 0) 0
        simp at h00
      · have hM := congrArg LinearMap.toMatrix' hE1
        simp only [E, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_one] at hM
        have h11 := congrFun (congrFun hM 1) 1
        simp at h11
    · intro hab E hEE hComm
      let M := LinearMap.toMatrix' E
      have hMM : M * M = M := by
        simpa [M, LinearMap.toMatrix'_mul] using congrArg LinearMap.toMatrix' hEE
      have hMc : ∀ c : k, (c = a ∨ c = b) → M * shear c = shear c * M := by
        intro c hc
        rcases hc with rfl | rfl
        · have := congrArg LinearMap.toMatrix' (hComm r).eq
          simpa [M, LinearMap.toMatrix'_mul, hr] using this
        · have := congrArg LinearMap.toMatrix' (hComm s).eq
          simpa [M, LinearMap.toMatrix'_mul, hs] using this
      have h10_00_11 : M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
        have step : ∀ c : k, c ≠ 0 → (c = a ∨ c = b) → M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
          intro c hc0 hc
          have hM := hMc c hc
          have e11 := congrFun (congrFun hM 1) 1
          have e01 := congrFun (congrFun hM 0) 1
          simp only [Matrix.mul_apply, Fin.sum_univ_two, shear, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e11 e01
          have hm10 : M 1 0 = 0 := by
            have hmul : M 1 0 * c = 0 := by
              have : M 1 0 * c + M 1 1 * 1 = 0 * M 0 1 + 1 * M 1 1 := e11
              simpa using this
            exact (mul_eq_zero.mp hmul).resolve_right hc0
          have hm00 : M 0 0 = M 1 1 := by
            have hmul : M 0 0 * c = c * M 1 1 := by
              have : M 0 0 * c + M 0 1 * 1 = 1 * M 0 1 + c * M 1 1 := e01
              simpa [add_comm] using this
            rw [mul_comm (M 0 0) c] at hmul
            exact mul_left_cancel₀ hc0 hmul
          exact ⟨hm10, hm00⟩
        rcases hab with ha | hb
        · exact step a ha (Or.inl rfl)
        · exact step b hb (Or.inr rfl)
      rcases h10_00_11 with ⟨hM10, hM0011⟩
      have hM01 : M 0 1 = 0 := by
        have e01 := congrFun (congrFun hMM 0) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two] at e01
        rw [← hM0011, mul_comm (M 0 1) (M 0 0)] at e01
        have hsum : M 0 0 * M 0 1 + M 0 0 * M 0 1 = 0 := CharTwo.add_self_eq_zero _
        rw [hsum] at e01
        exact e01.symm
      have hM00_sq : M 0 0 * M 0 0 = M 0 0 := by
        have e00 := congrFun (congrFun hMM 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hM10, mul_zero, add_zero] at e00
        exact e00
      have hM00_01 : M 0 0 = 0 ∨ M 0 0 = 1 := by
        have hfac : M 0 0 * (M 0 0 - 1) = 0 := by
          rw [mul_sub, mul_one, hM00_sq, sub_self]
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases hM00_01 with h0 | h1
      · left
        apply LinearMap.toMatrix'.injective
        rw [map_zero]
        change M = 0
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h0, hM01, hM10, ← hM0011]
      · right
        apply LinearMap.toMatrix'.injective
        rw [LinearMap.toMatrix'_one]
        change M = 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h1, hM01, hM10, ← hM0011]
  · intro ρ σ a b a' b' ⟨hr, hs⟩ ⟨hr', hs'⟩
    constructor
    · rintro ⟨f, hf⟩
      let F := LinearMap.toMatrix' f.toLinearMap
      let Ginv := LinearMap.toMatrix' f.symm.toLinearMap
      have hFG_lin : f.toLinearMap.comp f.symm.toLinearMap = 1 := by
        ext v; simp
      have hGF_lin : f.symm.toLinearMap.comp f.toLinearMap = 1 := by
        ext v; simp
      have hFG : F * Ginv = 1 := by
        rw [← LinearMap.toMatrix'_comp, hFG_lin, LinearMap.toMatrix'_one]
      have hGF : Ginv * F = 1 := by
        rw [← LinearMap.toMatrix'_comp, hGF_lin, LinearMap.toMatrix'_one]
      have hcomm : ∀ x x' : k, (x = a ∧ x' = a' ∨ x = b ∧ x' = b') → F * shear x = shear x' * F := by
        intro x x' hxx
        have hfg : ∀ g, f.toLinearMap.comp (ρ g) = (σ g).comp f.toLinearMap := fun g =>
          LinearMap.ext fun v => hf g v
        rcases hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := congrArg LinearMap.toMatrix' (hfg r)
          simpa [F, LinearMap.toMatrix'_comp, hr, hr'] using this
        · have := congrArg LinearMap.toMatrix' (hfg s)
          simpa [F, LinearMap.toMatrix'_comp, hs, hs'] using this
      have heq_entries : ∀ x x' : k, (x = a ∧ x' = a' ∨ x = b ∧ x' = b') →
          F 1 0 * x = 0 ∧ x' * F 1 0 = 0 ∧ F 0 0 * x = x' * F 1 1 := by
        intro x x' hxx
        have hM := hcomm x x' hxx
        have e00 := congrFun (congrFun hM 0) 0
        have e11 := congrFun (congrFun hM 1) 1
        have e01 := congrFun (congrFun hM 0) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, shear, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e00 e11 e01
        refine ⟨?_, ?_, ?_⟩
        · simpa using e11
        · simpa using e00.symm
        · simpa [add_comm] using e01
      obtain ⟨ha10, ha'10, ha0011⟩ := heq_entries a a' (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨hb10, hb'10, hb0011⟩ := heq_entries b b' (Or.inr ⟨rfl, rfl⟩)
      by_cases h10 : F 1 0 = 0
      · have hF11 : F 1 1 ≠ 0 := by
          have e11 := congrFun (congrFun hFG 1) 1
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, h10,
            zero_mul, zero_add] at e11
          exact left_ne_zero_of_mul_eq_one e11
        have hF00 : F 0 0 ≠ 0 := by
          have e00 := congrFun (congrFun hGF 0) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, h10,
            mul_zero, add_zero] at e00
          exact right_ne_zero_of_mul_eq_one e00
        refine ⟨F 0 0 * (F 1 1)⁻¹, mul_ne_zero hF00 (inv_ne_zero hF11), ?_, ?_⟩
        · rw [mul_assoc, mul_comm (F 1 1)⁻¹ a, ← mul_assoc, ha0011, mul_assoc,
            mul_inv_cancel₀ hF11, mul_one]
        · rw [mul_assoc, mul_comm (F 1 1)⁻¹ b, ← mul_assoc, hb0011, mul_assoc,
            mul_inv_cancel₀ hF11, mul_one]
      · have ha0 : a = 0 := (mul_eq_zero.mp ha10).resolve_left h10
        have ha'0 : a' = 0 := (mul_eq_zero.mp ha'10).resolve_right h10
        have hb0 : b = 0 := (mul_eq_zero.mp hb10).resolve_left h10
        have hb'0 : b' = 0 := (mul_eq_zero.mp hb'10).resolve_right h10
        refine ⟨1, one_ne_zero, ?_, ?_⟩ <;> simp [ha0, ha'0, hb0, hb'0]
    · rintro ⟨c, hc, rfl, rfl⟩
      let f : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) :=
        { toFun := fun v => ![c * v 0, v 1]
          map_add' := fun u v => by
            ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun t v => by
            ext i; fin_cases i <;> simp [mul_left_comm]
          invFun := fun v => ![c⁻¹ * v 0, v 1]
          left_inv := fun v => by
            ext i; fin_cases i <;> simp [hc]
          right_inv := fun v => by
            ext i; fin_cases i <;> simp [hc] }
      have hf_mat : LinearMap.toMatrix' f.toLinearMap = !![c, 0; 0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [f, LinearMap.toMatrix'_apply]
      have hf_gen : ∀ g v, f (ρ g v) = σ g (f v) := by
        have hstep : ∀ (g : G), (∀ v, f (ρ g v) = σ g (f v)) ↔
            f.toLinearMap ∘ₗ ρ g = σ g ∘ₗ f.toLinearMap := fun g =>
          ⟨fun h => LinearMap.ext h, fun h v => LinearMap.congr_fun h v⟩
        refine hgen (fun g => ∀ v, f (ρ g v) = σ g (f v)) (fun v => by simp) ?_ ?_ ?_
        · intro x y hx hy v
          rw [map_mul, map_mul]
          change f (ρ x (ρ y v)) = σ x (σ y (f v))
          rw [hx, hy]
        · rw [hstep r]
          apply LinearMap.toMatrix'.injective
          rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hf_mat, hr, hr']
          ext i j
          fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_two]
        · rw [hstep s]
          apply LinearMap.toMatrix'.injective
          rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hf_mat, hs, hs']
          ext i j
          fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_two]
      exact ⟨f, hf_gen⟩

lemma parity_ite {k : Type} [Field k] [CharP k 2] (a : k) (P Q : Prop)
    [Decidable P] [Decidable Q] [Decidable (P ↔ Q)] :
    (if (P ↔ Q) then (0 : k) else a) = (if P then (0 : k) else a) + (if Q then (0 : k) else a) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, CharTwo.add_self_eq_zero]

lemma zmod4_parity_add {k : Type} [Field k] [CharP k 2] (a : k) (i j : ZMod 4) :
    (if (i + j).val % 2 = 0 then (0 : k) else a) =
      (if i.val % 2 = 0 then (0 : k) else a) + (if j.val % 2 = 0 then (0 : k) else a) := by
  have h : ((i + j).val % 2 = 0) ↔ (i.val % 2 = 0 ↔ j.val % 2 = 0) := by
    fin_cases i <;> fin_cases j <;> decide
  simp only [h]
  exact parity_ite a (i.val % 2 = 0) (j.val % 2 = 0)

lemma zmod4_parity_sub {k : Type} [Field k] [CharP k 2] (a : k) (i j : ZMod 4) :
    (if (j - i).val % 2 = 0 then (0 : k) else a) =
      (if i.val % 2 = 0 then (0 : k) else a) + (if j.val % 2 = 0 then (0 : k) else a) := by
  have h : ((j - i).val % 2 = 0) ↔ (i.val % 2 = 0 ↔ j.val % 2 = 0) := by
    fin_cases i <;> fin_cases j <;> decide
  simp only [h]
  exact parity_ite a (i.val % 2 = 0) (j.val % 2 = 0)

lemma zmod22_parity_add {k : Type} [Field k] [CharP k 2] (a : k) (i j : ZMod (2 * 2)) :
    (if (i + j).val % 2 = 0 then (0 : k) else a) =
      (if i.val % 2 = 0 then (0 : k) else a) + (if j.val % 2 = 0 then (0 : k) else a) := by
  have h : ((i + j).val % 2 = 0) ↔ (i.val % 2 = 0 ↔ j.val % 2 = 0) := by
    fin_cases i <;> fin_cases j <;> decide
  simp only [h]
  exact parity_ite a (i.val % 2 = 0) (j.val % 2 = 0)

lemma zmod22_parity_sub {k : Type} [Field k] [CharP k 2] (a : k) (i j : ZMod (2 * 2)) :
    (if (j - i).val % 2 = 0 then (0 : k) else a) =
      (if i.val % 2 = 0 then (0 : k) else a) + (if j.val % 2 = 0 then (0 : k) else a) := by
  have h : ((j - i).val % 2 = 0) ↔ (i.val % 2 = 0 ↔ j.val % 2 = 0) := by
    fin_cases i <;> fin_cases j <;> decide
  simp only [h]
  exact parity_ite a (i.val % 2 = 0) (j.val % 2 = 0)

lemma zmod22_parity_two_add_sub {k : Type} [Field k] [CharP k 2] (a : k) (i j : ZMod (2 * 2)) :
    (if ((2 : ZMod (2 * 2)) + j - i).val % 2 = 0 then (0 : k) else a) =
      (if i.val % 2 = 0 then (0 : k) else a) + (if j.val % 2 = 0 then (0 : k) else a) := by
  have h : (((2 : ZMod (2 * 2)) + j - i).val % 2 = 0) ↔ (i.val % 2 = 0 ↔ j.val % 2 = 0) := by
    fin_cases i <;> fin_cases j <;> decide
  simp only [h]
  exact parity_ite a (i.val % 2 = 0) (j.val % 2 = 0)

lemma dihedral_gen (P : DihedralGroup 4 → Prop)
    (h1 : P 1) (hmul : ∀ x y, P x → P y → P (x * y))
    (hr : P (DihedralGroup.r 1)) (hs : P (DihedralGroup.sr 0)) :
    ∀ g, P g := by
  have hr2 : P (DihedralGroup.r 2) := by
    have : DihedralGroup.r (2 : ZMod 4) = DihedralGroup.r 1 * DihedralGroup.r 1 := by
      rw [DihedralGroup.r_mul_r]; rfl
    rw [this]; exact hmul _ _ hr hr
  have hr3 : P (DihedralGroup.r 3) := by
    have : DihedralGroup.r (3 : ZMod 4) = DihedralGroup.r 2 * DihedralGroup.r 1 := by
      rw [DihedralGroup.r_mul_r]; rfl
    rw [this]; exact hmul _ _ hr2 hr
  have hr_all : ∀ i : ZMod 4, P (DihedralGroup.r i) := by
    intro i
    fin_cases i
    · exact h1
    · exact hr
    · exact hr2
    · exact hr3
  intro g
  cases g with
  | r i => exact hr_all i
  | sr i =>
    have : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    rw [this]
    exact hmul _ _ hs (hr_all i)

lemma quaternion_gen (P : QuaternionGroup 2 → Prop)
    (h1 : P 1) (hmul : ∀ x y, P x → P y → P (x * y))
    (hr : P (QuaternionGroup.a 1)) (hs : P (QuaternionGroup.xa 0)) :
    ∀ g, P g := by
  have hr2 : P (QuaternionGroup.a 2) := by
    have : QuaternionGroup.a (2 : ZMod (2 * 2)) = QuaternionGroup.a 1 * QuaternionGroup.a 1 := by
      rw [QuaternionGroup.a_mul_a]; rfl
    rw [this]; exact hmul _ _ hr hr
  have hr3 : P (QuaternionGroup.a 3) := by
    have : QuaternionGroup.a (3 : ZMod (2 * 2)) = QuaternionGroup.a 2 * QuaternionGroup.a 1 := by
      rw [QuaternionGroup.a_mul_a]; rfl
    rw [this]; exact hmul _ _ hr2 hr
  have hr_all : ∀ i : ZMod (2 * 2), P (QuaternionGroup.a i) := by
    intro i
    fin_cases i
    · exact h1
    · exact hr
    · exact hr2
    · exact hr3
  intro g
  cases g with
  | a i => exact hr_all i
  | xa i =>
    have : QuaternionGroup.xa i = QuaternionGroup.xa 0 * QuaternionGroup.a i := by
      rw [QuaternionGroup.xa_mul_a, zero_add]
    rw [this]
    exact hmul _ _ hs (hr_all i)

def shearRep {k G : Type} [Field k] [Group G] (χ : G → k)
    (hχ1 : χ 1 = 0) (hχ_mul : ∀ x y, χ (x * y) = χ x + χ y) :
    Representation k G (Fin 2 → k) where
  toFun g := Matrix.toLin' (shear (χ g))
  map_one' := by
    rw [hχ1, shear_zero]
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_one]
  map_mul' x y := by
    rw [hχ_mul, ← shear_mul]
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_mul,
      LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']

lemma dihedral_hasDimTwoForm (k : Type) [Field k] [CharP k 2] (a b : k) :
    ∃ ρ : Representation k (DihedralGroup 4) (Fin 2 → k),
      HasDimTwoForm ρ (DihedralGroup.r 1) (DihedralGroup.sr 0) a b := by
  let χ : DihedralGroup 4 → k := fun g => match g with
    | DihedralGroup.r i => if i.val % 2 = 0 then 0 else a
    | DihedralGroup.sr i => b + if i.val % 2 = 0 then 0 else a
  have h1 : (1 : DihedralGroup 4) = DihedralGroup.r 0 := rfl
  have hval0 : (0 : ZMod 4).val = 0 := by decide
  have hval1 : (1 : ZMod 4).val = 1 := by decide
  have hχ1 : χ 1 = 0 := by
    rw [h1]
    change (if (0 : ZMod 4).val % 2 = 0 then 0 else a) = 0
    simp [hval0]
  have hχ_mul : ∀ x y : DihedralGroup 4, χ (x * y) = χ x + χ y := by
    intro x y
    cases x with
    | r i =>
      cases y with
      | r j =>
        rw [DihedralGroup.r_mul_r]
        exact zmod4_parity_add a i j
      | sr j =>
        rw [DihedralGroup.r_mul_sr]
        change b + (if (j - i).val % 2 = 0 then 0 else a) =
          (if i.val % 2 = 0 then 0 else a) + (b + if j.val % 2 = 0 then 0 else a)
        rw [zmod4_parity_sub a i j]
        abel
    | sr i =>
      cases y with
      | r j =>
        rw [DihedralGroup.sr_mul_r]
        change b + (if (i + j).val % 2 = 0 then 0 else a) =
          (b + if i.val % 2 = 0 then 0 else a) + (if j.val % 2 = 0 then 0 else a)
        rw [zmod4_parity_add a i j, add_assoc]
      | sr j =>
        rw [DihedralGroup.sr_mul_sr]
        change (if (j - i).val % 2 = 0 then 0 else a) =
          (b + if i.val % 2 = 0 then 0 else a) + (b + if j.val % 2 = 0 then 0 else a)
        rw [zmod4_parity_sub a i j]
        have hbb : b + b = 0 := CharTwo.add_self_eq_zero b
        calc
          (if i.val % 2 = 0 then 0 else a) + (if j.val % 2 = 0 then 0 else a)
              = (b + b) + (if i.val % 2 = 0 then 0 else a) +
                (if j.val % 2 = 0 then 0 else a) := by rw [hbb, zero_add]
          _ = (b + if i.val % 2 = 0 then 0 else a) + (b + if j.val % 2 = 0 then 0 else a) := by abel
  refine ⟨shearRep χ hχ1 hχ_mul, ?_, ?_⟩
  · simp [shearRep, χ, LinearMap.toMatrix'_toLin', hval1]
  · simp [shearRep, χ, LinearMap.toMatrix'_toLin', hval0]

lemma quaternion_hasDimTwoForm (k : Type) [Field k] [CharP k 2] (a b : k) :
    ∃ ρ : Representation k (QuaternionGroup 2) (Fin 2 → k),
      HasDimTwoForm ρ (QuaternionGroup.a 1) (QuaternionGroup.xa 0) a b := by
  let χ : QuaternionGroup 2 → k := fun g => match g with
    | QuaternionGroup.a i => if i.val % 2 = 0 then 0 else a
    | QuaternionGroup.xa i => b + if i.val % 2 = 0 then 0 else a
  have h1 : (1 : QuaternionGroup 2) = QuaternionGroup.a 0 := rfl
  have hval0 : (0 : ZMod (2 * 2)).val = 0 := by decide
  have hval1 : (1 : ZMod (2 * 2)).val = 1 := by decide
  have hχ1 : χ 1 = 0 := by
    rw [h1]
    change (if (0 : ZMod (2 * 2)).val % 2 = 0 then 0 else a) = 0
    simp [hval0]
  have hχ_mul : ∀ x y : QuaternionGroup 2, χ (x * y) = χ x + χ y := by
    intro x y
    cases x with
    | a i =>
      cases y with
      | a j =>
        rw [QuaternionGroup.a_mul_a]
        exact zmod22_parity_add a i j
      | xa j =>
        rw [QuaternionGroup.a_mul_xa]
        change b + (if (j - i).val % 2 = 0 then 0 else a) =
          (if i.val % 2 = 0 then 0 else a) + (b + if j.val % 2 = 0 then 0 else a)
        rw [zmod22_parity_sub a i j]
        abel
    | xa i =>
      cases y with
      | a j =>
        rw [QuaternionGroup.xa_mul_a]
        change b + (if (i + j).val % 2 = 0 then 0 else a) =
          (b + if i.val % 2 = 0 then 0 else a) + (if j.val % 2 = 0 then 0 else a)
        rw [zmod22_parity_add a i j, add_assoc]
      | xa j =>
        rw [QuaternionGroup.xa_mul_xa]
        change (if ((2 : ZMod (2 * 2)) + j - i).val % 2 = 0 then 0 else a) =
          (b + if i.val % 2 = 0 then 0 else a) + (b + if j.val % 2 = 0 then 0 else a)
        rw [zmod22_parity_two_add_sub a i j]
        have hbb : b + b = 0 := CharTwo.add_self_eq_zero b
        calc
          (if i.val % 2 = 0 then 0 else a) + (if j.val % 2 = 0 then 0 else a)
              = (b + b) + (if i.val % 2 = 0 then 0 else a) +
                (if j.val % 2 = 0 then 0 else a) := by rw [hbb, zero_add]
          _ = (b + if i.val % 2 = 0 then 0 else a) + (b + if j.val % 2 = 0 then 0 else a) := by abel
  refine ⟨shearRep χ hχ1 hχ_mul, ?_, ?_⟩
  · simp [shearRep, χ, LinearMap.toMatrix'_toLin', hval1]
  · simp [shearRep, χ, LinearMap.toMatrix'_toLin', hval0]

end OMA.P_mo_185597

theorem OMA.solution : type_of% @OMA.S_mo_185597.main := by
  intro k _ _
  have hUF_D : UnitriangularForm k (DihedralGroup 4) := by
    intro V _ _ _ ρ
    exact OMA.P_mo_185597.unitriangularForm_aux
      (DihedralGroup.r 1) (DihedralGroup.sr 0) (DihedralGroup.r 2)
      (by rw [DihedralGroup.r_mul_r]; rfl)
      (by rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r]; rfl)
      (by rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; rfl)
      (by rw [DihedralGroup.r_mul_r]; rfl)
      (Or.inl (DihedralGroup.sr_mul_self 0))
      (by
        rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_r]
        rfl)
      OMA.P_mo_185597.dihedral_gen
      (Module.finrank k V) V ρ rfl
  have hUF_Q : UnitriangularForm k (QuaternionGroup 2) := by
    intro V _ _ _ ρ
    exact OMA.P_mo_185597.unitriangularForm_aux
      (QuaternionGroup.a 1) (QuaternionGroup.xa 0) (QuaternionGroup.a 2)
      (by rw [QuaternionGroup.a_mul_a]; rfl)
      (by rw [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a]; rfl)
      (by rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]; rfl)
      (by rw [QuaternionGroup.a_mul_a]; rfl)
      (Or.inr (by rw [QuaternionGroup.xa_mul_xa]; rfl))
      (by
        rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_a]
        rfl)
      OMA.P_mo_185597.quaternion_gen
      (Module.finrank k V) V ρ rfl
  refine ⟨⟨hUF_D, ?_⟩, ⟨hUF_Q, ?_⟩⟩
  · exact OMA.P_mo_185597.dimTwoNormalForms_of_gen
      (DihedralGroup.r 1) (DihedralGroup.sr 0)
      hUF_D (OMA.P_mo_185597.dihedral_hasDimTwoForm k) OMA.P_mo_185597.dihedral_gen
  · exact OMA.P_mo_185597.dimTwoNormalForms_of_gen
      (QuaternionGroup.a 1) (QuaternionGroup.xa 0)
      hUF_Q (OMA.P_mo_185597.quaternion_hasDimTwoForm k) OMA.P_mo_185597.quaternion_gen
