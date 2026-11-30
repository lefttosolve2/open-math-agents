import OMAStatements.S_mo_513409

/-!
Every real-representable finite matroid is representable over the real algebraic numbers.
-/

namespace MO513409

open OMA.S_mo_513409

section Step1

lemma linearIndepOn_iff_exists_det_ne_zero {K : Type*} [Field K] {n r : ℕ}
    (v : Fin n → Fin r → K) (I : Finset (Fin n)) :
    LinearIndepOn K v (I : Set (Fin n)) ↔
      ∃ f : Fin I.card ↪ Fin r,
        (Matrix.of (fun (a b : Fin I.card) => v (I.equivFin.symm a).1 (f b))).det ≠ 0 := by
  let eI : Fin I.card ≃ I := I.equivFin.symm
  constructor
  · intro hli
    let cols : Fin r → (Fin I.card → K) := fun j a => v (eI a).1 j
    have hspan : Submodule.span K (Set.range cols) = ⊤ := by
      by_contra hneq
      let S := Submodule.span K (Set.range cols)
      obtain ⟨U, hU⟩ := Submodule.exists_isCompl S
      have hUne : U ≠ ⊥ := fun h => hneq (by simpa [S, h] using hU.sup_eq_top)
      obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
      let B := Module.Basis.ofVectorSpace K U
      have hu_ne : (⟨u, huU⟩ : U) ≠ 0 := by simpa using hu0
      have hrepr_ne : B.repr ⟨u, huU⟩ ≠ 0 := fun h => hu_ne (B.repr.injective (by simpa using h))
      obtain ⟨b, hb⟩ : ∃ b, B.repr ⟨u, huU⟩ b ≠ 0 := by
        by_contra h
        push Not at h
        exact hrepr_ne (Finsupp.ext h)
      let pU : (Fin I.card → K) →ₗ[K] ↥U := U.projectionOnto S hU.symm
      let φ : (Fin I.card → K) →ₗ[K] K := (B.coord b).comp pU
      have hφ_u : φ u ≠ 0 := by
        simp only [φ, pU, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hU.symm ⟨u, huU⟩]
        exact hb
      have hφ_cols : ∀ j : Fin r, φ (cols j) = 0 := by
        intro j
        have hjS : cols j ∈ S := Submodule.subset_span (Set.mem_range_self j)
        simp only [φ, pU, LinearMap.comp_apply, Submodule.projectionOnto_apply_right hU.symm ⟨cols j, hjS⟩,
          map_zero]
      let c : I → K := fun x => φ (Pi.single (eI.symm x) 1)
      have hc_sum : ∑ x : I, c x • v x.1 = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hsum_cols : cols j = ∑ a : Fin I.card, (v (eI a).1 j) • Pi.single a (1 : K) := by
          ext b'
          simp [cols, Finset.sum_apply, Pi.single_apply]
        have h0 := hφ_cols j
        rw [hsum_cols, map_sum] at h0
        simp only [map_smul, smul_eq_mul] at h0
        rw [← eI.sum_comp (fun x : I => c x * v x.1 j)]
        convert h0 using 1
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [c, mul_comm]
      have hc0 := Fintype.linearIndependent_iff.mp hli.linearIndependent c hc_sum
      have hφ0 : φ = 0 := by
        ext a
        change φ (Pi.single a 1) = 0
        rw [← hc0 (eI a)]
        dsimp only [c]
        rw [eI.symm_apply_apply]
      rw [hφ0] at hφ_u
      exact hφ_u rfl
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range cols)
    rw [hspan] at hs_span
    have : Finite s := (Set.finite_range cols).subset hs_sub
    let _ : Fintype s := Fintype.ofFinite s
    let b : Module.Basis s K (Fin I.card → K) :=
      Module.Basis.mk hs_li (by simpa [Subtype.range_coe] using hs_span.symm.le)
    have hcard_s : Fintype.card s = I.card := by
      have := Module.finrank_eq_card_basis b
      simpa using this.symm
    let eS : Fin I.card ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    have hchoose : ∀ a : Fin I.card, ∃ j : Fin r, cols j = (eS a).1 := fun a => hs_sub (eS a).2
    choose f hf using hchoose
    have hf_inj : Function.Injective f := by
      intro a₁ a₂ hfa
      have heq : (eS a₁).1 = (eS a₂).1 := by rw [← hf a₁, ← hf a₂, hfa]
      exact eS.injective (Subtype.ext heq)
    refine ⟨⟨f, hf_inj⟩, ?_⟩
    let M_sub : Matrix (Fin I.card) (Fin I.card) K :=
      Matrix.of (fun a b => v (eI a).1 (f b))
    have hcols_li : LinearIndependent K (fun j : Fin I.card => fun a : Fin I.card => M_sub a j) := by
      have h1 : (fun j : Fin I.card => fun a : Fin I.card => M_sub a j) =
          (fun j : Fin I.card => b (eS j)) := by
        ext j a
        simp [M_sub, b, ← hf j, cols]
      rw [h1]
      exact b.linearIndependent.comp eS eS.injective
    by_contra hdet
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hsum_zero : ∑ j : Fin I.card, u j • (fun a : Fin I.card => M_sub a j) = 0 := by
      ext a
      have := congrFun hu_mul a
      simpa [M_sub, Matrix.mulVec, dotProduct, mul_comm] using this
    have hu0 := Fintype.linearIndependent_iff.mp hcols_li u hsum_zero
    apply hu_ne
    ext j
    exact hu0 j
  · rintro ⟨f, hdet⟩
    rw [LinearIndepOn, Fintype.linearIndependent_iff]
    intro c hc x
    let M_sub : Matrix (Fin I.card) (Fin I.card) K :=
      Matrix.of (fun a b => v (eI a).1 (f b))
    let u : Fin I.card → K := fun a => c (eI a)
    have hvecMul : Matrix.vecMul u M_sub = 0 := by
      ext b
      simp only [Matrix.vecMul, dotProduct, M_sub, Matrix.of_apply, Pi.zero_apply, u]
      rw [eI.sum_comp (fun y : I => c y * v y.1 (f b))]
      have hfb := congrFun hc (f b)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hfb
    have hinv := congrArg (fun w => Matrix.vecMul w M_sub⁻¹) hvecMul
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.vecMul_one, Matrix.zero_vecMul] at hinv
    have hcx := congrFun hinv (eI.symm x)
    simpa [u] using hcx

end Step1

section Step2

def AlgIndep {α : Type*} (a : α → ℝ) (S : Finset α) : Prop :=
  Function.Injective (MvPolynomial.aeval (fun j : S => a j.1) : MvPolynomial S ℚ → ℝ)

lemma algIndep_empty {α : Type*} (a : α → ℝ) : AlgIndep a ∅ := by
  intro P₁ P₂ hP
  let e : MvPolynomial (∅ : Finset α) ℚ ≃ₐ[ℚ] ℚ := MvPolynomial.isEmptyAlgEquiv ℚ _
  have h1 : P₁ = algebraMap ℚ (MvPolynomial (∅ : Finset α) ℚ) (e P₁) := by
    calc P₁ = e.symm (e P₁) := (e.symm_apply_apply P₁).symm
      _ = e.symm (algebraMap ℚ ℚ (e P₁)) := rfl
      _ = algebraMap ℚ (MvPolynomial (∅ : Finset α) ℚ) (e P₁) := e.symm.commutes (e P₁)
  have h2 : P₂ = algebraMap ℚ (MvPolynomial (∅ : Finset α) ℚ) (e P₂) := by
    calc P₂ = e.symm (e P₂) := (e.symm_apply_apply P₂).symm
      _ = e.symm (algebraMap ℚ ℚ (e P₂)) := rfl
      _ = algebraMap ℚ (MvPolynomial (∅ : Finset α) ℚ) (e P₂) := e.symm.commutes (e P₂)
  rw [h1, h2, AlgHom.commutes, AlgHom.commutes] at hP
  have hq : e P₁ = e P₂ := (algebraMap ℚ ℝ).injective hP
  exact e.injective hq

lemma mem_adjoin_range_iff_exists_div {ι : Type*} (t : ι → ℝ)
    (x : ℝ) :
    x ∈ IntermediateField.adjoin ℚ (Set.range t) →
      ∃ num den : MvPolynomial ι ℚ, MvPolynomial.aeval t den ≠ 0 ∧
        x = MvPolynomial.aeval t num / MvPolynomial.aeval t den := by
  let F : Subfield ℝ :=
    { carrier := { y : ℝ | ∃ num den : MvPolynomial ι ℚ, MvPolynomial.aeval t den ≠ 0 ∧
        y = MvPolynomial.aeval t num / MvPolynomial.aeval t den }
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro y₁ y₂ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
        refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, by simp [hd₁, hd₂], ?_⟩
        simp [map_add, map_mul]
        field_simp
      neg_mem' := by
        rintro y ⟨n, d, hd, rfl⟩
        exact ⟨-n, d, hd, by simp [neg_div]⟩
      mul_mem' := by
        rintro y₁ y₂ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
        refine ⟨n₁ * n₂, d₁ * d₂, by simp [hd₁, hd₂], ?_⟩
        simp [map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro y ⟨n, d, hd, rfl⟩
        by_cases hn : MvPolynomial.aeval t n = 0
        · refine ⟨0, 1, by simp, ?_⟩
          simp [hn]
        · exact ⟨d, n, hn, by simp⟩ }
  let K : IntermediateField ℚ ℝ :=
    { F with
      algebraMap_mem' := fun q => ⟨MvPolynomial.C q, 1, by simp, by simp⟩ }
  have hle : IntermediateField.adjoin ℚ (Set.range t) ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
  exact fun hx => hle hx

lemma aeval_mem_adjoin_range {ι : Type*} (t : ι → ℝ) (m : MvPolynomial ι ℚ) :
    MvPolynomial.aeval t m ∈ IntermediateField.adjoin ℚ (Set.range t) := by
  let K := IntermediateField.adjoin ℚ (Set.range t)
  let tK : ι → K := fun i => ⟨t i, IntermediateField.subset_adjoin ℚ (Set.range t) ⟨i, rfl⟩⟩
  have h : (MvPolynomial.aeval tK m : ℝ) = MvPolynomial.aeval t m := by
    have hcomp : K.val.comp (MvPolynomial.aeval tK) = MvPolynomial.aeval t := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [AlgHom.comp_apply, tK]
    exact congrFun (congrArg DFunLike.coe hcomp) m
  rw [← h]
  exact (MvPolynomial.aeval tK m).2

lemma isAlgebraic_of_not_algIndep {α : Type*} [DecidableEq α] (a : α → ℝ)
    {T : Finset α} (ht_inj : AlgIndep a T) {p : α} (hp : p ∉ T)
    (hnot : ¬ AlgIndep a (insert p T)) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (fun j : T => a j.1))) (a p) := by
  let K₀ := IntermediateField.adjoin ℚ (Set.range (fun j : T => a j.1))
  let t : T → ℝ := fun j => a j.1
  have hnot_inj : ¬ Function.Injective (MvPolynomial.aeval (fun j : ↥(insert p T) => a j.1) :
      MvPolynomial ↥(insert p T) ℚ → ℝ) := hnot
  obtain ⟨P₁, P₂, heq, hne⟩ := Function.not_injective_iff.mp hnot_inj
  let P : MvPolynomial ↥(insert p T) ℚ := P₁ - P₂
  have hP_ne : P ≠ 0 := sub_ne_zero.mpr hne
  have hP_eval : MvPolynomial.aeval (fun j : ↥(insert p T) => a j.1) P = 0 := by
    simp [P, heq]
  let e : Option T ≃ ↥(insert p T) :=
    { toFun := fun o => match o with
        | none => ⟨p, Finset.mem_insert_self p T⟩
        | some j => ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      invFun := fun j => if hj : j.1 = p then none else
        some ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hj⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some j =>
          have hj : j.1 ≠ p := fun h => hp (h ▸ j.2)
          simp [hj]
      right_inv := fun j => by
        by_cases hj : j.1 = p
        · ext; simp [hj]
        · ext; simp [hj] }
  let P_opt : MvPolynomial (Option T) ℚ := (MvPolynomial.renameEquiv ℚ e).symm P
  have hP_opt_ne : P_opt ≠ 0 := by
    intro h0
    apply hP_ne
    exact (MvPolynomial.renameEquiv ℚ e).symm.injective (by simpa [P_opt] using h0)
  let Q : Polynomial (MvPolynomial T ℚ) := MvPolynomial.optionEquivLeft ℚ T P_opt
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hP_opt_ne
    exact (MvPolynomial.optionEquivLeft ℚ T).injective (by simpa [Q] using h0)
  let φ : MvPolynomial T ℚ →ₐ[ℚ] K₀ :=
    MvPolynomial.aeval (fun j : T =>
      (⟨t j, IntermediateField.subset_adjoin ℚ (Set.range t) ⟨j, rfl⟩⟩ : K₀))
  have hcomp : K₀.val.toRingHom.comp φ.toRingHom = (MvPolynomial.aeval t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [φ]
    · intro j
      simp [φ, t]
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ hm
    apply ht_inj
    have h1 : (φ m₁ : ℝ) = (φ m₂ : ℝ) := congrArg Subtype.val hm
    have e1 := congrFun (congrArg DFunLike.coe hcomp) m₁
    have e2 := congrFun (congrArg DFunLike.coe hcomp) m₂
    simpa [RingHom.comp_apply] using e1.symm.trans (h1.trans e2)
  let QK : Polynomial K₀ := Q.map φ.toRingHom
  have hQK_ne : QK ≠ 0 := (Polynomial.map_ne_zero_iff hφ_inj).mpr hQ_ne
  refine ⟨QK, hQK_ne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp_eval : (algebraMap K₀ ℝ).comp φ.toRingHom = (MvPolynomial.aeval t).toRingHom :=
    hcomp
  rw [hcomp_eval]
  have heval_opt : Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom (a p) Q =
      MvPolynomial.aeval (Option.elim' (a p) t) P_opt := by
    let f1 : MvPolynomial (Option T) ℚ →ₐ[ℚ] ℝ :=
      { toRingHom := (Polynomial.eval₂RingHom (MvPolynomial.aeval t).toRingHom (a p)).comp
          (MvPolynomial.optionEquivLeft ℚ T).toRingHom
        commutes' := fun q => by
          simp [MvPolynomial.optionEquivLeft_C] }
    let f2 : MvPolynomial (Option T) ℚ →ₐ[ℚ] ℝ :=
      MvPolynomial.aeval (Option.elim' (a p) t)
    have hf : f1 = f2 := by
      apply MvPolynomial.algHom_ext
      intro o
      cases o with
      | none => simp [f1, f2, MvPolynomial.optionEquivLeft_X_none]
      | some j => simp [f1, f2, MvPolynomial.optionEquivLeft_X_some]
    exact congrFun (congrArg DFunLike.coe hf) P_opt
  rw [heval_opt]
  have hP_opt_eval : MvPolynomial.aeval (Option.elim' (a p) t) P_opt =
      MvPolynomial.aeval (fun j : ↥(insert p T) => a j.1) P := by
    have h1 : (fun j : ↥(insert p T) => a j.1) ∘ e = Option.elim' (a p) t := by
      ext o
      cases o <;> simp [e, t]
    have hP_eq : P = MvPolynomial.rename e P_opt := by
      simp [P_opt]
    rw [hP_eq, MvPolynomial.aeval_rename, h1]
  rw [hP_opt_eval, hP_eval]

end Step2

section Step3

lemma continuous_mvPolynomial_aeval {ι : Type*} [Fintype ι] (m : MvPolynomial ι ℚ) :
    Continuous (fun u : ι → ℝ => MvPolynomial.aeval u m) := by
  induction m using MvPolynomial.induction_on with
  | C q =>
    simpa using continuous_const
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (continuous_apply i)

noncomputable def evalLocHom {ι : Type*} {R : Type*} [Field R] [Algebra ℚ R]
    (D₀ : MvPolynomial ι ℚ) (u : ι → R) (hu : MvPolynomial.aeval u D₀ ≠ 0) :
    Localization.Away D₀ →+* R :=
  Localization.awayLift (MvPolynomial.aeval u).toRingHom D₀ (isUnit_iff_ne_zero.mpr hu)

lemma evalLocHom_mk {ι : Type*} {R : Type*} [Field R] [Algebra ℚ R]
    (D₀ : MvPolynomial ι ℚ) (u : ι → R) (hu : MvPolynomial.aeval u D₀ ≠ 0)
    (num : MvPolynomial ι ℚ) (k : ℕ) :
    evalLocHom D₀ u hu (Localization.mk num ⟨D₀ ^ k, k, rfl⟩) =
      MvPolynomial.aeval u num * (MvPolynomial.aeval u D₀)⁻¹ ^ k := by
  exact Localization.awayLift_mk (MvPolynomial.aeval u).toRingHom D₀ num
    (MvPolynomial.aeval u D₀)⁻¹ (mul_inv_cancel₀ hu) k

noncomputable def evalLocAt {ι : Type*} (D₀ : MvPolynomial ι ℚ) (u : ι → ℝ)
    (z : Localization.Away D₀) : ℝ :=
  if hu : MvPolynomial.aeval u D₀ ≠ 0 then evalLocHom D₀ u hu z else 0

lemma evalLocAt_of_ne_zero {ι : Type*} (D₀ : MvPolynomial ι ℚ) {u : ι → ℝ}
    (hu : MvPolynomial.aeval u D₀ ≠ 0) (z : Localization.Away D₀) :
    evalLocAt D₀ u z = evalLocHom D₀ u hu z :=
  dif_pos hu

lemma continuousAt_evalAt {ι : Type*} [Fintype ι] (D₀ : MvPolynomial ι ℚ) (t : ι → ℝ)
    (ht : MvPolynomial.aeval t D₀ ≠ 0) (z : Localization.Away D₀) :
    ContinuousAt (fun u : ι → ℝ => evalLocAt D₀ u z) t := by
  induction z using Localization.induction_on with
  | H x =>
    rcases x with ⟨num, ⟨d, k, rfl⟩⟩
    let g : (ι → ℝ) → ℝ := fun u => MvPolynomial.aeval u num / (MvPolynomial.aeval u D₀) ^ k
    have hg_cont : ContinuousAt g t :=
      (continuous_mvPolynomial_aeval num).continuousAt.div
        ((continuous_mvPolynomial_aeval D₀).continuousAt.pow k) (pow_ne_zero k ht)
    have hopen : { u : ι → ℝ | MvPolynomial.aeval u D₀ ≠ 0 } ∈ nhds t :=
      (continuous_mvPolynomial_aeval D₀).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds ht)
    refine hg_cont.congr ?_
    filter_upwards [hopen] with u hu
    rw [evalLocAt_of_ne_zero D₀ hu]
    change g u = evalLocHom D₀ u hu (Localization.mk num ⟨D₀ ^ k, k, rfl⟩)
    rw [evalLocHom_mk D₀ u hu num k]
    simp [g, div_eq_mul_inv, inv_pow]

lemma continuousAt_finset_sum_aux {X : Type*} [TopologicalSpace X] {α : Type*}
    (s : Finset α) (f : α → X → ℝ) (x : X)
    (hf : ∀ a ∈ s, ContinuousAt (f a) x) :
    ContinuousAt (fun y => ∑ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have h1 : ContinuousAt (f a) x := hf a (Finset.mem_insert_self a s)
    have h2 : ContinuousAt (fun y => ∑ b ∈ s, f b y) x :=
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

lemma continuousAt_mvPolynomial_fst {ι : Type*} [Fintype ι] (m : MvPolynomial ι ℚ) (t : ι → ℝ) (θ : ℝ) :
    ContinuousAt (fun p : (ι → ℝ) × ℝ => MvPolynomial.aeval p.1 m) (t, θ) :=
  (continuous_mvPolynomial_aeval m).continuousAt.comp (continuousAt_fst : ContinuousAt Prod.fst (t, θ))

lemma continuousAt_evalAt_fst {ι : Type*} [Fintype ι] (D₀ : MvPolynomial ι ℚ) (t : ι → ℝ) (θ : ℝ)
    (ht : MvPolynomial.aeval t D₀ ≠ 0) (z : Localization.Away D₀) :
    ContinuousAt (fun p : (ι → ℝ) × ℝ => evalLocAt D₀ p.1 z) (t, θ) := by
  simpa [Function.comp_def] using
    (continuousAt_evalAt D₀ t ht z).comp (continuousAt_fst : ContinuousAt Prod.fst (t, θ))

noncomputable def evalPolyLocAt {ι : Type*} (D₀ : MvPolynomial ι ℚ)
    (F : Polynomial (Localization.Away D₀)) (p : (ι → ℝ) × ℝ) : ℝ :=
  if hu : MvPolynomial.aeval p.1 D₀ ≠ 0 then
    (F.map (evalLocHom D₀ p.1 hu)).eval p.2
  else 0

lemma evalPolyLocAt_of_ne_zero {ι : Type*} (D₀ : MvPolynomial ι ℚ)
    (F : Polynomial (Localization.Away D₀)) {p : (ι → ℝ) × ℝ}
    (hu : MvPolynomial.aeval p.1 D₀ ≠ 0) :
    evalPolyLocAt D₀ F p = (F.map (evalLocHom D₀ p.1 hu)).eval p.2 :=
  dif_pos hu

lemma continuousAt_poly_eval_loc {ι : Type*} [Fintype ι] (D₀ : MvPolynomial ι ℚ) (t : ι → ℝ)
    (ht : MvPolynomial.aeval t D₀ ≠ 0) (F : Polynomial (Localization.Away D₀)) (θ : ℝ) :
    ContinuousAt (evalPolyLocAt D₀ F) (t, θ) := by
  have hg_cont : ContinuousAt (fun p : (ι → ℝ) × ℝ =>
      ∑ k ∈ F.support, evalLocAt D₀ p.1 (F.coeff k) * p.2 ^ k) (t, θ) := by
    refine continuousAt_finset_sum_aux F.support
      (fun k (p : (ι → ℝ) × ℝ) => evalLocAt D₀ p.1 (F.coeff k) * p.2 ^ k) (t, θ) fun k _ => ?_
    exact (continuousAt_evalAt_fst D₀ t θ ht (F.coeff k)).mul
      ((continuousAt_snd : ContinuousAt Prod.snd (t, θ)).pow k)
  have hopen : { p : (ι → ℝ) × ℝ | MvPolynomial.aeval p.1 D₀ ≠ 0 } ∈ nhds (t, θ) :=
    (continuousAt_mvPolynomial_fst D₀ t θ).preimage_mem_nhds (isOpen_ne.mem_nhds ht)
  refine hg_cont.congr ?_
  filter_upwards [hopen] with p hp
  rw [evalPolyLocAt_of_ne_zero D₀ F hp, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalLocAt_of_ne_zero D₀ hp]

lemma exists_opposite_signs_around_simple_root (P : Polynomial ℝ) (θ : ℝ)
    (hroot : P.eval θ = 0) (hderiv : P.derivative.eval θ ≠ 0) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      P.eval (θ + δ) * P.eval (θ - δ) < 0 := by
  have hd : HasDerivAt (fun x => P.eval x) (P.derivative.eval θ) θ := P.hasDerivAt θ
  rw [hasDerivAt_iff_tendsto_slope] at hd
  let d := P.derivative.eval θ
  have hpos_nhds : { x : ℝ | 0 < slope (fun y => P.eval y) θ x * d } ∈ nhdsWithin θ {θ}ᶜ :=
    (hd.mul_const d).eventually (IsOpen.mem_nhds isOpen_Ioi (mul_self_pos.mpr hderiv))
  rw [Metric.mem_nhdsWithin_iff] at hpos_nhds
  obtain ⟨r, hr, hball⟩ := hpos_nhds
  refine ⟨r / 2, half_pos hr, fun δ hδ0 hδr => ?_⟩
  have h1 : 0 < slope (fun y => P.eval y) θ (θ + δ) * d := by
    apply hball
    simp only [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs, abs_of_pos hδ0,
      Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨by linarith, by linarith⟩
  have h2 : 0 < slope (fun y => P.eval y) θ (θ - δ) * d := by
    apply hball
    simp only [Metric.mem_ball, dist_self_sub_left, Real.norm_eq_abs, abs_of_pos hδ0,
      Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨by linarith, by linarith⟩
  simp only [slope_def_field, hroot, sub_zero, add_sub_cancel_left, sub_sub_cancel_left] at h1 h2
  have hprod : 0 < ((P.eval (θ + δ) / δ) * d) * ((P.eval (θ - δ) / (-δ)) * d) := mul_pos h1 h2
  have heq : ((P.eval (θ + δ) / δ) * d) * ((P.eval (θ - δ) / (-δ)) * d) =
      -(P.eval (θ + δ) * P.eval (θ - δ)) * (d ^ 2 / δ ^ 2) := by
    field_simp
  rw [heq] at hprod
  have hd2 : 0 < d ^ 2 / δ ^ 2 := div_pos (sq_pos_of_ne_zero hderiv) (sq_pos_of_pos hδ0)
  nlinarith

end Step3

section Step4

lemma evalLocHom_t_injective {ι : Type*} (D₀ : MvPolynomial ι ℚ) (t : ι → ℝ)
    (ht_inj : Function.Injective (MvPolynomial.aeval t : MvPolynomial ι ℚ → ℝ))
    (hDt : MvPolynomial.aeval t D₀ ≠ 0) :
    Function.Injective (evalLocHom D₀ t hDt) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using Localization.induction_on with
  | H x =>
    rcases x with ⟨num, ⟨d, k, rfl⟩⟩
    change evalLocHom D₀ t hDt (Localization.mk num ⟨D₀ ^ k, k, rfl⟩) = 0 at hz
    rw [evalLocHom_mk D₀ t hDt num k] at hz
    simp only [mul_eq_zero, pow_eq_zero_iff', inv_eq_zero, hDt, false_and, or_false] at hz
    have hnum0 : num = 0 := ht_inj (by simpa using hz)
    subst hnum0
    simp [Localization.mk_zero]

lemma intermediateField_eval₂_aeval {K : Type*} [Field K] [Algebra K ℝ]
    {L : IntermediateField K ℝ} (θ : L) (Q : Polynomial K) :
    ((Polynomial.aeval θ Q : L) : ℝ) = (Q.map (algebraMap K ℝ)).eval (θ : ℝ) := by
  have hmap : L.val.toRingHom.comp (Polynomial.aeval θ).toRingHom =
      Polynomial.eval₂RingHom (algebraMap K ℝ) (θ : ℝ) := by
    apply Polynomial.ringHom_ext'
    · ext c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C, IntermediateField.coe_val, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      exact (IsScalarTower.algebraMap_apply K L ℝ c).symm
    · simp
  have h1 := congrFun (congrArg DFunLike.coe hmap) Q
  simpa [Polynomial.eval_map] using h1

lemma matrix_det_eval_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (y : S)
    (M : Matrix ι ι (Polynomial R)) :
    (M.det.map f).eval y = (Matrix.of (fun i j => ((M i j).map f).eval y)).det := by
  rw [← Polynomial.coe_evalRingHom, ← Polynomial.coe_mapRingHom,
    RingHom.map_det, RingHom.mapMatrix_apply, RingHom.map_det, RingHom.mapMatrix_apply]
  rfl

lemma exists_rat_spec_with_root {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D₀ : MvPolynomial ι ℚ) (t : ι → ℝ) (ht : MvPolynomial.aeval t D₀ ≠ 0)
    (P_hat : Polynomial (Localization.Away D₀)) (θ : ℝ)
    (hroot : (P_hat.map (evalLocHom D₀ t ht)).eval θ = 0)
    (hderiv : (P_hat.map (evalLocHom D₀ t ht)).derivative.eval θ ≠ 0)
    (dets : κ → Polynomial (Localization.Away D₀))
    (hdets : ∀ k : κ, ((dets k).map (evalLocHom D₀ t ht)).eval θ ≠ 0) :
    ∃ (q : ι → ℚ) (hq : MvPolynomial.aeval q D₀ ≠ 0)
      (u_q : ι → ℝ) (huq : MvPolynomial.aeval u_q D₀ ≠ 0) (θ' : ℝ),
      u_q = (fun j => (q j : ℝ)) ∧
      ((P_hat.map (evalLocHom D₀ q hq)) ≠ 0) ∧
      ((P_hat.map (evalLocHom D₀ u_q huq)).eval θ' = 0) ∧
      (∀ k : κ, ((dets k).map (evalLocHom D₀ u_q huq)).eval θ' ≠ 0) := by
  classical
  obtain ⟨δ₀, hδ₀, h_signs⟩ :=
    exists_opposite_signs_around_simple_root (P_hat.map (evalLocHom D₀ t ht)) θ hroot hderiv
  have hD_nhds : ∀ᶠ p : (ι → ℝ) × ℝ in nhds (t, θ), MvPolynomial.aeval p.1 D₀ ≠ 0 :=
    (continuousAt_mvPolynomial_fst D₀ t θ).preimage_mem_nhds (isOpen_ne.mem_nhds ht)
  have hI_nhds : ∀ k : κ, ∀ᶠ p : (ι → ℝ) × ℝ in nhds (t, θ),
      evalPolyLocAt D₀ (dets k) p ≠ 0 := by
    intro k
    have hk_ne : evalPolyLocAt D₀ (dets k) (t, θ) ≠ 0 := by
      rw [evalPolyLocAt_of_ne_zero (p := (t, θ)) D₀ (dets k) ht]
      exact hdets k
    exact (continuousAt_poly_eval_loc D₀ t ht (dets k) θ).preimage_mem_nhds
      ((isOpen_ne (x := (0 : ℝ))).mem_nhds hk_ne)
  have h_nhds_det : ∀ᶠ p : (ι → ℝ) × ℝ in nhds (t, θ),
      ∃ hu : MvPolynomial.aeval p.1 D₀ ≠ 0,
        ∀ k : κ, ((dets k).map (evalLocHom D₀ p.1 hu)).eval p.2 ≠ 0 := by
    have h_all : ∀ᶠ p : (ι → ℝ) × ℝ in nhds (t, θ), ∀ k : κ, evalPolyLocAt D₀ (dets k) p ≠ 0 :=
      Filter.eventually_all.mpr hI_nhds
    filter_upwards [hD_nhds, h_all] with p hp1 hp2
    refine ⟨hp1, fun k => ?_⟩
    have h := hp2 k
    rwa [evalPolyLocAt_of_ne_zero (p := p) D₀ (dets k) hp1] at h
  rw [Metric.eventually_nhds_iff] at h_nhds_det
  obtain ⟨ρ, hρ, hball_det⟩ := h_nhds_det
  let δ := min δ₀ (ρ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (half_pos hρ)
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hδ_lt_ρ : δ < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ)
  have h_signs_δ := h_signs δ hδ_pos hδ_le
  have hcont_plus : ContinuousAt (fun u : ι → ℝ => evalPolyLocAt D₀ P_hat (u, θ + δ)) t :=
    ContinuousAt.comp (g := evalPolyLocAt D₀ P_hat) (f := fun u : ι → ℝ => (u, θ + δ))
      (continuousAt_poly_eval_loc D₀ t ht P_hat (θ + δ))
      (continuousAt_id.prodMk continuousAt_const)
  have hcont_minus : ContinuousAt (fun u : ι → ℝ => evalPolyLocAt D₀ P_hat (u, θ - δ)) t :=
    ContinuousAt.comp (g := evalPolyLocAt D₀ P_hat) (f := fun u : ι → ℝ => (u, θ - δ))
      (continuousAt_poly_eval_loc D₀ t ht P_hat (θ - δ))
      (continuousAt_id.prodMk continuousAt_const)
  have hD_nhds_u : ∀ᶠ u : ι → ℝ in nhds t, MvPolynomial.aeval u D₀ ≠ 0 :=
    (continuous_mvPolynomial_aeval D₀).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds ht)
  have hmul_0 : evalPolyLocAt D₀ P_hat (t, θ + δ) * evalPolyLocAt D₀ P_hat (t, θ - δ) < 0 := by
    rw [evalPolyLocAt_of_ne_zero (p := (t, θ + δ)) D₀ P_hat ht,
      evalPolyLocAt_of_ne_zero (p := (t, θ - δ)) D₀ P_hat ht]
    exact h_signs_δ
  have hmul_nhds : ∀ᶠ u : ι → ℝ in nhds t,
      evalPolyLocAt D₀ P_hat (u, θ + δ) * evalPolyLocAt D₀ P_hat (u, θ - δ) < 0 :=
    (hcont_plus.mul hcont_minus).preimage_mem_nhds (isOpen_Iio.mem_nhds hmul_0)
  have h_nhds_P : ∀ᶠ u : ι → ℝ in nhds t,
      ∃ hu : MvPolynomial.aeval u D₀ ≠ 0,
        ((P_hat.map (evalLocHom D₀ u hu)).eval (θ + δ)) *
          ((P_hat.map (evalLocHom D₀ u hu)).eval (θ - δ)) < 0 := by
    filter_upwards [hD_nhds_u, hmul_nhds] with u hu hmul
    refine ⟨hu, ?_⟩
    rwa [evalPolyLocAt_of_ne_zero (p := (u, θ + δ)) D₀ P_hat hu,
      evalPolyLocAt_of_ne_zero (p := (u, θ - δ)) D₀ P_hat hu] at hmul
  rw [Metric.eventually_nhds_iff] at h_nhds_P
  obtain ⟨ε₁, hε₁, hball_P⟩ := h_nhds_P
  let ε := min ρ ε₁
  have hε_pos : 0 < ε := lt_min hρ hε₁
  have hq_exists : ∀ j : ι, ∃ qj : ℚ, |(qj : ℝ) - t j| < ε := by
    intro j
    obtain ⟨qj, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (t j) hε_pos)
    by_cases hle : (qj : ℝ) < t j + ε
    · refine ⟨qj, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    · exact absurd hq2 (not_lt.mpr (by linarith))
  choose q hq using hq_exists
  let u_q : ι → ℝ := fun j => (q j : ℝ)
  have huq_dist : dist u_q t < ε := by
    rw [dist_pi_lt_iff hε_pos]
    intro j
    simpa [u_q, Real.dist_eq] using hq j
  have huq_ρ : dist u_q t < ρ := lt_of_lt_of_le huq_dist (min_le_left _ _)
  have huq_ε₁ : dist u_q t < ε₁ := lt_of_lt_of_le huq_dist (min_le_right _ _)
  obtain ⟨hDuq, h_signs_q⟩ := hball_P huq_ε₁
  have hDq : MvPolynomial.aeval q D₀ ≠ 0 := by
    intro h0
    apply hDuq
    have hcomp_q : MvPolynomial.aeval u_q D₀ = algebraMap ℚ ℝ (MvPolynomial.aeval q D₀) := by
      have h1 : (MvPolynomial.aeval (R := ℚ) u_q).toRingHom =
          (algebraMap ℚ ℝ).comp (MvPolynomial.aeval (R := ℚ) q).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro j; simp [u_q]
      exact congrFun (congrArg DFunLike.coe h1) D₀
    rw [hcomp_q, h0, map_zero]
  have hcomp_loc : (algebraMap ℚ ℝ).comp (evalLocHom D₀ q hDq) = evalLocHom D₀ u_q hDuq := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D₀)
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalLocHom]
    · intro j; simp [evalLocHom, u_q]
  let P_q : Polynomial ℚ := P_hat.map (evalLocHom D₀ q hDq)
  let P_q_R : Polynomial ℝ := P_q.map (algebraMap ℚ ℝ)
  have hPqR_eq : P_q_R = P_hat.map (evalLocHom D₀ u_q hDuq) := by
    dsimp only [P_q_R, P_q]
    rw [Polynomial.map_map, hcomp_loc]
  rw [← hPqR_eq] at h_signs_q
  have hIVT : ∃ θ' ∈ Set.Icc (θ - δ) (θ + δ), P_q_R.eval θ' = 0 := by
    have hcont : ContinuousOn (fun y : ℝ => P_q_R.eval y) (Set.Icc (θ - δ) (θ + δ)) :=
      P_q_R.continuous.continuousOn
    have hle_ab : θ - δ ≤ θ + δ := by linarith
    rcases le_or_gt (P_q_R.eval (θ - δ)) (P_q_R.eval (θ + δ)) with hle | hgt
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (P_q_R.eval (θ - δ)) (P_q_R.eval (θ + δ)) := by
        constructor <;> nlinarith
      exact intermediate_value_Icc hle_ab hcont h0_mem
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (P_q_R.eval (θ + δ)) (P_q_R.eval (θ - δ)) := by
        constructor <;> nlinarith
      exact intermediate_value_Icc' hle_ab hcont h0_mem
  obtain ⟨θ', hθ'_Icc, hθ'_root⟩ := hIVT
  have hPq_ne : P_q ≠ 0 := by
    intro h0
    have hPR0 : P_q_R = 0 := by simp [P_q_R, h0]
    rw [hPR0] at h_signs_q
    simp at h_signs_q
  have hdist_prod : dist (u_q, θ') (t, θ) < ρ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨huq_ρ, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hθ'_Icc.1
    have h2 := hθ'_Icc.2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨huq', hdet_all⟩ := hball_det hdist_prod
  refine ⟨q, hDq, u_q, hDuq, θ', rfl, hPq_ne, ?_, ?_⟩
  · rwa [← hPqR_eq]
  · intro k
    exact hdet_all k

lemma main_proof (n : ℕ) (M : Matroid (Fin n)) (hM : RepresentableOver ℝ M) :
    RepresentableOver (algebraicClosure ℚ ℝ) M := by
  classical
  rcases hM with ⟨r, v, hv⟩
  let a : Fin n × Fin r → ℝ := fun p => v p.1 p.2
  have hnon : (Finset.univ.filter (AlgIndep a)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, algIndep_empty a⟩⟩
  obtain ⟨T, hT_mem, hT_max⟩ :=
    Finset.exists_max_image (Finset.univ.filter (AlgIndep a)) Finset.card hnon
  have ht_inj : AlgIndep a T := (Finset.mem_filter.mp hT_mem).2
  let t : T → ℝ := fun j => a j.1
  let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range t)
  have h_alg : ∀ p : Fin n × Fin r, IsAlgebraic K₀ (a p) := by
    intro p
    by_cases hp : p ∈ T
    · have hpK : a p ∈ K₀ := IntermediateField.subset_adjoin ℚ (Set.range t) ⟨⟨p, hp⟩, rfl⟩
      exact ⟨Polynomial.X - Polynomial.C ⟨a p, hpK⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩
    · have hcard : T.card < (insert p T).card := by
        rw [Finset.card_insert_of_notMem hp]
        omega
      have hnot : ¬ AlgIndep a (insert p T) := fun h =>
        absurd (hT_max (insert p T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          (not_le_of_gt hcard)
      exact isAlgebraic_of_not_algIndep a ht_inj hp hnot
  let L : IntermediateField K₀ ℝ := IntermediateField.adjoin K₀ (Set.range a)
  have hL_fin : Finite (Set.range a) := Set.finite_range a
  have hL_fd : FiniteDimensional K₀ L :=
    IntermediateField.finiteDimensional_adjoin fun y ⟨p, hp⟩ =>
      hp ▸ isAlgebraic_iff_isIntegral.mp (h_alg p)
  have hK₀_cz : CharZero K₀ := RingHom.charZero (algebraMap K₀ ℝ)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K₀ L
  let P : Polynomial K₀ := minpoly K₀ θ
  have hθ_int : IsIntegral K₀ θ := Algebra.IsIntegral.isIntegral θ
  have hP_eval : Polynomial.aeval θ P = 0 := minpoly.aeval K₀ θ
  have hP_irred : Irreducible P := minpoly.irreducible hθ_int
  have hP_sep : P.Separable := hP_irred.separable
  have hP_deriv : Polynomial.aeval θ P.derivative ≠ 0 := by
    obtain ⟨u, w, huw⟩ := hP_sep
    have h1 := congrArg (Polynomial.aeval θ) huw
    simp only [map_add, map_mul, map_one, hP_eval, mul_zero, zero_add] at h1
    intro h0
    rw [h0, mul_zero] at h1
    exact one_ne_zero h1.symm
  have hQ_exists : ∀ (i : Fin n) (j : Fin r),
      ∃ Q : Polynomial K₀, Q.aeval θ =
        (⟨v i j, IntermediateField.subset_adjoin K₀ (Set.range a) ⟨(i, j), rfl⟩⟩ : L) := by
    intro i j
    let x : L := ⟨v i j, IntermediateField.subset_adjoin K₀ (Set.range a) ⟨(i, j), rfl⟩⟩
    have hx_mem : x ∈ (IntermediateField.adjoin K₀ {θ} : IntermediateField K₀ L) := by
      rw [hθ]; trivial
    have hsub : (IntermediateField.adjoin K₀ {θ} : IntermediateField K₀ L).toSubalgebra =
        Algebra.adjoin K₀ {θ} :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (isAlgebraic_iff_isIntegral.mpr hθ_int)
    have hx_alg : x ∈ Algebra.adjoin K₀ ({θ} : Set L) := by
      rw [← hsub]
      exact hx_mem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_alg
    exact hx_alg
  choose Q_poly hQ_poly using hQ_exists
  let D_poly : ∀ (I : Finset (Fin n)), (Fin I.card ↪ Fin r) → Polynomial K₀ :=
    fun I f => (Matrix.of (fun (a b : Fin I.card) => Q_poly (I.equivFin.symm a).1 (f b))).det
  have hR_exists : ∀ (I : Finset (Fin n)) (f : Fin I.card ↪ Fin r),
      ∃ R : Polynomial K₀,
        ((I : Set (Fin n)) ⊆ M.E ∧ ¬ M.Indep (I : Set (Fin n))) → D_poly I f = P * R := by
    intro I f
    by_cases hI : (I : Set (Fin n)) ⊆ M.E ∧ ¬ M.Indep (I : Set (Fin n))
    · have hnot_li : ¬ LinearIndepOn ℝ v (I : Set (Fin n)) := by
        intro hli
        exact hI.2 ((hv I).mpr ⟨hI.1, hli⟩)
      have hdet0 : (Matrix.of (fun (a b : Fin I.card) =>
          v (I.equivFin.symm a).1 (f b))).det = 0 := by
        by_contra hne
        exact hnot_li ((linearIndepOn_iff_exists_det_ne_zero v I).mpr ⟨f, hne⟩)
      have hDeval : (D_poly I f).aeval θ = 0 := by
        apply Subtype.ext
        dsimp only [D_poly]
        have h1 : ((Matrix.of (fun (a b : Fin I.card) =>
            Q_poly (I.equivFin.symm a).1 (f b))).det.aeval θ : L).1 =
            (Matrix.of (fun (a b : Fin I.card) =>
              ((Q_poly (I.equivFin.symm a).1 (f b)).aeval θ : L).1)).det := by
          change (L.val.toRingHom ((Polynomial.aeval θ).toRingHom
            (Matrix.of (fun (a b : Fin I.card) =>
              Q_poly (I.equivFin.symm a).1 (f b))).det)) = _
          rw [RingHom.map_det, RingHom.mapMatrix_apply, RingHom.map_det, RingHom.mapMatrix_apply]
          rfl
        rw [h1]
        have heq_mat : Matrix.of (fun (a b : Fin I.card) =>
              ((Q_poly (I.equivFin.symm a).1 (f b)).aeval θ : L).1) =
            Matrix.of (fun (a b : Fin I.card) => v (I.equivFin.symm a).1 (f b)) := by
          ext a b
          simp only [Matrix.of_apply]
          rw [hQ_poly (I.equivFin.symm a).1 (f b)]
        rw [heq_mat]
        exact hdet0
      obtain ⟨R, hR⟩ := minpoly.dvd K₀ θ hDeval
      exact ⟨R, fun _ => hR⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose R_poly hR_poly using hR_exists
  let polySet : Finset (Polynomial K₀) :=
    insert P ((Finset.univ.image (fun p : Fin n × Fin r => Q_poly p.1 p.2)) ∪
      (Finset.univ.biUnion fun I : Finset (Fin n) =>
        Finset.univ.image (fun f : Fin I.card ↪ Fin r => R_poly I f)))
  let C : Finset K₀ := polySet.biUnion fun F => F.support.image F.coeff
  have hC_exists : ∀ c : K₀, ∃ num den : MvPolynomial T ℚ,
      MvPolynomial.aeval t den ≠ 0 ∧ (c : ℝ) = MvPolynomial.aeval t num / MvPolynomial.aeval t den :=
    fun c => mem_adjoin_range_iff_exists_div t (c : ℝ) c.2
  choose num den hden_ne hden_eq using hC_exists
  let D₀ : MvPolynomial T ℚ := ∏ c ∈ C, den c
  have hDt : MvPolynomial.aeval t D₀ ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro c _
    exact hden_ne c
  let Loc := Localization.Away D₀
  let liftCoeff : K₀ → Loc := fun c =>
    if hc : c ∈ C then
      Localization.mk (num c * ∏ c' ∈ C.erase c, den c') ⟨D₀ ^ 1, 1, rfl⟩
    else 0
  have hliftCoeff : ∀ c ∈ C, evalLocHom D₀ t hDt (liftCoeff c) = (c : ℝ) := by
    intro c hc
    simp only [liftCoeff, dif_pos hc]
    rw [evalLocHom_mk D₀ t hDt (num c * ∏ c' ∈ C.erase c, den c') 1]
    simp only [pow_one, map_mul, map_prod]
    have hD : MvPolynomial.aeval t D₀ = MvPolynomial.aeval t (den c) *
        ∏ c' ∈ C.erase c, MvPolynomial.aeval t (den c') := by
      dsimp only [D₀]
      rw [← Finset.mul_prod_erase C den hc, map_mul, map_prod]
    have hprod_ne : (∏ c' ∈ C.erase c, MvPolynomial.aeval t (den c')) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro c' hc'
      exact hden_ne c'
    rw [hD, hden_eq c]
    have hden_c : MvPolynomial.aeval t (den c) ≠ 0 := hden_ne c
    field_simp
  let liftPoly : Polynomial K₀ → Polynomial Loc := fun F =>
    ∑ k ∈ F.support, Polynomial.monomial k (liftCoeff (F.coeff k))
  have hliftPoly : ∀ F ∈ polySet,
      (liftPoly F).map (evalLocHom D₀ t hDt) = F.map (algebraMap K₀ ℝ) := by
    intro F hF
    apply Polynomial.ext
    intro k
    dsimp only [liftPoly]
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_map]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · exact hliftCoeff (F.coeff k)
        (Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_image_of_mem F.coeff hk⟩)
    · have hk0 : F.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
      simp [hk0]
  let P_hat := liftPoly P
  let Q_hat : Fin n → Fin r → Polynomial Loc := fun i j => liftPoly (Q_poly i j)
  let R_hat : ∀ (I : Finset (Fin n)), (Fin I.card ↪ Fin r) → Polynomial Loc :=
    fun I f => liftPoly (R_poly I f)
  let D_hat : ∀ (I : Finset (Fin n)), (Fin I.card ↪ Fin r) → Polynomial Loc :=
    fun I f => (Matrix.of (fun (a b : Fin I.card) => Q_hat (I.equivFin.symm a).1 (f b))).det
  have h_rel_hat : ∀ (I : Finset (Fin n)) (f : Fin I.card ↪ Fin r),
      (I : Set (Fin n)) ⊆ M.E → ¬ M.Indep (I : Set (Fin n)) →
      D_hat I f = P_hat * R_hat I f := by
    intro I f hI_sub hI_dep
    apply Polynomial.map_injective (evalLocHom D₀ t hDt) (evalLocHom_t_injective D₀ t ht_inj hDt)
    rw [Polynomial.map_mul]
    have hP_mem : P ∈ polySet := Finset.mem_insert_self P _
    have hR_mem : R_poly I f ∈ polySet := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ I, Finset.mem_image_of_mem _ (Finset.mem_univ f)⟩
    have hQ_mem : ∀ i j, Q_poly i j ∈ polySet := fun i j =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun p : Fin n × Fin r => Q_poly p.1 p.2)
          (Finset.mem_univ (i, j))))
    rw [hliftPoly P hP_mem, hliftPoly (R_poly I f) hR_mem, ← Polynomial.map_mul,
      ← hR_poly I f ⟨hI_sub, hI_dep⟩]
    dsimp only [D_hat, D_poly]
    rw [← Polynomial.coe_mapRingHom, ← Polynomial.coe_mapRingHom,
      RingHom.map_det, RingHom.mapMatrix_apply, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.coe_mapRingHom]
    exact hliftPoly _ (hQ_mem _ _)
  let P_R : Polynomial ℝ := P.map (algebraMap K₀ ℝ)
  have hP_R_eq : P_hat.map (evalLocHom D₀ t hDt) = P_R :=
    hliftPoly P (Finset.mem_insert_self P _)
  have hP_R_root : (P_hat.map (evalLocHom D₀ t hDt)).eval (θ : ℝ) = 0 := by
    rw [hP_R_eq, ← intermediateField_eval₂_aeval θ P, hP_eval]
    rfl
  have hP_R_deriv : (P_hat.map (evalLocHom D₀ t hDt)).derivative.eval (θ : ℝ) ≠ 0 := by
    rw [hP_R_eq]
    dsimp only [P_R]
    rw [Polynomial.derivative_map, ← intermediateField_eval₂_aeval θ P.derivative]
    intro h0
    apply hP_deriv
    exact Subtype.ext h0
  have hf_indep : ∀ I : Finset (Fin n), M.Indep (I : Set (Fin n)) →
      ∃ f : Fin I.card ↪ Fin r,
        (Matrix.of (fun (a b : Fin I.card) => v (I.equivFin.symm a).1 (f b))).det ≠ 0 := by
    intro I hI
    exact (linearIndepOn_iff_exists_det_ne_zero v I).mp ((hv I).mp hI).2
  let IndepFinset := { I : Finset (Fin n) // M.Indep (I : Set (Fin n)) }
  let f_indep : ∀ I : IndepFinset, Fin I.1.card ↪ Fin r :=
    fun I => Classical.choose (hf_indep I.1 I.2)
  let det_hat : IndepFinset → Polynomial Loc :=
    fun I => D_hat I.1 (f_indep I)
  have hdet_hat_ne : ∀ I : IndepFinset,
      ((det_hat I).map (evalLocHom D₀ t hDt)).eval (θ : ℝ) ≠ 0 := by
    intro I
    have hspec := Classical.choose_spec (hf_indep I.1 I.2)
    have hQ_mem : ∀ i j, Q_poly i j ∈ polySet := fun i j =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun p : Fin n × Fin r => Q_poly p.1 p.2)
          (Finset.mem_univ (i, j))))
    have heq_det : ((det_hat I).map (evalLocHom D₀ t hDt)).eval (θ : ℝ) =
        (Matrix.of (fun (a b : Fin I.1.card) => v (I.1.equivFin.symm a).1 (f_indep I b))).det := by
      dsimp only [det_hat, D_hat]
      rw [matrix_det_eval_poly]
      congr 1
      ext a b
      simp only [Matrix.of_apply]
      rw [hliftPoly _ (hQ_mem _ _), ← intermediateField_eval₂_aeval θ (Q_poly _ _),
        hQ_poly (I.1.equivFin.symm a).1 (f_indep I b)]
    rw [heq_det]
    exact hspec
  obtain ⟨q, hDq, u_q, hDuq, θ', huq_def, hPq_ne, hθ'_root, hdet_all⟩ :=
    exists_rat_spec_with_root D₀ t hDt P_hat (θ : ℝ) hP_R_root hP_R_deriv det_hat hdet_hat_ne
  let P_q : Polynomial ℚ := P_hat.map (evalLocHom D₀ q hDq)
  have hcomp_loc : (algebraMap ℚ ℝ).comp (evalLocHom D₀ q hDq) = evalLocHom D₀ u_q hDuq := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D₀)
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalLocHom]
    · intro j; simp [evalLocHom, huq_def]
  have hθ'_alg : IsAlgebraic ℚ θ' := by
    refine ⟨P_q, hPq_ne, ?_⟩
    have h1 : P_q.map (algebraMap ℚ ℝ) = P_hat.map (evalLocHom D₀ u_q hDuq) := by
      dsimp only [P_q]
      rw [Polynomial.map_map, hcomp_loc]
    simpa [Polynomial.aeval_def, Polynomial.eval_map, ← h1] using hθ'_root
  have hθ'_mem : θ' ∈ algebraicClosure ℚ ℝ := mem_algebraicClosure_iff.mpr hθ'_alg
  let θ_alg : algebraicClosure ℚ ℝ := ⟨θ', hθ'_mem⟩
  let v' : Fin n → Fin r → algebraicClosure ℚ ℝ :=
    fun i j => Polynomial.aeval θ_alg ((Q_hat i j).map (evalLocHom D₀ q hDq))
  have h_eval_coe : ∀ F : Polynomial Loc,
      ((Polynomial.aeval θ_alg (F.map (evalLocHom D₀ q hDq)) : algebraicClosure ℚ ℝ) : ℝ) =
        (F.map (evalLocHom D₀ u_q hDuq)).eval θ' := by
    intro F
    have hmap_alg : (algebraicClosure ℚ ℝ).val.toRingHom.comp
        (Polynomial.aeval θ_alg).toRingHom =
        Polynomial.eval₂RingHom (algebraMap ℚ ℝ) θ' := by
      apply Polynomial.ringHom_ext'
      · ext c
        simp [eq_ratCast]
      · simp [θ_alg]
    have h1 : ((Polynomial.aeval θ_alg (F.map (evalLocHom D₀ q hDq)) : algebraicClosure ℚ ℝ) : ℝ) =
        Polynomial.eval₂ (algebraMap ℚ ℝ) θ' (F.map (evalLocHom D₀ q hDq)) :=
      congrFun (congrArg DFunLike.coe hmap_alg) (F.map (evalLocHom D₀ q hDq))
    rw [h1, ← Polynomial.eval_map, Polynomial.map_map, hcomp_loc]
  refine ⟨r, v', fun I => ?_⟩
  let Ifin : Finset (Fin n) := I.toFinite.toFinset
  have hIfin_eq : (Ifin : Set (Fin n)) = I := by ext x; simp [Ifin]
  rw [← hIfin_eq]
  constructor
  · intro hI
    refine ⟨hI.subset_ground, ?_⟩
    let I' : IndepFinset := ⟨Ifin, hI⟩
    rw [linearIndepOn_iff_exists_det_ne_zero v' Ifin]
    refine ⟨f_indep I', ?_⟩
    intro hdet0
    have hdet_R : ((Matrix.of (fun (a b : Fin Ifin.card) =>
        (v' (Ifin.equivFin.symm a).1 (f_indep I' b) : ℝ))).det) = 0 := by
      have := congrArg (algebraMap (algebraicClosure ℚ ℝ) ℝ) hdet0
      rw [RingHom.map_det, RingHom.mapMatrix_apply, map_zero] at this
      exact this
    have heq_det : (Matrix.of (fun (a b : Fin Ifin.card) =>
        (v' (Ifin.equivFin.symm a).1 (f_indep I' b) : ℝ))).det =
        ((det_hat I').map (evalLocHom D₀ u_q hDuq)).eval θ' := by
      dsimp only [det_hat, D_hat]
      rw [matrix_det_eval_poly]
      congr 1
      ext a b
      simp only [Matrix.of_apply]
      exact h_eval_coe _
    rw [heq_det] at hdet_R
    exact hdet_all I' hdet_R
  · rintro ⟨hI_sub, hI_li⟩
    by_contra hI_dep
    obtain ⟨f, hf_det⟩ := (linearIndepOn_iff_exists_det_ne_zero v' Ifin).mp hI_li
    apply hf_det
    apply (algebraMap (algebraicClosure ℚ ℝ) ℝ).injective
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_zero]
    have heq_det : ((Matrix.of (fun (a b : Fin Ifin.card) =>
        v' (Ifin.equivFin.symm a).1 (f b))).map (algebraMap (algebraicClosure ℚ ℝ) ℝ)).det =
        ((D_hat Ifin f).map (evalLocHom D₀ u_q hDuq)).eval θ' := by
      dsimp only [D_hat]
      rw [matrix_det_eval_poly]
      congr 1
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.map_apply, Matrix.of_apply]
      exact h_eval_coe _
    rw [heq_det, h_rel_hat Ifin f hI_sub hI_dep, Polynomial.map_mul, Polynomial.eval_mul,
      hθ'_root, zero_mul]

end Step4

end MO513409

theorem OMA.solution : type_of% @OMA.S_mo_513409.main :=
  MO513409.main_proof
