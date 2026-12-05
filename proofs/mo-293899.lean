import OMAStatements.S_mo_293899

noncomputable section
open MeasureTheory Set
open scoped CompactlySupported
namespace OMA.S_mo_293899

section
theorem factor {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : E →ₗ[ℝ] H) (A : E →ₗ[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, ‖A x‖ ≤ C * ‖T x‖) :
    ∃ F : H →L[ℝ] ℝ, ‖F‖ ≤ C ∧ ∀ x, F (T x) = A x := by
  have consistent {x y : E} (he : T x = T y) : A x = A y := by
    have v := h (x-y)
    simpa [map_sub,he,sub_eq_zero] using v
  let f (z : T.range) := A z.property.choose
  have eval (z : T.range) (x : E) (hz : T x = z) : f z = A x :=
    consistent (z.property.choose_spec.trans hz.symm)
  let L : T.range →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := fun a b => by
        rw [eval (a+b) (a.property.choose+b.property.choose) (by
          rw [map_add,a.property.choose_spec,b.property.choose_spec];rfl),map_add]
      map_smul' := fun c a => by
        rw [eval (c • a) (c • a.property.choose) (by
          rw [map_smul,a.property.choose_spec];rfl),map_smul];rfl }
  have hL (z : T.range) : ‖L z‖ ≤ C * ‖z‖ := by
    change ‖A z.property.choose‖ ≤ C * ‖(z:H)‖
    simpa only [z.property.choose_spec] using h z.property.choose
  obtain ⟨F,hF,hN⟩ := exists_extension_norm_eq T.range (L.mkContinuous C hL)
  refine ⟨F,hN.le.trans (L.mkContinuous_norm_le hC hL),?_⟩
  intro x
  exact (hF (T.rangeRestrict x)).trans (eval _ x rfl)
end

section
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]

def shift : ℝ × C(K,ℝ) →ₗ[ℝ] C(K,ℝ) × C(K,ℝ) where
  toFun x := (ContinuousMap.const _ x.1 + x.2,ContinuousMap.const _ x.1 - x.2)
  map_add' x y := by ext z <;> simp <;> ring
  map_smul' c x := by ext z <;> simp <;> ring

theorem shift_norm (c : ℝ) (f : C(K,ℝ)) : |c| + ‖f‖ ≤ ‖shift (c,f)‖ := by
  let R := ‖shift (c,f)‖
  have bounds (x : K) : |c+f x| ≤ R ∧ |c-f x| ≤ R := by
    have a := ((shift (c,f)).1).norm_coe_le_norm x
    have b := ((shift (c,f)).2).norm_coe_le_norm x
    exact ⟨a.trans (le_max_left _ _),b.trans (le_max_right _ _)⟩
  have pointwise (x : K) : |c|+|f x| ≤ R := by
    obtain ⟨a,b⟩ := bounds x
    rw [abs_le] at a b
    rcases le_total 0 c with h|h <;> rcases le_total 0 (f x) with g|g <;>
      simp [abs_of_nonneg,abs_of_nonpos,h,g] <;> linarith
  have hR := pointwise (Classical.arbitrary K)
  have hnorm : ‖f‖ ≤ R-|c| := (f.norm_le (by linarith [abs_nonneg (f (Classical.arbitrary K))])).mpr
    (fun x => by have := pointwise x; rw [Real.norm_eq_abs];linarith)
  linarith

theorem splitNorm (L : C(K,ℝ) →L[ℝ] ℝ) :
    ∃ G : (C(K,ℝ) × C(K,ℝ)) →L[ℝ] ℝ,
      (∀ z, 0 ≤ z.1 → 0 ≤ z.2 → 0 ≤ G z) ∧ ∀ f, G (f,-f) = L f := by
  let C := ‖L‖
  let A : (ℝ × C(K,ℝ)) →ₗ[ℝ] ℝ := C • LinearMap.fst .. + L.toLinearMap.comp (LinearMap.snd ..)
  have hh (x : ℝ × C(K,ℝ)) : ‖A x‖ ≤ C * ‖shift x‖ := by
    change ‖C*x.1+L x.2‖ ≤ _
    calc
      _ ≤ ‖C*x.1‖+‖L x.2‖ := norm_add_le _ _
      _ ≤ C * (|x.1|+‖x.2‖) := by
        rw [norm_mul, Real.norm_of_nonneg (norm_nonneg L),mul_add]
        exact add_le_add (le_refl _) (L.le_opNorm _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (shift_norm _ _) (norm_nonneg L)
  obtain ⟨G,hG,he⟩ := factor shift A C (norm_nonneg L) hh
  have hOne : G (1,1) = C := by simpa [shift,A] using he (1,0)
  refine ⟨G,?_,?_⟩
  · intro z h1 h2
    let M := ‖z‖
    have hM : 0 ≤ M := norm_nonneg z
    let w : C(K,ℝ) × C(K,ℝ) := M • (1,1) - z
    have hw : ‖w‖ ≤ M := by
      apply max_le
      · apply (ContinuousMap.norm_le _ hM).mpr
        intro x
        have v := (z.1.apply_le_norm x).trans (le_max_left ‖z.1‖ ‖z.2‖)
        change |M * 1 - z.1 x| ≤ M
        rw [mul_one,abs_le]
        exact ⟨by change z.1 x ≤ M at v;linarith,by have := h1 x;change 0 ≤ z.1 x at this;linarith⟩
      · apply (ContinuousMap.norm_le _ hM).mpr
        intro x
        have v := (z.2.apply_le_norm x).trans (le_max_right ‖z.1‖ ‖z.2‖)
        change |M * 1 - z.2 x| ≤ M
        rw [mul_one,abs_le]
        exact ⟨by change z.2 x ≤ M at v;linarith,by have := h2 x;change 0 ≤ z.2 x at this;linarith⟩
    have gb := (G.le_opNorm w).trans (mul_le_mul hG hw (norm_nonneg _) (norm_nonneg L))
    have upper := (le_abs_self (G w)).trans gb
    dsimp only [w] at upper
    rw [map_sub,map_smul,hOne,smul_eq_mul] at upper
    nlinarith
  · intro f
    simpa [shift,A] using he (0,f)
end

section
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]

theorem positiveRep (P : C(K,ℝ) →ₗ[ℝ] ℝ) (hP : ∀ f, 0 ≤ f → 0 ≤ P f) :
    ∃ μ : Measure K, μ.Regular ∧ IsFiniteMeasure μ ∧ ∀ f : C(K,ℝ), P f = ∫ x, f x ∂μ := by
  let U : C_c(K,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => P f.toContinuousMap
      map_add' := fun f g => P.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => P.map_smul c f.toContinuousMap
      monotone' := fun f g h => sub_nonneg.mp (by
        rw [← map_sub]
        exact hP _ (sub_nonneg.mpr h)) }
  refine ⟨RealRMK.rieszMeasure U,inferInstance,inferInstance,?_⟩
  intro f
  let g : C_c(K,ℝ) := ⟨f,HasCompactSupport.of_compactSpace _⟩
  exact (RealRMK.integral_rieszMeasure U g).symm

theorem signedRep (L : C(K,ℝ) →L[ℝ] ℝ) :
    ∃ μ ν : Measure K, μ.Regular ∧ ν.Regular ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ f : C(K,ℝ), L f = (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  cases isEmpty_or_nonempty K with
  | inl h =>
    refine ⟨0,0,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
    intro f
    have : f = 0 := Subsingleton.elim _ _
    simp [this]
  | inr h =>
    obtain ⟨G,hpos,hs⟩ := splitNorm L
    let P := G.toLinearMap.comp (LinearMap.inl ℝ C(K,ℝ) C(K,ℝ))
    let Q := G.toLinearMap.comp (LinearMap.inr ℝ C(K,ℝ) C(K,ℝ))
    obtain ⟨μ,hμ,fμ,iμ⟩ := positiveRep P (fun f hf => hpos (f,0) hf le_rfl)
    obtain ⟨ν,hν,fν,iν⟩ := positiveRep Q (fun f hf => hpos (0,f) le_rfl hf)
    refine ⟨μ,ν,hμ,hν,fμ,fν,?_⟩
    intro f
    rw [← iμ,← iν,← hs]
    change G (f,-f) = G (f,0) - G (0,f)
    rw [← map_sub]
    congr 1
    ext <;> simp
end

section
def intFun {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] : C(K,ℝ) →L[ℝ] ℝ :=
  let L : C(K,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_const_mul c _ }
  L.mkContinuous (μ.real univ) (fun f => by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall f.norm_coe_le_norm)
    change ‖∫ x, f x ∂μ‖ ≤ μ.real univ * ‖f‖
    simpa [mul_comm] using h)

theorem full : ∀ (X Y : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MeasurableSpace (X × Y)] [BorelSpace (X × Y)]
    (B : C(X,ℝ) →L[ℝ] C(Y,ℝ) →L[ℝ] ℝ),
    (∃ M : ℝ, 0 ≤ M ∧ ∀ a : (C(X,ℝ) × C(Y,ℝ)) →₀ ℝ,
      ‖Finsupp.linearCombination ℝ (fun p : C(X,ℝ) × C(Y,ℝ) => B p.1 p.2) a‖ ≤
        M * ‖Finsupp.linearCombination ℝ elementary a‖) ↔
    ∃ μ ν : Measure (X × Y), μ.Regular ∧ ν.Regular ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ u v, B u v = (∫ z : X × Y, u z.1 * v z.2 ∂μ) - ∫ z : X × Y, u z.1 * v z.2 ∂ν := by
  intro X Y _ _ _ _ _ _ _ _ B
  classical
  let T := Finsupp.linearCombination ℝ (elementary (X := X) (Y := Y))
  let val := fun p : C(X,ℝ) × C(Y,ℝ) => B p.1 p.2
  let A := Finsupp.linearCombination ℝ val
  constructor
  · rintro ⟨M,hM,h⟩
    obtain ⟨L,hL,he⟩ := factor T A M hM h
    obtain ⟨μ,ν,hm,hn,fm,fn,rep⟩ := signedRep L
    refine ⟨μ,ν,hm,hn,fm,fn,?_⟩
    intro u v
    have hx : L (elementary (u,v)) = B u v := by
      simpa [T,A,val] using he (Finsupp.single (u,v) 1)
    exact hx.symm.trans (rep _)
  · rintro ⟨μ,ν,hm,hn,fm,fn,rep⟩
    let L := intFun μ - intFun ν
    have hz : ⇑L.toLinearMap ∘ elementary = val := funext fun p => (rep p.1 p.2).symm
    refine ⟨‖L‖,L.opNorm_nonneg,?_⟩
    intro a
    change ‖A a‖ ≤ ‖L‖ * ‖T a‖
    have h : L (T a) = A a := by
      change L.toLinearMap (Finsupp.linearCombination ℝ elementary a) = _
      rw [Finsupp.apply_linearCombination,hz]
    exact h ▸ L.le_opNorm (T a)
end

end OMA.S_mo_293899

theorem OMA.solution : type_of% @OMA.S_mo_293899.main := by
  exact OMA.S_mo_293899.full
