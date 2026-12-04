import OMAStatements.S_mo_279670
import Mathlib

namespace OMA.X_mo_279670
open OMA.S_mo_279670 MeasureTheory Set Matrix

theorem profile_strictAnti (K : ℕ) (hK : 1 ≤ K) : StrictAntiOn (profile K) (Ici 0) := by
  intro s hs t ht hst
  simp only [mem_Ici] at hs ht
  unfold profile
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  apply Real.sqrt_lt_sqrt
  · positivity
  · have h1 : (0:ℝ) < K * (1 + s^2) := by positivity
    have h2 : (K:ℝ) * (1 + s^2) < K * (1 + t^2) := by
      apply mul_lt_mul_of_pos_left _ hK'; nlinarith
    have := one_div_lt_one_div_of_lt h1 h2
    linarith

theorem exists_linear_diff {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {ι : Type*} (p : ι → V) (hp : AffineIndependent ℝ p) (q : ι → W) :
    ∃ T : V →ₗ[ℝ] W, ∀ i j, T (p i) - T (p j) = q i - q j := by
  classical
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => (IsEmpty.false i).elim⟩
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p i₀).1 hp
  let b := Module.Basis.span hli
  let f := b.constr ℝ (fun i => q i - q i₀)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  have key : ∀ i, g (p i) - g (p i₀) = q i - q i₀ := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp
    · have e1 : ((b ⟨i, hi⟩ : Submodule.span ℝ _) : V) = p i -ᵥ p i₀ := by simp only [b, Module.Basis.span_apply]
      have e2 : f (b ⟨i, hi⟩) = q i - q i₀ := Module.Basis.constr_basis b ℝ _ _
      rw [← map_sub, ← vsub_eq_sub, ← e1, ← e2, ← hg]
      rfl
  refine ⟨g, fun i j => ?_⟩
  rw [← sub_sub_sub_cancel_right (g (p i)) (g (p j)) (g (p i₀)), key, key]
  abel


end OMA.X_mo_279670
namespace OMA.X_mo_279670
open OMA.S_mo_279670 MeasureTheory Set Matrix
open scoped MatrixOrder

theorem quad_shift {K : ℕ} (e : Fin K → Fin K → ℝ) (i₀ : Fin K) (hsymm : ∀ i j, e i j = e j i)
    (hdiag : e i₀ i₀ = 0) (x : Fin K → ℝ) :
    ∑ i, ∑ j, x i * x j * e i j - 2 * (∑ i, x i) * ∑ j, x j * e i₀ j =
      ∑ i, ∑ j, (x i - if i = i₀ then ∑ k, x k else 0) *
        (x j - if j = i₀ then ∑ k, x k else 0) * e i j := by
  set S := ∑ k, x k
  have h1 : ∀ i j, (x i - if i = i₀ then S else 0) * (x j - if j = i₀ then S else 0) * e i j
      = x i * x j * e i j - (if j = i₀ then x i * S * e i j else 0)
        - (if i = i₀ then S * x j * e i j else 0)
        + (if i = i₀ then (if j = i₀ then S * S * e i j else 0) else 0) := by
    intro i j; split_ifs <;> ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h2 : ∑ i, x i * S * e i i₀ = S * ∑ j, x j * e i₀ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hsymm]; ring
  have h3 : ∑ j, S * x j * e i₀ j = S * ∑ j, x j * e i₀ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have h4 : ∑ i, ∑ j, (if i = i₀ then S * x j * e i j else 0) = ∑ j, S * x j * e i₀ j := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h5 : ∑ i, ∑ j, (if i = i₀ then (if j = i₀ then S * S * e i j else 0) else 0) = 0 := by
    rw [Finset.sum_eq_single i₀]
    · simp [hdiag]
    · intro b _ hb; simp [hb]
    · simp
  rw [h2, h4, h5, h3]; ring

theorem sum_fin_reduce {K M : ℕ} (h : K ≤ M) (g : ℕ → ℝ) (hg : ∀ m, K ≤ m → g m = 0) :
    ∑ m : Fin M, g m = ∑ k : Fin K, g k := by
  rw [Fin.sum_univ_eq_sum_range g M, Fin.sum_univ_eq_sum_range g K]
  symm
  apply Finset.sum_subset
  · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
  · intro m _ hm'; simp only [Finset.mem_range, not_lt] at hm'; exact hg m hm'

theorem exists_points {K M : ℕ} (hK : 0 < K) (hKM : K ≤ M) (e : Fin K → Fin K → ℝ)
    (hsymm : ∀ i j, e i j = e j i) (hdiag : ∀ i, e i i = 0)
    (hneg : ∀ y : Fin K → ℝ, ∑ i, y i = 0 → ∑ i, ∑ j, y i * y j * e i j ≤ 0) :
    ∃ q : Fin K → Space M, ∀ i j, dist (q i) (q j) ^ 2 = e i j := by
  classical
  set i₀ : Fin K := ⟨0, hK⟩
  let G : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j => (e i₀ i + e i₀ j - e i j) / 2
  have hG : G.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j; simp only [G, conjTranspose_apply, of_apply, star_trivial, hsymm i j]; ring
    · intro x
      simp only [star_trivial, dotProduct, mulVec, G, of_apply]
      have hy := hneg (fun i => x i - if i = i₀ then ∑ k, x k else 0) (by
        simp [Finset.sum_sub_distrib])
      rw [← quad_shift e i₀ hsymm (hdiag i₀) x] at hy
      have h : ∀ i j, x i * ((e i₀ i + e i₀ j - e i j) / 2 * x j) =
          (1/2) * (x i * e i₀ i) * x j + (1/2) * x i * (x j * e i₀ j)
            - (1/2) * (x i * x j * e i j) := by intros; ring
      simp only [Finset.mul_sum, h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      nlinarith [hy]
  have h0 : (0 : Matrix (Fin K) (Fin K) ℝ) ≤ G := hG.nonneg
  set Q := CFC.sqrt G with hQ
  have hs : IsSelfAdjoint Q := (CFC.sqrt_nonneg G).isSelfAdjoint
  have hQt : Qᵀ = Q := by
    have := hs.star_eq
    simpa [Matrix.star_eq_conjTranspose] using this
  have hQQ : Q * Q = G := CFC.sqrt_mul_sqrt_self G h0
  have hsymQ : ∀ a b, Q a b = Q b a := fun a b => by
    rw [← transpose_apply Q a b, hQt]
  have hGe : ∀ i j, G i j = ∑ k, Q k i * Q k j := by
    intro i j; rw [← hQQ, mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hsymQ i k]
  refine ⟨fun i => WithLp.toLp 2 (fun m : Fin M => if h : (m : ℕ) < K then Q ⟨m, h⟩ i else 0),
    fun i j => ?_⟩
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Real.dist_eq, sq_abs]
  rw [sum_fin_reduce hKM (fun m => ((if h : m < K then Q ⟨m, h⟩ i else 0) -
      (if h : m < K then Q ⟨m, h⟩ j else 0)) ^ 2) (fun m hm => by
        simp [show ¬ m < K by omega])]
  simp only [Fin.is_lt, dif_pos, Fin.eta]
  have e1 : ∑ k : Fin K, (Q k i - Q k j) ^ 2 = G i i + G j j - 2 * G i j := by
    rw [hGe, hGe, hGe, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1]
  simp only [G, of_apply, hdiag]
  ring

end OMA.X_mo_279670
namespace OMA.X_mo_279670
open OMA.S_mo_279670 MeasureTheory Set Matrix

theorem realize_profile {N M K : ℕ} (hNM : N < M) (hK2 : 2 ≤ K) (hKN : K ≤ N + 1)
    (p : Fin K → Space N) (hp : AffineIndependent ℝ p) : realizes M p (profile K) := by
  classical
  have hK : 0 < K := by omega
  have hKM : K ≤ M := by omega
  have hKpos : (0:ℝ) < K := by exact_mod_cast hK
  set c : ℝ := 1 / K with hcdef
  let a : Fin K → Fin K → ℝ := fun i j => 1 / (1 + dist (p i) (p j) ^ 2)
  let e : Fin K → Fin K → ℝ := fun i j => if i = j then 0 else profile K (dist (p i) (p j)) ^ 2
  have hprof : ∀ t, profile K t ^ 2 = 1 + c * (1 / (1 + t ^ 2)) := by
    intro t; unfold profile; rw [Real.sq_sqrt (by positivity)]; rw [hcdef]; field_simp
  have hsymm : ∀ i j, e i j = e j i := by
    intro i j; simp only [e]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h, dist_comm]
  have hdiag : ∀ i, e i i = 0 := by intro i; simp [e]
  have hneg : ∀ y : Fin K → ℝ, ∑ i, y i = 0 → ∑ i, ∑ j, y i * y j * e i j ≤ 0 := by
    intro y hy
    have ha0 : ∀ i j, 0 ≤ a i j := fun i j => by positivity
    have ha1 : ∀ i j, a i j ≤ 1 := fun i j => by
      simp only [a]; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (dist (p i) (p j))]
    have haii : ∀ i, a i i = 1 := fun i => by simp [a]
    have hE : ∀ i j, e i j = (1 + c * a i j) - (if i = j then 1 + c else 0) := by
      intro i j; by_cases h : i = j
      · subst h; simp [e, haii]
      · simp [e, h, hprof, a]
    have step1 : ∑ i, ∑ j, y i * y j * e i j =
        c * ∑ i, ∑ j, y i * y j * a i j - (1 + c) * ∑ i, y i ^ 2 := by
      have : ∀ i j, y i * y j * e i j = y i * y j + c * (y i * y j * a i j) -
          (if i = j then (1 + c) * y i ^ 2 else 0) := by
        intro i j; rw [hE]; split_ifs with h
        · subst h; ring
        · ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, ← Finset.mul_sum, ← Finset.sum_mul, hy]
      ring
    have step2 : ∑ i, ∑ j, y i * y j * a i j ≤ (∑ i, |y i|) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
      calc y i * y j * a i j ≤ |y i * y j * a i j| := le_abs_self _
        _ = |y i| * |y j| * a i j := by rw [abs_mul, abs_mul, abs_of_nonneg (ha0 i j)]
        _ ≤ |y i| * |y j| * 1 := by
            apply mul_le_mul_of_nonneg_left (ha1 i j); positivity
        _ = |y i| * |y j| := mul_one _
    have step3 : (∑ i, |y i|) ^ 2 ≤ K * ∑ i, y i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |y i|)
      simpa [sq_abs] using this
    have hc : c * K = 1 := by rw [hcdef]; field_simp
    have hc0 : 0 ≤ c := by positivity
    have hQ : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (y i))
    rw [step1]
    have h4 := mul_le_mul_of_nonneg_left (step2.trans step3) hc0
    have h5 : c * (K * ∑ i, y i ^ 2) = ∑ i, y i ^ 2 := by rw [← mul_assoc, hc, one_mul]
    nlinarith
  obtain ⟨q, hq⟩ := exists_points hK hKM e hsymm hdiag hneg
  obtain ⟨T, hT⟩ := exists_linear_diff p hp q
  refine ⟨T, fun i j hij => ?_⟩
  have h1 : dist (T (p i)) (T (p j)) = dist (q i) (q j) := by
    rw [dist_eq_norm, dist_eq_norm, hT]
  rw [h1]
  have h2 : dist (q i) (q j) ^ 2 = profile K (dist (p i) (p j)) ^ 2 := by rw [hq]; simp [e, hij]
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 h2

end OMA.X_mo_279670
namespace OMA.X_mo_279670
open OMA.S_mo_279670 MeasureTheory Set Matrix

theorem cons_affInd {N n : ℕ} (x : Fin N → ℝ) (q : Fin n → Fin N → ℝ)
    (hq : AffineIndependent ℝ q) (hx : x ∉ affineSpan ℝ (range q)) :
    AffineIndependent ℝ (Fin.cons x q : Fin (n + 1) → Fin N → ℝ) := by
  let φ : Fin n ≃ {y : Fin (n + 1) // y ≠ 0} :=
    { toFun := fun j => ⟨j.succ, Fin.succ_ne_zero j⟩
      invFun := fun y => y.1.pred y.2
      left_inv := fun j => by simp
      right_inv := fun y => by ext; simp }
  have ha : AffineIndependent ℝ fun y : {y : Fin (n + 1) // y ≠ 0} =>
      (Fin.cons x q : Fin (n + 1) → Fin N → ℝ) y := by
    refine (affineIndependent_equiv φ).1 ?_
    have hc : ((fun y : {y : Fin (n + 1) // y ≠ 0} => (Fin.cons x q : Fin (n + 1) → Fin N → ℝ) y)
        ∘ φ) = q := by funext j; simp [φ]
    rw [hc]; exact hq
  refine ha.affineIndependent_of_notMem_span ?_
  have himg : (Fin.cons x q : Fin (n + 1) → Fin N → ℝ) '' {y | y ≠ 0} = range q := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.pred hy, ?_⟩
      conv_rhs => rw [← Fin.succ_pred y hy]
      rw [Fin.cons_succ]
    · rintro ⟨j, rfl⟩
      exact ⟨j.succ, Fin.succ_ne_zero j, by simp⟩
  rw [himg]; simpa using hx

theorem ae_affInd (N : ℕ) : ∀ n, n ≤ N + 1 →
    ∀ᵐ p : Fin n → (Fin N → ℝ), AffineIndependent ℝ p := by
  intro n
  induction n with
  | zero => intro _; exact ae_of_all _ (fun p => affineIndependent_of_subsingleton ℝ p)
  | succ n ih =>
    intro hn
    have ihn := ih (by omega)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin N → ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure (Fin N → ℝ))) 0
    have heq : ∀ z, e.symm z = (Fin.cons z.1 z.2 : Fin (n + 1) → Fin N → ℝ) := by
      intro z; simp [e]; rfl
    let B : Set ((Fin N → ℝ) × (Fin n → Fin N → ℝ)) :=
      {z | ¬ AffineIndependent ℝ (Fin.cons z.1 z.2 : Fin (n + 1) → Fin N → ℝ)}
    have hBmeas : MeasurableSet B := by
      have hc : IsClosed {p : Fin (n + 1) → Fin N → ℝ | ¬ AffineIndependent ℝ p} :=
        (isOpen_setOfPred_affineIndependent (𝕜 := ℝ)).isClosed_compl
      have : B = e.symm ⁻¹' {p | ¬ AffineIndependent ℝ p} := by ext z; simp [B, heq]
      rw [this]; exact e.symm.measurable hc.measurableSet
    have hprod : ∀ᵐ z ∂((volume : Measure (Fin N → ℝ)).prod
        (Measure.pi fun _ : Fin n => (volume : Measure (Fin N → ℝ)))),
        AffineIndependent ℝ (Fin.cons z.1 z.2 : Fin (n + 1) → Fin N → ℝ) := by
      rw [ae_iff]
      show ((volume : Measure (Fin N → ℝ)).prod
        (Measure.pi fun _ : Fin n => (volume : Measure (Fin N → ℝ)))) B = 0
      rw [Measure.prod_apply_symm hBmeas]
      have hz : (fun q : Fin n → Fin N → ℝ => (volume : Measure (Fin N → ℝ))
          ((fun x => (x, q)) ⁻¹' B)) =ᵐ[Measure.pi fun _ : Fin n => volume] 0 := by
        have ihn' : ∀ᵐ q ∂(Measure.pi fun _ : Fin n => (volume : Measure (Fin N → ℝ))),
            AffineIndependent ℝ q := by
          simpa [MeasureTheory.volume_pi] using ihn
        filter_upwards [ihn'] with q hq
        have hsub : (fun x => (x, q)) ⁻¹' B ⊆ (affineSpan ℝ (range q) : Set (Fin N → ℝ)) := by
          intro x hx
          by_contra hxs
          exact hx (cons_affInd x q hq hxs)
        have hne : affineSpan ℝ (range q) ≠ ⊤ := by
          rw [Ne, hq.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simp; omega
        exact measure_mono_null hsub (Measure.addHaar_affineSubspace _ _ hne)
      rw [lintegral_congr_ae hz]; simp
    rw [← hmp.map_eq, e.measurableEmbedding.ae_map_iff] at hprod
    rw [MeasureTheory.volume_pi]
    filter_upwards [hprod] with p hp
    have : (Fin.cons (e p).1 (e p).2 : Fin (n + 1) → Fin N → ℝ) = p := by
      rw [← heq, e.symm_apply_apply]
    rwa [this] at hp

theorem ae_affInd_toLp {N K : ℕ} (hK : K ≤ N + 1) :
    ∀ᵐ p : Fin K → Fin N → ℝ, AffineIndependent ℝ (fun i => (WithLp.toLp 2 (p i) : Space N)) := by
  filter_upwards [ae_affInd N K hK] with p hp
  have := hp.map' ((WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.toAffineMap)
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.injective
  exact this

theorem dense_affInd {N K : ℕ} (hK : K ≤ N + 1) :
    Dense {p : Fin K → Space N | AffineIndependent ℝ p} := by
  have hd := Measure.dense_of_ae (ae_affInd_toLp (N := N) hK)
  let f : (Fin K → Fin N → ℝ) → (Fin K → Space N) := fun p i => WithLp.toLp 2 (p i)
  have hf : Continuous f := continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_apply i)
  have hsurj : Function.Surjective f := fun p => ⟨fun i => WithLp.ofLp (p i), by funext i; simp [f]⟩
  have := hsurj.denseRange.dense_image hf hd
  change Dense (f '' (f ⁻¹' {p | AffineIndependent ℝ p})) at this
  rwa [Set.image_preimage_eq _ hsurj] at this

end OMA.X_mo_279670
namespace OMA.X_mo_279670
open OMA.S_mo_279670 MeasureTheory Set Matrix

def vtx {N K : ℕ} (hK : N + 2 ≤ K) (b : Fin N) : Fin K := ⟨b.val + 1, by have := b.isLt; omega⟩
def i0 {N K : ℕ} (hK : N + 2 ≤ K) : Fin K := ⟨0, by omega⟩
def qi {N K : ℕ} (hK : N + 2 ≤ K) : Fin K := ⟨N + 1, by omega⟩
noncomputable def Mat {N K : ℕ} (hK : N + 2 ≤ K) (p : Fin K → Space N) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b => (p (vtx hK b) - p (i0 hK)) a
noncomputable def yv {N K : ℕ} (hK : N + 2 ≤ K) (p : Fin K → Space N) : Fin N → ℝ :=
  fun a => (p (qi hK) - p (i0 hK)) a
noncomputable def Dt {N K : ℕ} (hK : N + 2 ≤ K) (p : Fin K → Space N) : ℝ := (Mat hK p).det
noncomputable def mu {N K : ℕ} (hK : N + 2 ≤ K) (p : Fin K → Space N) : Fin N → ℝ :=
  (Mat hK p).adjugate *ᵥ yv hK p

theorem obstruct {N K M : ℕ} (hN : 0 < N) (hK : N + 2 ≤ K) (p : Fin K → Space N)
    (h1 : 0 < Dt hK p) (h2 : ∀ b, 0 < mu hK p b) (h3 : ∑ b, mu hK p b < Dt hK p)
    (h4 : ∀ b, dist (p (qi hK)) (p (i0 hK)) < dist (p (vtx hK b)) (p (i0 hK)))
    (f : ℝ → ℝ) (hf : StrictAntiOn f (Ici 0)) : ¬ realizes M p f := by
  rintro ⟨T, hT⟩
  set D := Dt hK p with hD
  set μ := mu hK p with hμ
  have hmul : Mat hK p *ᵥ μ = D • yv hK p := by
    simp only [μ, mu, D, Dt, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have hD0 : D ≠ 0 := h1.ne'
  have key : ∀ a, (p (qi hK) - p (i0 hK)) a = ∑ b, μ b / D * (p (vtx hK b) - p (i0 hK)) a := by
    intro a
    have h := congrFun hmul a
    simp only [mulVec, dotProduct, Mat, of_apply, Pi.smul_apply, smul_eq_mul, yv] at h
    have e : ∑ b, μ b / D * (p (vtx hK b) - p (i0 hK)) a =
        (∑ b, (p (vtx hK b) - p (i0 hK)) a * μ b) / D := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [e, h, mul_div_cancel_left₀ _ hD0]
  have hvec : p (qi hK) - p (i0 hK) = ∑ b, (μ b / D) • (p (vtx hK b) - p (i0 hK)) := by
    ext a
    rw [key a]
    simp
  have hTv : T (p (qi hK)) - T (p (i0 hK)) =
      ∑ b, (μ b / D) • (T (p (vtx hK b)) - T (p (i0 hK))) := by
    rw [← map_sub, hvec, map_sum]
    simp only [map_smul, map_sub]
  have hq0 : qi hK ≠ i0 hK := by simp [qi, i0, Fin.ext_iff]
  have hb0 : ∀ b, vtx hK b ≠ i0 hK := by intro b; simp [vtx, i0, Fin.ext_iff]
  have eq_q : ‖T (p (qi hK)) - T (p (i0 hK))‖ = f (dist (p (qi hK)) (p (i0 hK))) := by
    rw [← dist_eq_norm]; exact hT _ _ hq0
  have eq_b : ∀ b, ‖T (p (vtx hK b)) - T (p (i0 hK))‖ = f (dist (p (vtx hK b)) (p (i0 hK))) :=
    fun b => by rw [← dist_eq_norm]; exact hT _ _ (hb0 b)
  have hlt : ∀ b, f (dist (p (vtx hK b)) (p (i0 hK))) < f (dist (p (qi hK)) (p (i0 hK))) :=
    fun b => hf (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg) (h4 b)
  set fq := f (dist (p (qi hK)) (p (i0 hK))) with hfq
  have hfq0 : 0 ≤ fq := by rw [← eq_q]; exact norm_nonneg _
  have hl : ∀ b, 0 < μ b / D := fun b => div_pos (h2 b) h1
  have hsuml : ∑ b, μ b / D ≤ 1 := by
    rw [← Finset.sum_div, div_le_one h1]; exact h3.le
  have hle : fq ≤ ∑ b, (μ b / D) * f (dist (p (vtx hK b)) (p (i0 hK))) := by
    rw [← eq_q, hTv]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (hl b).le, eq_b]
  have hlt2 : ∑ b, (μ b / D) * f (dist (p (vtx hK b)) (p (i0 hK))) < ∑ b, (μ b / D) * fq :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun b _ => mul_lt_mul_of_pos_left (hlt b) (hl b))
  have hle2 : ∑ b, (μ b / D) * fq ≤ fq := by
    rw [← Finset.sum_mul]; nlinarith
  linarith

end OMA.X_mo_279670
namespace OMA.X_mo_279670
open OMA.S_mo_279670 MeasureTheory Set Matrix

theorem cont_entry {N K : ℕ} (i j : Fin K) (a : Fin N) :
    Continuous (fun p : Fin K → Space N => (p i - p j) a) :=
  (PiLp.continuous_apply 2 _ a).comp ((continuous_apply i).sub (continuous_apply j))

theorem cont_Mat {N K : ℕ} (hK : N + 2 ≤ K) : Continuous (fun p : Fin K → Space N => Mat hK p) :=
  continuous_matrix fun a b => cont_entry _ _ a

theorem cont_Dt {N K : ℕ} (hK : N + 2 ≤ K) : Continuous (fun p : Fin K → Space N => Dt hK p) :=
  (cont_Mat hK).matrix_det

theorem cont_mu {N K : ℕ} (hK : N + 2 ≤ K) (b : Fin N) :
    Continuous (fun p : Fin K → Space N => mu hK p b) := by
  have hy : Continuous (fun p : Fin K → Space N => yv hK p) :=
    continuous_pi fun a => cont_entry _ _ a
  exact (continuous_apply b).comp ((cont_Mat hK).matrix_adjugate.matrix_mulVec hy)

/-- The set of configurations certified by the obstruction. -/
def good {N K : ℕ} (hK : N + 2 ≤ K) (R : ℝ) : Set (Fin K → Space N) :=
  {p | 0 < Dt hK p} ∩ {p | ∀ b, 0 < mu hK p b} ∩ {p | ∑ b, mu hK p b < Dt hK p} ∩
    {p | ∀ b, dist (p (qi hK)) (p (i0 hK)) < dist (p (vtx hK b)) (p (i0 hK))} ∩
    {p | ∀ i j, i ≠ j → 0 < dist (p i) (p j)} ∩ {p | ∀ i, ‖p i‖ < R}

theorem isOpen_good {N K : ℕ} (hK : N + 2 ≤ K) (R : ℝ) : IsOpen (good (N := N) hK R) := by
  refine IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter ?_ ?_) ?_) ?_) ?_) ?_
  · exact isOpen_lt continuous_const (cont_Dt hK)
  · rw [ofPred_forall]; exact isOpen_iInter_of_finite fun b => isOpen_lt continuous_const (cont_mu hK b)
  · exact isOpen_lt (continuous_finsetSum _ fun b _ => cont_mu hK b) (cont_Dt hK)
  · rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun b =>
      isOpen_lt ((continuous_apply _).dist (continuous_apply _))
        ((continuous_apply _).dist (continuous_apply _))
  · simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : i = j
    · simp [h]
    · exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const ((continuous_apply i).dist (continuous_apply j))
  · rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const

end OMA.X_mo_279670
namespace OMA.X_mo_279670
open OMA.S_mo_279670 MeasureTheory Set Matrix

noncomputable def gref (N : ℕ) (k : ℕ) (a : Fin N) : ℝ :=
  if k = 0 then 0 else if k ≤ N then (if a.val + 1 = k then 1 else 0)
  else if k = N + 1 then 1 / ((N : ℝ) + 1) else (if a.val = 0 then -(k : ℝ) else 0)

noncomputable def rref (N K : ℕ) (s : ℝ) (k : Fin K) : Space N :=
  WithLp.toLp 2 (fun a => s * gref N k.val a)

theorem rref_apply (N K : ℕ) (s : ℝ) (k : Fin K) (a : Fin N) :
    (rref N K s k) a = s * gref N k.val a := rfl

theorem Mat_rref {N K : ℕ} (hK : N + 2 ≤ K) (s : ℝ) :
    Mat hK (rref N K s) = s • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext a b
  have hb : b.val + 1 ≤ N := b.isLt
  simp only [Mat, of_apply, PiLp.sub_apply, rref_apply, vtx, i0, gref, Matrix.smul_apply,
    one_apply, smul_eq_mul]
  simp [hb, Fin.ext_iff]

theorem yv_rref {N K : ℕ} (hK : N + 2 ≤ K) (s : ℝ) :
    yv hK (rref N K s) = fun _ => s * (1 / ((N : ℝ) + 1)) := by
  funext a; simp [yv, rref_apply, gref, qi, i0]

theorem Dt_rref {N K : ℕ} (hK : N + 2 ≤ K) (s : ℝ) : Dt hK (rref N K s) = s ^ N := by
  simp [Dt, Mat_rref, det_smul]

theorem mu_rref {N K : ℕ} (hK : N + 2 ≤ K) (s : ℝ) :
    mu hK (rref N K s) = fun _ => s ^ (N - 1) * (s * (1 / ((N : ℝ) + 1))) := by
  funext b
  simp [mu, Mat_rref, adjugate_smul, yv_rref, mulVec, dotProduct, one_apply]

theorem sum_sq_dist {N : ℕ} (x y : Space N) : dist x y ^ 2 = ∑ a, (x a - y a) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.dist_eq, sq_abs]

end OMA.X_mo_279670
namespace OMA.X_mo_279670
open OMA.S_mo_279670 MeasureTheory Set Matrix

theorem gref_sum_cases {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (k = 0 ∧ ∑ a, gref N k a = 0) ∨ (1 ≤ k ∧ k ≤ N ∧ ∑ a, gref N k a = 1) ∨
    (k = N + 1 ∧ ∑ a, gref N k a = N / ((N : ℝ) + 1)) ∨
    (N + 2 ≤ k ∧ ∑ a, gref N k a = -(k : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · left; refine ⟨h0, ?_⟩; simp [gref, h0]
  by_cases hkN : k ≤ N
  · right; left; refine ⟨hpos, hkN, ?_⟩
    have : ∀ a : Fin N, gref N k a = if a = ⟨k - 1, by omega⟩ then 1 else 0 := by
      intro a
      by_cases h : a.val + 1 = k
      · have : a = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
        simp [gref, show k ≠ 0 by omega, hkN, h, this] <;> omega
      · have : a ≠ ⟨k - 1, by omega⟩ := fun e => h (by rw [e]; simp; omega)
        simp [gref, show k ≠ 0 by omega, hkN, h, this]
    simp [this]
  by_cases hk1 : k = N + 1
  · right; right; left; refine ⟨hk1, ?_⟩
    simp [gref, hk1]
    field_simp
  · right; right; right; refine ⟨by omega, ?_⟩
    have : ∀ a : Fin N, gref N k a = if a = ⟨0, hN⟩ then -(k : ℝ) else 0 := by
      intro a
      simp only [gref, show k ≠ 0 by omega, hkN, hk1, if_false, Fin.ext_iff]
    simp [this]

theorem gref_inj {N : ℕ} (hN : 0 < N) (i j : ℕ) (h : ∀ a, gref N i a = gref N j a) : i = j := by
  have hs : ∑ a, gref N i a = ∑ a, gref N j a := Finset.sum_congr rfl fun a _ => h a
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have ht0 : (0:ℝ) < N / ((N:ℝ) + 1) := by positivity
  have ht1 : (N:ℝ) / ((N:ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have castI : ∀ k : ℕ, N + 2 ≤ k → (2:ℝ) ≤ k := fun k hk => by exact_mod_cast (by omega : 2 ≤ k)
  rcases gref_sum_cases hN i with ⟨hi, hsi⟩ | ⟨hi1, hi2, hsi⟩ | ⟨hi, hsi⟩ | ⟨hi, hsi⟩ <;>
  rcases gref_sum_cases hN j with ⟨hj, hsj⟩ | ⟨hj1, hj2, hsj⟩ | ⟨hj, hsj⟩ | ⟨hj, hsj⟩ <;>
  rw [hsi, hsj] at hs <;>
  first
  | omega
  | (exfalso; linarith)
  | (exfalso; linarith [castI j hj])
  | (exfalso; linarith [castI i hi])
  | (exact_mod_cast neg_inj.mp hs)
  | skip
  -- remaining: both vertices
  by_contra hne
  have := h ⟨i - 1, by omega⟩
  simp [gref, show i ≠ 0 by omega, hi2, show j ≠ 0 by omega, hj2, show i - 1 + 1 = i by omega,
    show ¬ (i - 1 + 1 = j) by omega] at this <;> exact absurd this hne

theorem gref_sq_le {N K : ℕ} (hK : N + 2 ≤ K) (k : ℕ) (hk : k < K) (a : Fin N) :
    gref N k a ^ 2 ≤ (K : ℝ) ^ 2 := by
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hkK : (k:ℝ) ≤ K := by exact_mod_cast hk.le
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have ht : 1 / ((N:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have ht0 : 0 ≤ 1 / ((N:ℝ) + 1) := by positivity
  unfold gref
  split_ifs <;> nlinarith

theorem rref_good {N K : ℕ} (hN : 0 < N) (hK : N + 2 ≤ K) (R : ℝ) (hR : 0 < R) :
    rref N K (R / (2 * K * (N + 1))) ∈ good hK R := by
  set s := R / (2 * (K:ℝ) * (N + 1)) with hs
  have hKpos : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hs0 : 0 < s := by positivity
  set t : ℝ := 1 / ((N:ℝ) + 1) with ht
  have ht0 : 0 < t := by positivity
  have hNt : (N:ℝ) * t < 1 := by
    rw [ht, mul_one_div, div_lt_one (by positivity)]; linarith
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [mem_ofPred_eq, Dt_rref]; positivity
  · intro b; simp only [mu_rref]; positivity
  · simp only [mem_ofPred_eq, mu_rref, Dt_rref, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hp : s ^ (N - 1) * s = s ^ N := by rw [← pow_succ]; congr 1; omega
    have hsN : 0 < s ^ N := by positivity
    have : (N:ℝ) * (s ^ (N - 1) * (s * t)) = (N * t) * s ^ N := by rw [← hp]; ring
    rw [this]; nlinarith
  · intro b
    apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
    rw [sum_sq_dist, sum_sq_dist]
    have e1 : ∀ a : Fin N, ((rref N K s (qi hK)) a - (rref N K s (i0 hK)) a) ^ 2 = (s * t) ^ 2 := by
      intro a; simp [rref_apply, gref, qi, i0, ht]
    have e2 : ∀ a : Fin N, ((rref N K s (vtx hK b)) a - (rref N K s (i0 hK)) a) ^ 2 =
        if a = b then s ^ 2 else 0 := by
      intro a
      have hb : b.val + 1 ≤ N := b.isLt
      by_cases hab : a = b
      · subst hab; simp [rref_apply, gref, vtx, i0, hb]
      · have : ¬ (a.val + 1 = b.val + 1) := fun e => hab (Fin.ext (by omega))
        simp [rref_apply, gref, vtx, i0, hb, this, hab]
        intro e; exact absurd (Fin.ext e) hab
    simp only [e1, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have : (N:ℝ) * t ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg s, pow_pos hs0 2]
  · intro i j hij
    apply dist_pos.2
    intro heq
    apply hij
    apply Fin.ext
    apply gref_inj hN
    intro a
    have := congrArg (fun x : Space N => x a) heq
    simp only [rref_apply] at this
    exact mul_left_cancel₀ hs0.ne' this
  · intro k
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hR]
    have hsK : s * K = R / (2 * (N + 1)) := by rw [hs]; field_simp
    calc ∑ a, ‖(rref N K s k) a‖ ^ 2 ≤ ∑ a : Fin N, (s * K) ^ 2 := by
          apply Finset.sum_le_sum; intro a _
          rw [rref_apply, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_left (gref_sq_le hK k.val k.isLt a) (sq_nonneg s)
      _ = N * (R / (2 * (N + 1))) ^ 2 := by simp [hsK]
      _ < R ^ 2 := by
          rw [div_pow, mul_div_assoc']
          rw [div_lt_iff₀ (by positivity)]
          have h4 : (N:ℝ) < (2 * (N + 1)) ^ 2 := by nlinarith
          nlinarith [mul_lt_mul_of_pos_left h4 (pow_pos hR 2)]

end OMA.X_mo_279670
namespace OMA.X_mo_279670
open OMA.S_mo_279670 MeasureTheory Set Matrix

theorem main_proof : ∀ N M K : ℕ, 0 < N → N < M →
    (K ≤ 1 → ∀ (p : Fin K → Space N) (f : ℝ → ℝ), realizes M p f) ∧
    (2 ≤ K → K ≤ N + 1 →
      StrictAntiOn (profile K) (Ici 0) ∧
      (∀ p : Fin K → Space N, AffineIndependent ℝ p → realizes M p (profile K)) ∧
      IsOpen {p : Fin K → Space N | AffineIndependent ℝ p} ∧
      Dense {p : Fin K → Space N | AffineIndependent ℝ p} ∧
      (∀ᵐ p : Fin K → Fin N → ℝ, AffineIndependent ℝ (fun i => (WithLp.toLp 2 (p i) : Space N)))) ∧
    (N + 2 ≤ K → ∀ R : ℝ, 0 < R → ∃ U : Set (Fin K → Space N),
      IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, Function.Injective p ∧
        (∀ i, ‖p i‖ < R) ∧ ∀ f : ℝ → ℝ, StrictAntiOn f (Ici 0) → ¬ realizes M p f) := by
  intro N M K hN hNM
  refine ⟨?_, ?_, ?_⟩
  · intro hK p f
    refine ⟨0, fun i j hij => ?_⟩
    exfalso; apply hij; apply Fin.ext
    have := i.isLt; have := j.isLt; omega
  · intro hK2 hKN
    exact ⟨profile_strictAnti K (by omega), fun p hp => realize_profile hNM hK2 hKN p hp,
      isOpen_setOfPred_affineIndependent, dense_affInd hKN, ae_affInd_toLp hKN⟩
  · intro hK R hR
    refine ⟨good hK R, isOpen_good hK R, ⟨_, rref_good hN hK R hR⟩, fun p hp => ?_⟩
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hp
    refine ⟨fun i j hij => ?_, h6, fun f hf => obstruct hN hK p h1 h2 h3 h4 f hf⟩
    by_contra hne
    have := h5 i j hne
    rw [hij, dist_self] at this
    exact lt_irrefl _ this

end OMA.X_mo_279670

theorem OMA.solution : type_of% @OMA.S_mo_279670.main := OMA.X_mo_279670.main_proof
