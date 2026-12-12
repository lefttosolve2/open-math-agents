import OMAStatements.S_mo_47312

open scoped CStarAlgebra ComplexOrder
namespace OMA.S_mo_47312

section
open scoped IsMulCommutative
open Filter Topology
private theorem continuous_split_quotient {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg₀ : ∀ x, 0 ≤ g x) (hfg : ∀ x, |f x| ≤ g x ^ 2) :
    Continuous (fun x => f x / g x) := by
  have bound (x : X) : |f x / g x| ≤ g x := by
    by_cases h : g x = 0
    · simp [h]
    · rw [abs_div, abs_of_nonneg (hg₀ x), div_le_iff₀ (lt_of_le_of_ne (hg₀ x) (Ne.symm h))]
      simpa [pow_two] using hfg x
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : g x = 0
  · rw [ContinuousAt]
    simp only [hx, div_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (g := g) (fun _ => norm_nonneg _) (fun y => by rw [Real.norm_eq_abs]; exact bound y)
    simpa only [hx] using (show Tendsto g (𝓝 x) (𝓝 (g x)) from hg.continuousAt)
  · exact hf.continuousAt.div hg.continuousAt hx

theorem split_root {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a c : A) (ha : 0 ≤ a) (hc : 0 ≤ c) (comm : Commute a c) :
    ∃ u : A, IsSelfAdjoint u ∧ CFC.sqrt (a+c) * u = a-c ∧ u * u ≤ a+c := by
  let R := StarAlgebra.adjoin ℂ ({a, c} : Set A)
  have commute_pair : ∀ x ∈ ({a,c} : Set A), ∀ y ∈ ({a,c} : Set A), x * y = y * x := by
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact comm.eq
    · exact comm.eq.symm
    · rfl
  let _ : IsMulCommutative R := StarAlgebra.isMulCommutative_adjoin ℂ commute_pair (by
    intro x hx y hy
    have hy' : star y = y := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ha.star_eq
      · exact hc.star_eq
    rw [hy']
    exact commute_pair x hx y hy)
  let S := R.topologicalClosure
  let _ : IsClosed (S : Set A) := R.isClosed_topologicalClosure
  let _ : CommRing S := R.commRingTopologicalClosure mul_comm
  let _ : NormedCommRing S := { SubringClass.toNormedRing S with mul_comm := mul_comm }
  let _ : CommCStarAlgebra S := { }
  have aS : a ∈ S := R.le_topologicalClosure (StarAlgebra.mem_adjoin_of_mem ℂ (s := ({a,c} : Set A)) (by simp))
  have cS : c ∈ S := R.le_topologicalClosure (StarAlgebra.mem_adjoin_of_mem ℂ (s := ({a,c} : Set A)) (by simp))
  have sqrtS {x : A} (hx : x ∈ S) (h : 0 ≤ x) : CFC.sqrt x ∈ S := by
    rw [CFC.sqrt, cfcₙ_nnreal_eq_real _ _ h]
    exact cfcₙ_mem _ hx
  let a' : S := ⟨a, aS⟩
  let c' : S := ⟨c, cS⟩
  let r' : S := ⟨CFC.sqrt (a + c), sqrtS (add_mem aS cS) (add_nonneg ha hc)⟩

  let e := gelfandStarTransform S
  let X := WeakDual.characterSpace ℂ S
  let ev (x : X) : S →⋆ₐ[ℂ] ℂ :=
    (ContinuousMap.evalStarAlgHom ℂ ℂ x).comp e.toStarAlgHom
  have real_image (s : S) (hs : IsSelfAdjoint (s : A)) (x : X) :
      ((ev x s).re : ℂ) = ev x s := by
    apply Complex.conj_eq_iff_re.mp
    change star (ev x s) = ev x s
    rw [← map_star, show star s = s from Subtype.ext hs.star_eq]
  have nonneg_image (s : S) (hs : 0 ≤ (s : A)) (x : X) : 0 ≤ (ev x s).re := by
    let q : S := ⟨CFC.sqrt (s : A), sqrtS s.property hs⟩
    have hq : q * q = s := Subtype.ext (CFC.sqrt_mul_sqrt_self _ hs)
    have hreal := real_image q (CFC.sqrt_nonneg _).isSelfAdjoint x
    rw [← hq, map_mul, ← hreal, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_self_nonneg _
  let f (x : X) : ℝ := (ev x a').re - (ev x c').re
  let g (x : X) : ℝ := (ev x r').re
  have gf (x : X) : g x ^ 2 = (ev x a').re + (ev x c').re := by
    have hr : r' * r' = a' + c' := Subtype.ext (CFC.sqrt_mul_sqrt_self _ (add_nonneg ha hc))
    have hh := congrArg (fun z : S => (ev x z).re) hr
    change (ev x (r' * r')).re = (ev x (a' + c')).re at hh
    rw [map_mul, map_add, ← real_image r' (CFC.sqrt_nonneg _).isSelfAdjoint x,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.add_re] at hh
    simpa only [g, pow_two] using hh
  have hf : Continuous f := (Complex.continuous_re.comp (e a').continuous).sub
    (Complex.continuous_re.comp (e c').continuous)
  have hg : Continuous g := Complex.continuous_re.comp (e r').continuous
  have hg₀ (x : X) : 0 ≤ g x := nonneg_image r' (CFC.sqrt_nonneg _) x
  have hfg (x : X) : |f x| ≤ g x ^ 2 := by
    rw [gf, abs_le]
    have ha₀ := nonneg_image a' ha x
    have hc₀ := nonneg_image c' hc x
    dsimp only [f]
    constructor <;> linarith
  let w (x : X) := f x / g x
  have hw : Continuous w := continuous_split_quotient hf hg hg₀ hfg
  have mul_w (x : X) : g x * w x = f x := by
    by_cases h : g x = 0
    · have hf₀ := hfg x
      rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hf₀
      have : f x = 0 := abs_eq_zero.mp (le_antisymm hf₀ (abs_nonneg _))
      simp [h, this]
    · exact mul_div_cancel₀ _ h
  have abs_w (x : X) : |w x| ≤ g x := by
    by_cases h : g x = 0
    · simp [w, h]
    · change |f x / g x| ≤ g x
      rw [abs_div, abs_of_nonneg (hg₀ x), div_le_iff₀ (lt_of_le_of_ne (hg₀ x) (Ne.symm h))]
      simpa [pow_two] using hfg x

  let W : C(X, ℂ) := ⟨fun x => (w x : ℂ), Complex.continuous_ofReal.comp hw⟩
  let u' := e.symm W
  have hu' (x : X) : ev x u' = (w x : ℂ) := by
    change e (e.symm W) x = _
    rw [e.apply_symm_apply]
    rfl
  have huSA : star u' = u' := by
    apply e.injective
    ext x
    change ev x (star u') = ev x u'
    rw [map_star, hu']
    simp
  have product : r' * u' = a' - c' := by
    apply e.injective
    ext x
    change ev x (r' * u') = ev x (a' - c')
    rw [map_mul, map_sub, hu', ← real_image r' (CFC.sqrt_nonneg _).isSelfAdjoint x,
      ← real_image a' ha.isSelfAdjoint x, ← real_image c' hc.isSelfAdjoint x,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (mul_w x)
  let d (x : X) := Real.sqrt ((ev x a').re + (ev x c').re - w x ^ 2)
  have hd (x : X) : d x * d x = (ev x a').re + (ev x c').re - w x ^ 2 := by
    have habs := abs_w x
    have hg₀' := hg₀ x
    have hsquare : w x ^ 2 ≤ g x ^ 2 := by
      nlinarith [abs_le.mp habs, sq_nonneg (g x - w x), sq_nonneg (g x + w x),
        mul_nonneg (sub_nonneg.mpr (abs_le.mp habs).2)
          (show 0 ≤ g x + w x by linarith [(abs_le.mp habs).1])]
    exact Real.mul_self_sqrt (sub_nonneg.mpr ((gf x) ▸ hsquare))
  have hdcont : Continuous d := Real.continuous_sqrt.comp
    (((Complex.continuous_re.comp (e a').continuous).add
      (Complex.continuous_re.comp (e c').continuous)).sub (hw.pow 2))
  let D : C(X, ℂ) := ⟨fun x => (d x : ℂ), Complex.continuous_ofReal.comp hdcont⟩
  let v' := e.symm D
  have hv' (x : X) : ev x v' = (d x : ℂ) := by
    change e (e.symm D) x = _
    rw [e.apply_symm_apply]
    rfl
  have residual : star v' * v' = a' + c' - u' * u' := by
    apply e.injective
    ext x
    change ev x (star v' * v') = ev x (a' + c' - u' * u')
    rw [map_mul, map_star, map_sub, map_add, map_mul, hu', hv',
      ← real_image a' ha.isSelfAdjoint x, ← real_image c' hc.isSelfAdjoint x]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (by simpa [pow_two] using hd x)

  refine ⟨(u' : A), ?_, congrArg Subtype.val product, ?_⟩
  · exact congrArg Subtype.val huSA
  · rw [← sub_nonneg]
    have hr := congrArg Subtype.val residual
    change star (v' : A) * (v' : A) = a + c - (u' : A) * (u' : A) at hr
    rw [← hr]
    exact star_mul_self_nonneg _

end

private theorem realBlockBound {p q : ℝ} {y : ℂ} (hp : 0 < p)
    (h : BlockPos (p • (1 : ℂ)) y (q • (1 : ℂ))) : y.re ^ 2 ≤ p * q := by
  have htest := (Complex.nonneg_iff.mp (h (-(y.re : ℂ)) (p : ℂ))).1
  simp [Algebra.smul_def, Complex.mul_re] at htest
  apply le_of_mul_le_mul_left _ hp
  nlinarith

private theorem blockPos_swap {p q y : ℂ} (h : BlockPos p y q) : BlockPos q (star y) p := by
  intro u v
  simpa only [star_star, add_assoc, add_comm, add_left_comm] using h v u

theorem sharp (r k t : ℝ) (hr : 0 ≤ r) (hk : 0 ≤ k) (he : r ^ 2 + k ^ 2 = 1)
    (y z : ℂ) (hs : y + z = (t : ℂ))
    (hy : BlockPos (((1 + r) / 2 : ℝ) • (1 : ℂ)) y (((1 - r) / 2 : ℝ) • (1 : ℂ)))
    (hz : BlockPos (((1 - r) / 2 : ℝ) • (1 : ℂ)) z (((1 + r) / 2 : ℝ) • (1 : ℂ))) :
    t ≤ k := by
  have hp : 0 < (1 + r) / 2 := by linarith
  have hyb := realBlockBound hp hy
  have hzb := realBlockBound hp (blockPos_swap hz)
  rw [Complex.star_def, Complex.conj_re] at hzb
  have hprod : ((1 + r) / 2) * ((1 - r) / 2) = (k / 2) ^ 2 := by nlinarith
  rw [hprod] at hyb hzb
  have hun : 0 ≤ k / 2 := by positivity
  have hy' : y.re ≤ k / 2 := by
    by_contra! hn
    exact (not_lt_of_ge hyb) (pow_lt_pow_left₀ hn hun (by decide))
  have hz' : z.re ≤ k / 2 := by
    by_contra! hn
    exact (not_lt_of_ge hzb) (pow_lt_pow_left₀ hn hun (by decide))
  have hs' : y.re + z.re = t := by simpa using congrArg Complex.re hs
  linarith

section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem from_contraction {x : A} (hx : ‖x‖ ≤ 1) : BlockPos 1 x 1 := by
  have hle : star x * x ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg x)).mp
    exact (norm_mul_le _ _).trans (by rw [norm_star]; exact mul_le_one₀ hx (norm_nonneg x) hx)
  intro u v
  have h := add_nonneg (star_mul_self_nonneg (u + x * v))
    (star_left_conjugate_nonneg (sub_nonneg.mpr hle) v)
  convert h using 1
  simp only [star_add, star_mul]
  noncomm_ring

private theorem congr_block {x : A} (hx : ‖x‖ ≤ 1) (p q : A)
    (hp : IsSelfAdjoint p) (hq : IsSelfAdjoint q) :
    BlockPos (p * p) (p * x * q) (q * q) := by
  intro u v
  simpa only [star_mul, hp.star_eq, hq.star_eq, mul_assoc, one_mul]
    using from_contraction hx (p * u) (q * v)

private theorem combine {a b c d y z : A} (h : BlockPos a y b) (h' : BlockPos c z d) :
    BlockPos (a + c) (y + z) (b + d) := by
  intro u v
  convert add_nonneg (h u v) (h' u v) using 1
  rw [star_add]
  noncomm_ring

private theorem scale {a b y : A} (h : BlockPos a y b) (s : ℝ) (hs : 0 ≤ s) :
    BlockPos (s • a) (s • y) (s • b) := by
  intro u v
  simpa only [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_add]
    using smul_nonneg hs (h u v)

private theorem enlarge {a b c d y : A} (h : BlockPos a y b) (hac : a ≤ c) (hbd : b ≤ d) :
    BlockPos c y d := by
  intro u v
  exact (h u v).trans (add_le_add
    (add_le_add_left (add_le_add_left (star_left_conjugate_le_conjugate hac u) _) _)
    (star_left_conjugate_le_conjugate hbd v))

private noncomputable def leg (r k : ℝ) (s u : A) := (1 + k) • s + r • u

omit [PartialOrder A] [StarOrderedRing A] in
private lemma leg_sa {s u : A} (hs : IsSelfAdjoint s) (hu : IsSelfAdjoint u) (r k : ℝ) :
    IsSelfAdjoint (leg r k s u) := by
  show star _ = _
  simp only [leg, star_add, star_smul, star_trivial, hs.star_eq, hu.star_eq]

private lemma budget {a c s u : A}
    (hac : IsSelfAdjoint (a - c)) (hs : IsSelfAdjoint s) (hu : IsSelfAdjoint u) (hss : s * s = a + c)
    (hsu : s * u = a - c) (huu : u * u ≤ a + c)
    (r k : ℝ) (he : r ^ 2 + k ^ 2 = 1) :
    (1 / 8 : ℝ) •
      (leg r k s u * leg r k s u + leg r (-k) s u * leg r (-k) s u) ≤ mix r a c := by
  have hus : u * s = a - c := by
    simpa only [star_mul, hu.star_eq, hs.star_eq, hac.star_eq] using congrArg star hsu
  calc
    _ = ((1 + k ^ 2) / 4) • (a + c) + (r / 2) • (a - c) +
        (r ^ 2 / 4) • (u * u) := by
      simp only [leg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hss, hsu, hus]
      module
    _ ≤ ((1 + k ^ 2) / 4) • (a + c) + (r / 2) • (a - c) +
        (r ^ 2 / 4) • (a + c) :=
      add_le_add_right (smul_le_smul_of_nonneg_left huu (by positivity)) _
    _ = ((1 + k ^ 2 + r ^ 2) / 4) • (a + c) + (r / 2) • (a - c) := by module
    _ = _ := by
      rw [show (1 + k ^ 2 + r ^ 2) / 4 = 1 / 2 by linarith]
      unfold mix
      module

private noncomputable def piece (r k : ℝ) (s t u v x : A) :=
  (1 / 8 : ℝ) • (leg r k s u * x * leg r k t v + leg r (-k) s u * (-x) * leg r (-k) t v)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma pieces_add (r k : ℝ) (s t u v x : A) :
    piece r k s t u v x + piece (-r) k s t u v x = k • (s * x * t) := by
  simp only [piece, leg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]
  module

private theorem feasible (r k : ℝ) (he : r ^ 2 + k ^ 2 = 1)
    {a b c d x s t u v : A} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : ‖x‖ ≤ 1) (hs : IsSelfAdjoint s) (ht : IsSelfAdjoint t)
    (hss : s * s = a + c) (htt : t * t = b + d)
    (hu : IsSelfAdjoint u) (hsu : s * u = a - c) (huu : u * u ≤ a + c)
    (hv : IsSelfAdjoint v) (htv : t * v = b - d) (hvv : v * v ≤ b + d) :
    BlockPos (mix r a c) (piece r k s t u v x) (mix r b d) := by
  have Hplus := congr_block hx _ _ (leg_sa hs hu r k) (leg_sa ht hv r k)
  have hx' : ‖-x‖ ≤ 1 := by rwa [norm_neg]
  have Hminus := congr_block hx' _ _ (leg_sa hs hu r (-k)) (leg_sa ht hv r (-k))
  exact enlarge (scale (combine Hplus Hminus) (1 / 8) (by norm_num))
    (budget ((IsSelfAdjoint.of_nonneg ha).sub (IsSelfAdjoint.of_nonneg hc))
      hs hu hss hsu huu r k he)
    (budget ((IsSelfAdjoint.of_nonneg hb).sub (IsSelfAdjoint.of_nonneg hd))
      ht hv htt htv hvv r k he)

end

end OMA.S_mo_47312

open OMA.S_mo_47312

theorem OMA.solution : type_of% @OMA.S_mo_47312.main := by
  intro r k hr hk he
  refine ⟨?_, fun t => sharp r k t hr hk he⟩
  intro A _ _ _ a b c d x ha hb hc hd hcomm₁ hcomm₂ hx
  obtain ⟨u, hu, hsu, huu⟩ := split_root a c ha hc hcomm₁
  obtain ⟨v, hv, htv, hvv⟩ := split_root b d hb hd hcomm₂
  let s := CFC.sqrt (a + c)
  let t := CFC.sqrt (b + d)
  have hs : IsSelfAdjoint s := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have ht : IsSelfAdjoint t := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hss : s * s = a + c := CFC.sqrt_mul_sqrt_self _ (add_nonneg ha hc)
  have htt : t * t = b + d := CFC.sqrt_mul_sqrt_self _ (add_nonneg hb hd)
  exact ⟨_, _, pieces_add r k s t u v x,
    feasible r k he ha hb hc hd hx hs ht hss htt hu hsu huu hv htv hvv,
    feasible (-r) k (by rwa [neg_sq]) ha hb hc hd hx hs ht hss htt hu hsu huu hv htv hvv⟩
