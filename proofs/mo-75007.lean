import OMAStatements.S_mo_75007
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Disproof of MathOverflow 75007

We disprove the conjecture that the category `ArensMichaelAlg` of Arens-Michael algebras satisfies
all three Kashiwara-Schapira sheafification conditions by proving that small filtrant inductive
limits in `ArensMichaelAlg` are NOT exact (Property 2 fails), even for sequential inductive systems
indexed by `ℕ`:

Using square-zero unitizations `ℂ ⋉ E` with multiplication
`(c₁, x₁) * (c₂, x₂) = (c₁ * c₂, c₁ • x₂ + c₂ • x₁)`, consider the parallel pair `α, β : G ⟶ H`
in `ℕ ⥤ ArensMichaelAlg` where:
* `G` is the constant diagram `G(n) = ℂ ⋉ ℓ¹(ℕ)` (colimit `ℂ ⋉ ℓ¹(ℕ)`),
* `H(n) = ℂ ⋉ {y ∈ c₀(ℕ) | ∀ k < n, y k = 0}` with tail-truncation transition maps `τ_{n,m}`
  zeroing coordinates `< m` (colimit `ℂ` in `ArensMichaelAlg`, because every tail tends to `0` in
  supremum norm so every continuous algebra map out of the system vanishes on the `c₀` summand by
  Hausdorffness),
* `α_n(c, x) = (c, k ↦ if n ≤ k then x k else 0)` and `β_n(c, x) = (c, 0)`.

The equalizer of `(α, β)` in `ℕ ⥤ ArensMichaelAlg` is the finite-prefix system
`K(n) = ℂ ⋉ {x : ℕ → ℂ | ∀ k ≥ n, x k = 0}` with inclusion `ι_n : K(n) ⟶ G(n)`. Its colimit in
`ArensMichaelAlg` is `ℂ ⋉ c₀₀(ℕ)` equipped with the family of all nonnegatively weighted `ℓ¹`
seminorms `p_w(c, x) = ‖c‖ + ∑ k, w(k) ‖x(k)‖` (complete by a diagonal-weight Cauchy-filter
argument, Hausdorff, and locally `m`-convex). On the other hand, `colim α` and `colim β` coincide
as morphisms `ℂ ⋉ ℓ¹(ℕ) ⟶ ℂ` (both are `(c, x) ↦ c`), so their equalizer in `ArensMichaelAlg` is
all of `ℂ ⋉ ℓ¹(ℕ)`. Exactness of `colim : (ℕ ⥤ ArensMichaelAlg) ⥤ ArensMichaelAlg` would produce a
section of the canonical inclusion `ℂ ⋉ c₀₀(ℕ) ⟶ ℂ ⋉ ℓ¹(ℕ)`, contradicted by the geometric
sequence `k ↦ 2⁻ᵏ ∈ ℓ¹(ℕ) \ c₀₀(ℕ)`.
-/

namespace Mo75007Proof

open CategoryTheory CategoryTheory.Limits Filter Topology OMA.S_mo_75007

/-! ## General constructors and morphism lemmas for `ArensMichaelAlg` -/

/-- Extensionality for morphisms in `ArensMichaelAlg`. -/
lemma hom_ext {A B : ArensMichaelAlg} {f g : A ⟶ B}
    (h : ∀ x : A.carrier, f.toAlgHom x = g.toAlgHom x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      congr 1
      exact AlgHom.ext h

/-- Any complete unital normed `ℂ`-algebra defines an object of `ArensMichaelAlg`. -/
def ofNormedAlg (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] :
    ArensMichaelAlg where
  carrier := A
  ring := inferInstance
  algebra := inferInstance
  uniformSpace := inferInstance
  isUniformAddGroup := inferInstance
  completeSpace := inferInstance
  t2Space := inferInstance
  isArensMichael :=
    ⟨Fin 1, fun _ => normSeminorm ℂ A,
      fun _ x y => by simpa only [coe_normSeminorm] using norm_mul_le x y,
      norm_withSeminorms ℂ A⟩

/-- In any `ArensMichaelAlg`, an element annihilated by all defining seminorms is `0`. -/
lemma eq_zero_of_seminorms_zero {D : ArensMichaelAlg} {ι : Type}
    {p : SeminormFamily ℂ D.carrier ι} (hp : WithSeminorms p) {x : D.carrier}
    (hx : ∀ i : ι, p i x = 0) : x = 0 := by
  have ht : Tendsto (fun _ : ℕ => x) atTop (𝓝 (0 : D.carrier)) :=
    (hp.tendsto_nhds (fun _ : ℕ => x) 0).mpr fun i ε hε =>
      Eventually.of_forall fun _ => by simpa only [sub_zero, hx i] using hε
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- In any `ArensMichaelAlg`, the canonical scalar map `algebraMap ℂ D.carrier` is continuous. -/
lemma continuous_algebraMap_am (D : ArensMichaelAlg) :
    Continuous (algebraMap ℂ D.carrier) := by
  rcases D.isArensMichael with ⟨ι, p, _, hp⟩
  refine continuous_of_continuousAt_zero (algebraMap ℂ D.carrier).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, hp.tendsto_nhds _ 0]
  intro i ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε / (p i 1 + 1), div_pos hε (by positivity), fun c hc => ?_⟩
  rw [dist_zero_right] at hc
  change p i (algebraMap ℂ D.carrier c - 0) < ε
  rw [sub_zero, Algebra.algebraMap_eq_smul_one, map_smul_eq_mul]
  have h1 : ‖c‖ * p i 1 ≤ ‖c‖ * (p i 1 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg c)
  have h2 : ‖c‖ * (p i 1 + 1) < ε := (lt_div_iff₀ (by positivity)).mp hc
  exact lt_of_le_of_lt h1 h2

lemma submult_ineq {a₁ b₁ a₂ b₂ c d : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hc : c ≤ a₁ * a₂) (hd : d ≤ a₁ * b₂ + a₂ * b₁) :
    c + d ≤ (a₁ + b₁) * (a₂ + b₂) := by
  have hprod : 0 ≤ b₁ * b₂ := mul_nonneg hb₁ hb₂
  nlinarith

lemma summable_zero_norm : Summable (fun _ : ℕ => ‖(0 : ℂ)‖) := by
  simp

/-! ## Object 1: The scalar algebra `ℂ` -/

/-- The base field `ℂ` as an object of `ArensMichaelAlg`. -/
noncomputable def ScalarAlg : ArensMichaelAlg :=
  ofNormedAlg ℂ

/-! ## Object 2: `L1Alg = ℂ ⋉ ℓ¹(ℕ)` -/

/-- Carrier of the square-zero unitization `ℂ ⋉ ℓ¹(ℕ)`. -/
structure L1Carrier : Type where
  fst : ℂ
  snd : ℕ → ℂ
  summable' : Summable (fun k => ‖snd k‖)

namespace L1Carrier

lemma ext {u v : L1Carrier} (h1 : u.fst = v.fst) (h2 : ∀ k, u.snd k = v.snd k) : u = v := by
  cases u; cases v; dsimp at h1 h2
  have h2' := funext h2
  subst h1; subst h2'; rfl

lemma summable_add {x y : ℕ → ℂ} (hx : Summable (fun k => ‖x k‖))
    (hy : Summable (fun k => ‖y k‖)) : Summable (fun k => ‖x k + y k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_add_le (x k) (y k)) (hx.add hy)

lemma summable_smul (c : ℂ) {x : ℕ → ℂ} (hx : Summable (fun k => ‖x k‖)) :
    Summable (fun k => ‖c * x k‖) := by
  simpa only [norm_mul] using hx.mul_left ‖c‖

noncomputable instance : Ring L1Carrier where
  zero := ⟨0, 0, summable_zero_norm⟩
  one := ⟨1, 0, summable_zero_norm⟩
  add u v := ⟨u.fst + v.fst, fun k => u.snd k + v.snd k, summable_add u.summable' v.summable'⟩
  neg u := ⟨-u.fst, fun k => -u.snd k, by simpa only [norm_neg] using u.summable'⟩
  sub u v := ⟨u.fst - v.fst, fun k => u.snd k - v.snd k,
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_sub_le (u.snd k) (v.snd k)) (u.summable'.add v.summable')⟩
  mul u v := ⟨u.fst * v.fst, fun k => u.fst * v.snd k + v.fst * u.snd k,
    summable_add (summable_smul u.fst v.summable') (summable_smul v.fst u.summable')⟩
  nsmul n u := ⟨n • u.fst, fun k => n • u.snd k, by
    simpa only [nsmul_eq_mul] using summable_smul (n : ℂ) u.summable'⟩
  zsmul n u := ⟨n • u.fst, fun k => n • u.snd k, by
    simpa only [zsmul_eq_mul] using summable_smul (n : ℂ) u.summable'⟩
  natCast n := ⟨n, 0, summable_zero_norm⟩
  intCast n := ⟨n, 0, summable_zero_norm⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (fun _ => add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (fun _ => zero_add _)
  add_zero _ := ext (add_zero _) (fun _ => add_zero _)
  add_comm _ _ := ext (add_comm _ _) (fun _ => add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (fun _ => neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (fun _ => sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _) (fun _ => zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (fun _ => succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (fun _ => zero_zsmul _)
  zsmul_succ' n _ := ext (SubNegMonoid.zsmul_succ' n _) (fun _ => SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := ext (SubNegMonoid.zsmul_neg' n _) (fun _ => SubNegMonoid.zsmul_neg' n _)
  mul_assoc a b c := ext (mul_assoc _ _ _) (fun k => by
    change a.fst * b.fst * c.snd k + c.fst * (a.fst * b.snd k + b.fst * a.snd k) =
      a.fst * (b.fst * c.snd k + c.fst * b.snd k) + b.fst * c.fst * a.snd k
    ring)
  one_mul a := ext (one_mul _) (fun k => by change 1 * a.snd k + a.fst * 0 = a.snd k; ring)
  mul_one a := ext (mul_one _) (fun k => by change a.fst * 0 + 1 * a.snd k = a.snd k; ring)
  left_distrib a b c := ext (mul_add _ _ _) (fun k => by
    change a.fst * (b.snd k + c.snd k) + (b.fst + c.fst) * a.snd k =
      (a.fst * b.snd k + b.fst * a.snd k) + (a.fst * c.snd k + c.fst * a.snd k)
    ring)
  right_distrib a b c := ext (add_mul _ _ _) (fun k => by
    change (a.fst + b.fst) * c.snd k + c.fst * (a.snd k + b.snd k) =
      (a.fst * c.snd k + c.fst * a.snd k) + (b.fst * c.snd k + c.fst * b.snd k)
    ring)
  zero_mul a := ext (zero_mul _) (fun k => by change 0 * a.snd k + a.fst * 0 = 0; ring)
  mul_zero a := ext (mul_zero _) (fun k => by change a.fst * 0 + 0 * a.snd k = 0; ring)
  natCast_zero := ext Nat.cast_zero (fun _ => rfl)
  natCast_succ n := ext (Nat.cast_succ n) (fun _ => (add_zero 0).symm)
  intCast_ofNat n := ext (Int.cast_natCast n) (fun _ => rfl)
  intCast_negSucc n := ext (Int.cast_negSucc n) (fun _ => neg_zero.symm)

noncomputable instance : SMul ℂ L1Carrier where
  smul c u := ⟨c * u.fst, fun k => c * u.snd k, summable_smul c u.summable'⟩

noncomputable instance : Module ℂ L1Carrier where
  one_smul _ := ext (one_mul _) (fun _ => one_mul _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _) (fun _ => mul_assoc _ _ _)
  smul_zero _ := ext (mul_zero _) (fun _ => mul_zero _)
  smul_add _ _ _ := ext (mul_add _ _ _) (fun _ => mul_add _ _ _)
  add_smul _ _ _ := ext (add_mul _ _ _) (fun _ => add_mul _ _ _)
  zero_smul _ := ext (zero_mul _) (fun _ => zero_mul _)

noncomputable instance : Algebra ℂ L1Carrier :=
  Algebra.ofModule
    (fun c u v => ext (mul_assoc c u.fst v.fst) (fun k => by
      change (c * u.fst) * v.snd k + v.fst * (c * u.snd k) =
        c * (u.fst * v.snd k + v.fst * u.snd k)
      ring))
    (fun c u v => ext (mul_left_comm u.fst c v.fst) (fun k => by
      change u.fst * (c * v.snd k) + (c * v.fst) * u.snd k =
        c * (u.fst * v.snd k + v.fst * u.snd k)
      ring))

noncomputable instance : Norm L1Carrier where
  norm u := ‖u.fst‖ + ∑' k, ‖u.snd k‖

lemma norm_def (u : L1Carrier) : ‖u‖ = ‖u.fst‖ + ∑' k, ‖u.snd k‖ := rfl

lemma norm_coord_le (u : L1Carrier) (k : ℕ) : ‖u.snd k‖ ≤ ∑' j, ‖u.snd j‖ :=
  u.summable'.le_tsum k (fun _ _ => norm_nonneg _)

lemma sum_le_tsum (u : L1Carrier) (F : Finset ℕ) :
    (∑ k ∈ F, ‖u.snd k‖) ≤ ∑' k, ‖u.snd k‖ :=
  u.summable'.sum_le_tsum F (fun _ _ => norm_nonneg _)

lemma norm_mul_le' (u v : L1Carrier) : ‖u * v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [norm_def, norm_def, norm_def]
  refine submult_ineq (tsum_nonneg fun _ => norm_nonneg _)
    (tsum_nonneg fun _ => norm_nonneg _) (norm_mul u.fst v.fst).le ?_
  have hbound : ∀ k, ‖(u * v).snd k‖ ≤ ‖u.fst‖ * ‖v.snd k‖ + ‖v.fst‖ * ‖u.snd k‖ := fun k =>
    (norm_add_le (u.fst * v.snd k) (v.fst * u.snd k)).trans (by rw [norm_mul, norm_mul])
  calc
    (∑' k, ‖(u * v).snd k‖)
        ≤ ∑' k, (‖u.fst‖ * ‖v.snd k‖ + ‖v.fst‖ * ‖u.snd k‖) :=
      (u * v).summable'.tsum_le_tsum hbound
        ((v.summable'.mul_left ‖u.fst‖).add (u.summable'.mul_left ‖v.fst‖))
    _ = ‖u.fst‖ * (∑' k, ‖v.snd k‖) + ‖v.fst‖ * ∑' k, ‖u.snd k‖ := by
      rw [(v.summable'.mul_left ‖u.fst‖).tsum_add (u.summable'.mul_left ‖v.fst‖),
        tsum_mul_left, tsum_mul_left]

noncomputable instance : NormedRing L1Carrier where
  dist u v := ‖u - v‖
  dist_self u := by
    change ‖u.fst - u.fst‖ + (∑' k, ‖u.snd k - u.snd k‖) = 0
    simp
  dist_comm u v := by
    change ‖u.fst - v.fst‖ + (∑' k, ‖u.snd k - v.snd k‖) =
      ‖v.fst - u.fst‖ + ∑' k, ‖v.snd k - u.snd k‖
    simp only [norm_sub_rev]
  dist_triangle u v w := by
    have h1 : ‖u.fst - w.fst‖ ≤ ‖u.fst - v.fst‖ + ‖v.fst - w.fst‖ := by
      simpa only [dist_eq_norm] using dist_triangle u.fst v.fst w.fst
    have h2 : (∑' k, ‖u.snd k - w.snd k‖) ≤
        (∑' k, ‖u.snd k - v.snd k‖) + ∑' k, ‖v.snd k - w.snd k‖ :=
      ((u - w).summable'.tsum_le_tsum
        (fun k => by
          have hk := dist_triangle (u.snd k) (v.snd k) (w.snd k)
          rwa [dist_eq_norm, dist_eq_norm, dist_eq_norm] at hk)
        ((u - v).summable'.add (v - w).summable')).trans
        ((u - v).summable'.tsum_add (v - w).summable').le
    change ‖u.fst - w.fst‖ + (∑' k, ‖u.snd k - w.snd k‖) ≤
      (‖u.fst - v.fst‖ + ∑' k, ‖u.snd k - v.snd k‖) +
        (‖v.fst - w.fst‖ + ∑' k, ‖v.snd k - w.snd k‖)
    linarith
  eq_of_dist_eq_zero {u v} h := by
    change ‖u.fst - v.fst‖ + (∑' k, ‖u.snd k - v.snd k‖) = 0 at h
    have ht : 0 ≤ ∑' k, ‖u.snd k - v.snd k‖ := tsum_nonneg fun _ => norm_nonneg _
    have hc : ‖u.fst - v.fst‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    have hs : (∑' k, ‖u.snd k - v.snd k‖) = 0 := by linarith
    refine ext (sub_eq_zero.mp (norm_eq_zero.mp hc)) (fun k => sub_eq_zero.mp (norm_eq_zero.mp ?_))
    exact le_antisymm ((norm_coord_le (u - v) k).trans hs.le) (norm_nonneg _)
  dist_eq x y := by
    have h : x - y = -(-x + y) := by abel
    change ‖x - y‖ = ‖-x + y‖
    rw [h]
    change ‖-(-x + y).fst‖ + (∑' k, ‖-(-x + y).snd k‖) = _
    simp only [norm_neg]
    rfl
  norm_mul_le := norm_mul_le'

noncomputable instance : NormedSpace ℂ L1Carrier where
  norm_smul_le c u := by
    change ‖c * u.fst‖ + (∑' k, ‖c * u.snd k‖) ≤ ‖c‖ * (‖u.fst‖ + ∑' k, ‖u.snd k‖)
    simp only [norm_mul, tsum_mul_left, mul_add, le_refl]

noncomputable instance : NormedAlgebra ℂ L1Carrier where
  norm_smul_le := norm_smul_le

noncomputable instance : CompleteSpace L1Carrier := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  have hc : CauchySeq (fun m => (u m).fst) := Metric.cauchySeq_iff.mpr fun ε hε => by
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm, norm_def]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
  have hx : ∀ k, CauchySeq (fun m => (u m).snd k) := fun k =>
    Metric.cauchySeq_iff.mpr fun ε hε => by
      rcases hu ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
      rw [dist_eq_norm, dist_eq_norm, norm_def]
      exact (norm_coord_le (u m - u n) k).trans
        (le_add_of_nonneg_left (norm_nonneg (u m - u n).fst))
  rcases cauchySeq_tendsto_of_complete hc with ⟨cLim, hcLim⟩
  choose xLim hxLim using fun k => cauchySeq_tendsto_of_complete (hx k)
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ F : Finset ℕ,
      (∑ k ∈ F, ‖(u m).snd k - xLim k‖) ≤ ε := fun ε hε => by
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm F => ?_⟩
    have htend : Tendsto (fun n => ∑ k ∈ F, ‖(u m).snd k - (u n).snd k‖) atTop
        (𝓝 (∑ k ∈ F, ‖(u m).snd k - xLim k‖)) :=
      tendsto_finsetSum F fun k _ => (tendsto_const_nhds.sub (hxLim k)).norm
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    have hmn : ‖u m - u n‖ ≤ ε := by simpa only [dist_eq_norm] using (hN m hm n hn).le
    rw [norm_def] at hmn
    exact (sum_le_tsum (u m - u n) F).trans
      ((le_add_of_nonneg_left (norm_nonneg (u m - u n).fst)).trans hmn)
  have hsumLim : Summable (fun k => ‖xLim k‖) := by
    rcases htail 1 one_pos with ⟨N, hN⟩
    have hdiff : Summable (fun k => ‖(u N).snd k - xLim k‖) :=
      summable_of_sum_le (fun _ => norm_nonneg _) (hN N le_rfl)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => ?_) ((u N).summable'.add hdiff)
    simpa only [sub_sub_cancel] using norm_sub_le ((u N).snd k) ((u N).snd k - xLim k)
  let uLim : L1Carrier := ⟨cLim, xLim, hsumLim⟩
  refine ⟨uLim, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  rcases Metric.tendsto_atTop.mp hcLim (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases htail (ε / 3) (by positivity) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun m hm => ?_⟩
  have h1 : ‖(u m - uLim).fst‖ < ε / 2 := by
    have h := hN₁ m (le_of_max_le_left hm)
    rwa [dist_eq_norm] at h
  have h2 : (∑' k, ‖(u m - uLim).snd k‖) ≤ ε / 3 :=
    (u m - uLim).summable'.tsum_le_of_sum_le (hN₂ m (le_of_max_le_right hm))
  rw [dist_eq_norm, norm_def]
  linarith

end L1Carrier

/-- `ℂ ⋉ ℓ¹(ℕ)` as an object of `ArensMichaelAlg`. -/
noncomputable def L1Alg : ArensMichaelAlg :=
  ofNormedAlg L1Carrier

/-! ## Object 3: `C0TailAlg n = ℂ ⋉ {y ∈ c₀(ℕ) | ∀ k < n, y k = 0}` -/

/-- Carrier of `ℂ ⋉ {y ∈ c₀(ℕ) | ∀ k < n, y k = 0}`. -/
structure C0TailCarrier (n : ℕ) : Type where
  fst : ℂ
  snd : ℕ → ℂ
  tendsto' : Tendsto snd atTop (𝓝 0)
  vanish' : ∀ k < n, snd k = 0

namespace C0TailCarrier

lemma ext {n : ℕ} {u v : C0TailCarrier n} (h1 : u.fst = v.fst)
    (h2 : ∀ k, u.snd k = v.snd k) : u = v := by
  cases u; cases v; dsimp at h1 h2
  have h2' := funext h2
  subst h1; subst h2'; rfl

lemma bddAbove_norm {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 0)) :
    BddAbove (Set.range fun k => ‖x k‖) := by
  rcases Metric.tendsto_atTop.mp hx 1 one_pos with ⟨N, hN⟩
  by_cases hN0 : N = 0
  · refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk := hN k (by omega)
    rw [dist_zero_right] at hk
    exact hk.le
  · have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN0
    refine ⟨max 1 ((Finset.range N).sup' hne (fun k => ‖x k‖)), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact le_max_of_le_right (Finset.le_sup' (fun j => ‖x j‖) (Finset.mem_range.mpr hk))
    · have hk' := hN k (le_of_not_gt hk)
      rw [dist_zero_right] at hk'
      exact le_max_of_le_left hk'.le

noncomputable instance (n : ℕ) : Ring (C0TailCarrier n) where
  zero := ⟨0, 0, tendsto_const_nhds, fun _ _ => rfl⟩
  one := ⟨1, 0, tendsto_const_nhds, fun _ _ => rfl⟩
  add u v := ⟨u.fst + v.fst, fun k => u.snd k + v.snd k,
    by simpa using u.tendsto'.add v.tendsto',
    fun k hk => by simp [u.vanish' k hk, v.vanish' k hk]⟩
  neg u := ⟨-u.fst, fun k => -u.snd k,
    by simpa using u.tendsto'.neg, fun k hk => by simp [u.vanish' k hk]⟩
  sub u v := ⟨u.fst - v.fst, fun k => u.snd k - v.snd k,
    by simpa using u.tendsto'.sub v.tendsto',
    fun k hk => by simp [u.vanish' k hk, v.vanish' k hk]⟩
  mul u v := ⟨u.fst * v.fst, fun k => u.fst * v.snd k + v.fst * u.snd k,
    by simpa using (v.tendsto'.const_mul u.fst).add (u.tendsto'.const_mul v.fst),
    fun k hk => by simp [u.vanish' k hk, v.vanish' k hk]⟩
  nsmul m u := ⟨m • u.fst, fun k => m • u.snd k,
    by simpa [nsmul_eq_mul] using u.tendsto'.const_mul (m : ℂ),
    fun k hk => by simp [u.vanish' k hk]⟩
  zsmul m u := ⟨m • u.fst, fun k => m • u.snd k,
    by simpa [zsmul_eq_mul] using u.tendsto'.const_mul (m : ℂ),
    fun k hk => by simp [u.vanish' k hk]⟩
  natCast m := ⟨m, 0, tendsto_const_nhds, fun _ _ => rfl⟩
  intCast m := ⟨m, 0, tendsto_const_nhds, fun _ _ => rfl⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (fun _ => add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (fun _ => zero_add _)
  add_zero _ := ext (add_zero _) (fun _ => add_zero _)
  add_comm _ _ := ext (add_comm _ _) (fun _ => add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (fun _ => neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (fun _ => sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _) (fun _ => zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (fun _ => succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (fun _ => zero_zsmul _)
  zsmul_succ' m _ := ext (SubNegMonoid.zsmul_succ' m _) (fun _ => SubNegMonoid.zsmul_succ' m _)
  zsmul_neg' m _ := ext (SubNegMonoid.zsmul_neg' m _) (fun _ => SubNegMonoid.zsmul_neg' m _)
  mul_assoc a b c := ext (mul_assoc _ _ _) (fun k => by
    change a.fst * b.fst * c.snd k + c.fst * (a.fst * b.snd k + b.fst * a.snd k) =
      a.fst * (b.fst * c.snd k + c.fst * b.snd k) + b.fst * c.fst * a.snd k
    ring)
  one_mul a := ext (one_mul _) (fun k => by change 1 * a.snd k + a.fst * 0 = a.snd k; ring)
  mul_one a := ext (mul_one _) (fun k => by change a.fst * 0 + 1 * a.snd k = a.snd k; ring)
  left_distrib a b c := ext (mul_add _ _ _) (fun k => by
    change a.fst * (b.snd k + c.snd k) + (b.fst + c.fst) * a.snd k =
      (a.fst * b.snd k + b.fst * a.snd k) + (a.fst * c.snd k + c.fst * a.snd k)
    ring)
  right_distrib a b c := ext (add_mul _ _ _) (fun k => by
    change (a.fst + b.fst) * c.snd k + c.fst * (a.snd k + b.snd k) =
      (a.fst * c.snd k + c.fst * a.snd k) + (b.fst * c.snd k + c.fst * b.snd k)
    ring)
  zero_mul a := ext (zero_mul _) (fun k => by change 0 * a.snd k + a.fst * 0 = 0; ring)
  mul_zero a := ext (mul_zero _) (fun k => by change a.fst * 0 + 0 * a.snd k = 0; ring)
  natCast_zero := ext Nat.cast_zero (fun _ => rfl)
  natCast_succ m := ext (Nat.cast_succ m) (fun _ => (add_zero 0).symm)
  intCast_ofNat m := ext (Int.cast_natCast m) (fun _ => rfl)
  intCast_negSucc m := ext (Int.cast_negSucc m) (fun _ => neg_zero.symm)

noncomputable instance (n : ℕ) : SMul ℂ (C0TailCarrier n) where
  smul c u := ⟨c * u.fst, fun k => c * u.snd k,
    by simpa using u.tendsto'.const_mul c, fun k hk => by simp [u.vanish' k hk]⟩

noncomputable instance (n : ℕ) : Module ℂ (C0TailCarrier n) where
  one_smul _ := ext (one_mul _) (fun _ => one_mul _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _) (fun _ => mul_assoc _ _ _)
  smul_zero _ := ext (mul_zero _) (fun _ => mul_zero _)
  smul_add _ _ _ := ext (mul_add _ _ _) (fun _ => mul_add _ _ _)
  add_smul _ _ _ := ext (add_mul _ _ _) (fun _ => add_mul _ _ _)
  zero_smul _ := ext (zero_mul _) (fun _ => zero_mul _)

noncomputable instance (n : ℕ) : Algebra ℂ (C0TailCarrier n) :=
  Algebra.ofModule
    (fun c u v => ext (mul_assoc c u.fst v.fst) (fun k => by
      change (c * u.fst) * v.snd k + v.fst * (c * u.snd k) =
        c * (u.fst * v.snd k + v.fst * u.snd k)
      ring))
    (fun c u v => ext (mul_left_comm u.fst c v.fst) (fun k => by
      change u.fst * (c * v.snd k) + (c * v.fst) * u.snd k =
        c * (u.fst * v.snd k + v.fst * u.snd k)
      ring))

noncomputable instance (n : ℕ) : Norm (C0TailCarrier n) where
  norm u := ‖u.fst‖ + ⨆ k, ‖u.snd k‖

lemma norm_def {n : ℕ} (u : C0TailCarrier n) : ‖u‖ = ‖u.fst‖ + ⨆ k, ‖u.snd k‖ := rfl

lemma iSup_nonneg {n : ℕ} (u : C0TailCarrier n) : 0 ≤ ⨆ k, ‖u.snd k‖ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma norm_coord_le {n : ℕ} (u : C0TailCarrier n) (k : ℕ) :
    ‖u.snd k‖ ≤ ⨆ j, ‖u.snd j‖ :=
  le_ciSup (bddAbove_norm u.tendsto') k

lemma norm_mul_le' {n : ℕ} (u v : C0TailCarrier n) : ‖u * v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [norm_def, norm_def, norm_def]
  refine submult_ineq (iSup_nonneg u) (iSup_nonneg v) (norm_mul u.fst v.fst).le
    (ciSup_le fun k => ?_)
  refine (norm_add_le (u.fst * v.snd k) (v.fst * u.snd k)).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (norm_coord_le v k) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_coord_le u k) (norm_nonneg _))

noncomputable instance (n : ℕ) : NormedRing (C0TailCarrier n) where
  dist u v := ‖u - v‖
  dist_self u := by
    change ‖u.fst - u.fst‖ + (⨆ k, ‖u.snd k - u.snd k‖) = 0
    simp
  dist_comm u v := by
    change ‖u.fst - v.fst‖ + (⨆ k, ‖u.snd k - v.snd k‖) =
      ‖v.fst - u.fst‖ + ⨆ k, ‖v.snd k - u.snd k‖
    simp only [norm_sub_rev]
  dist_triangle u v w := by
    have h1 : ‖u.fst - w.fst‖ ≤ ‖u.fst - v.fst‖ + ‖v.fst - w.fst‖ := by
      simpa only [dist_eq_norm] using dist_triangle u.fst v.fst w.fst
    have h2 : (⨆ k, ‖(u - w).snd k‖) ≤ (⨆ k, ‖(u - v).snd k‖) + ⨆ k, ‖(v - w).snd k‖ :=
      ciSup_le fun k => by
        have hk := dist_triangle (u.snd k) (v.snd k) (w.snd k)
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at hk
        exact hk.trans (add_le_add (norm_coord_le (u - v) k) (norm_coord_le (v - w) k))
    change ‖u.fst - w.fst‖ + (⨆ k, ‖(u - w).snd k‖) ≤
      (‖u.fst - v.fst‖ + ⨆ k, ‖(u - v).snd k‖) + (‖v.fst - w.fst‖ + ⨆ k, ‖(v - w).snd k‖)
    linarith
  eq_of_dist_eq_zero {u v} h := by
    change ‖u.fst - v.fst‖ + (⨆ k, ‖(u - v).snd k‖) = 0 at h
    have hnn : 0 ≤ ⨆ k, ‖(u - v).snd k‖ := iSup_nonneg (u - v)
    have h1 : ‖u.fst - v.fst‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    have h2 : (⨆ k, ‖(u - v).snd k‖) = 0 := by linarith
    refine ext (sub_eq_zero.mp (norm_eq_zero.mp h1)) (fun k => sub_eq_zero.mp (norm_eq_zero.mp ?_))
    exact le_antisymm ((norm_coord_le (u - v) k).trans h2.le) (norm_nonneg _)
  dist_eq x y := by
    have h : x - y = -(-x + y) := by abel
    change ‖x - y‖ = ‖-x + y‖
    rw [h]
    change ‖-(-x + y).fst‖ + (⨆ k, ‖-(-x + y).snd k‖) = _
    simp only [norm_neg]
    rfl
  norm_mul_le := norm_mul_le'

noncomputable instance (n : ℕ) : NormedSpace ℂ (C0TailCarrier n) where
  norm_smul_le c u := by
    have hsup : (⨆ k, ‖c * u.snd k‖) ≤ ‖c‖ * ⨆ k, ‖u.snd k‖ :=
      ciSup_le fun k => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_coord_le u k) (norm_nonneg c)
    change ‖c * u.fst‖ + (⨆ k, ‖c * u.snd k‖) ≤ ‖c‖ * (‖u.fst‖ + ⨆ k, ‖u.snd k‖)
    rw [norm_mul, mul_add]
    linarith

noncomputable instance (n : ℕ) : NormedAlgebra ℂ (C0TailCarrier n) where
  norm_smul_le := norm_smul_le

noncomputable instance (n : ℕ) : CompleteSpace (C0TailCarrier n) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  have hc : CauchySeq (fun m => (u m).fst) := Metric.cauchySeq_iff.mpr fun ε hε => by
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm r hr => lt_of_le_of_lt ?_ (hN m hm r hr)⟩
    rw [dist_eq_norm, dist_eq_norm, norm_def]
    exact le_add_of_nonneg_right (iSup_nonneg (u m - u r))
  have hx : ∀ k, CauchySeq (fun m => (u m).snd k) := fun k =>
    Metric.cauchySeq_iff.mpr fun ε hε => by
      rcases hu ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm r hr => lt_of_le_of_lt ?_ (hN m hm r hr)⟩
      rw [dist_eq_norm, dist_eq_norm, norm_def]
      exact (norm_coord_le (u m - u r) k).trans
        (le_add_of_nonneg_left (norm_nonneg (u m - u r).fst))
  rcases cauchySeq_tendsto_of_complete hc with ⟨cLim, hcLim⟩
  choose xLim hxLim using fun k => cauchySeq_tendsto_of_complete (hx k)
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k : ℕ, ‖(u m).snd k - xLim k‖ ≤ ε := fun ε hε => by
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm k => ?_⟩
    refine le_of_tendsto ((tendsto_const_nhds.sub (hxLim k)).norm)
      (eventually_atTop.mpr ⟨N, fun r hr => ?_⟩)
    have hmr : ‖u m - u r‖ ≤ ε := by simpa only [dist_eq_norm] using (hN m hm r hr).le
    rw [norm_def] at hmr
    exact (norm_coord_le (u m - u r) k).trans
      ((le_add_of_nonneg_left (norm_nonneg (u m - u r).fst)).trans hmr)
  have hc0 : Tendsto xLim atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε => by
    rcases hunif (ε / 2) (half_pos hε) with ⟨N, hN⟩
    rcases Metric.tendsto_atTop.mp (u N).tendsto' (ε / 2) (half_pos hε) with ⟨K, hK⟩
    refine ⟨K, fun k hk => ?_⟩
    rw [dist_zero_right]
    have h1 : ‖(u N).snd k - xLim k‖ ≤ ε / 2 := hN N le_rfl k
    have h2 : ‖(u N).snd k‖ < ε / 2 := by simpa only [dist_zero_right] using hK k hk
    have h3 : ‖xLim k‖ ≤ ‖(u N).snd k‖ + ‖(u N).snd k - xLim k‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le ((u N).snd k) ((u N).snd k - xLim k)
    linarith
  have hvan : ∀ k < n, xLim k = 0 := fun k hk => by
    have hzero : (fun m => (u m).snd k) = fun _ => (0 : ℂ) := funext fun m => (u m).vanish' k hk
    exact tendsto_nhds_unique (hxLim k) (hzero ▸ tendsto_const_nhds)
  let uLim : C0TailCarrier n := ⟨cLim, xLim, hc0, hvan⟩
  refine ⟨uLim, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  rcases Metric.tendsto_atTop.mp hcLim (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases hunif (ε / 3) (by positivity) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun m hm => ?_⟩
  have h1 : ‖(u m - uLim).fst‖ < ε / 2 := by
    have h := hN₁ m (le_of_max_le_left hm)
    rwa [dist_eq_norm] at h
  have h2 : (⨆ k, ‖(u m - uLim).snd k‖) ≤ ε / 3 :=
    ciSup_le (hN₂ m (le_of_max_le_right hm))
  rw [dist_eq_norm, norm_def]
  linarith

end C0TailCarrier

/-- `ℂ ⋉ {y ∈ c₀(ℕ) | ∀ k < n, y k = 0}` as an object of `ArensMichaelAlg`. -/
noncomputable def C0TailAlg (n : ℕ) : ArensMichaelAlg :=
  ofNormedAlg (C0TailCarrier n)

/-- Tail truncation function `C0TailCarrier n → C0TailCarrier m`. -/
def tailFun (n m : ℕ) (u : C0TailCarrier n) : C0TailCarrier m :=
  ⟨u.fst, fun k => if m ≤ k then u.snd k else 0,
    u.tendsto'.congr' (eventually_atTop.mpr ⟨m, fun _ hk => (if_pos hk).symm⟩),
    fun _ hk => if_neg (not_le_of_gt hk)⟩

/-- Tail truncation morphism `C0TailAlg n ⟶ C0TailAlg m` for `n ≤ m`. -/
noncomputable def tailHom {n m : ℕ} (_ : n ≤ m) : C0TailAlg n ⟶ C0TailAlg m where
  toAlgHom :=
    ({ toFun := tailFun n m
       map_one' := C0TailCarrier.ext rfl fun _ => by dsimp [tailFun]; split_ifs <;> rfl
       map_mul' := fun u v => C0TailCarrier.ext rfl fun k => by
         change (if m ≤ k then u.fst * v.snd k + v.fst * u.snd k else 0) =
           u.fst * (if m ≤ k then v.snd k else 0) + v.fst * (if m ≤ k then u.snd k else 0)
         split_ifs <;> ring
       map_zero' := C0TailCarrier.ext rfl fun _ => by dsimp [tailFun]; split_ifs <;> rfl
       map_add' := fun u v => C0TailCarrier.ext rfl fun k => by
         change (if m ≤ k then u.snd k + v.snd k else 0) =
           (if m ≤ k then u.snd k else 0) + (if m ≤ k then v.snd k else 0)
         split_ifs <;> ring
       commutes' := fun c => C0TailCarrier.ext rfl fun k => by
         change (if m ≤ k then c * (0 : ℂ) else 0) = c * (0 : ℂ)
         split_ifs <;> ring } : C0TailCarrier n →ₐ[ℂ] C0TailCarrier m)
  continuous_toFun := by
    change Continuous (tailFun n m)
    refine Metric.continuous_iff.mpr fun u ε hε => ⟨ε, hε, fun v hv => lt_of_le_of_lt ?_ hv⟩
    rw [dist_eq_norm, dist_eq_norm, C0TailCarrier.norm_def, C0TailCarrier.norm_def]
    refine add_le_add le_rfl (ciSup_le fun k => ?_)
    change ‖(if m ≤ k then v.snd k else 0) - (if m ≤ k then u.snd k else 0)‖ ≤ _
    split_ifs
    · exact C0TailCarrier.norm_coord_le (v - u) k
    · simp only [sub_zero, norm_zero]
      exact C0TailCarrier.iSup_nonneg (v - u)

/-! ## Object 4: `PrefixAlg n = ℂ ⋉ {x : ℕ → ℂ | ∀ k ≥ n, x k = 0}` -/

/-- Carrier of the finite-prefix algebra `ℂ ⋉ {x : ℕ → ℂ | ∀ k ≥ n, x k = 0}`. -/
structure PrefixCarrier (n : ℕ) : Type where
  fst : ℂ
  snd : ℕ → ℂ
  vanish' : ∀ k, n ≤ k → snd k = 0

namespace PrefixCarrier

lemma ext {n : ℕ} {u v : PrefixCarrier n} (h1 : u.fst = v.fst)
    (h2 : ∀ k, u.snd k = v.snd k) : u = v := by
  cases u; cases v; dsimp at h1 h2
  have h2' := funext h2
  subst h1; subst h2'; rfl

/-- Canonical embedding into `L1Carrier`. -/
def toL1 {n : ℕ} (u : PrefixCarrier n) : L1Carrier :=
  ⟨u.fst, u.snd, summable_of_ne_finset_zero (s := Finset.range n) fun k hk => by
    rw [u.vanish' k (le_of_not_gt (fun hlt => hk (Finset.mem_range.mpr hlt))), norm_zero]⟩

lemma tsum_norm_eq {n : ℕ} (u : PrefixCarrier n) :
    (∑' k, ‖u.snd k‖) = ∑ k ∈ Finset.range n, ‖u.snd k‖ :=
  tsum_eq_sum fun k hk => by
    rw [u.vanish' k (le_of_not_gt (fun hlt => hk (Finset.mem_range.mpr hlt))), norm_zero]

noncomputable instance (n : ℕ) : Ring (PrefixCarrier n) where
  zero := ⟨0, 0, fun _ _ => rfl⟩
  one := ⟨1, 0, fun _ _ => rfl⟩
  add u v := ⟨u.fst + v.fst, fun k => u.snd k + v.snd k,
    fun k hk => by simp [u.vanish' k hk, v.vanish' k hk]⟩
  neg u := ⟨-u.fst, fun k => -u.snd k, fun k hk => by simp [u.vanish' k hk]⟩
  sub u v := ⟨u.fst - v.fst, fun k => u.snd k - v.snd k,
    fun k hk => by simp [u.vanish' k hk, v.vanish' k hk]⟩
  mul u v := ⟨u.fst * v.fst, fun k => u.fst * v.snd k + v.fst * u.snd k,
    fun k hk => by simp [u.vanish' k hk, v.vanish' k hk]⟩
  nsmul m u := ⟨m • u.fst, fun k => m • u.snd k, fun k hk => by simp [u.vanish' k hk]⟩
  zsmul m u := ⟨m • u.fst, fun k => m • u.snd k, fun k hk => by simp [u.vanish' k hk]⟩
  natCast m := ⟨m, 0, fun _ _ => rfl⟩
  intCast m := ⟨m, 0, fun _ _ => rfl⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (fun _ => add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (fun _ => zero_add _)
  add_zero _ := ext (add_zero _) (fun _ => add_zero _)
  add_comm _ _ := ext (add_comm _ _) (fun _ => add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (fun _ => neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (fun _ => sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _) (fun _ => zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (fun _ => succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (fun _ => zero_zsmul _)
  zsmul_succ' m _ := ext (SubNegMonoid.zsmul_succ' m _) (fun _ => SubNegMonoid.zsmul_succ' m _)
  zsmul_neg' m _ := ext (SubNegMonoid.zsmul_neg' m _) (fun _ => SubNegMonoid.zsmul_neg' m _)
  mul_assoc a b c := ext (mul_assoc _ _ _) (fun k => by
    change a.fst * b.fst * c.snd k + c.fst * (a.fst * b.snd k + b.fst * a.snd k) =
      a.fst * (b.fst * c.snd k + c.fst * b.snd k) + b.fst * c.fst * a.snd k
    ring)
  one_mul a := ext (one_mul _) (fun k => by change 1 * a.snd k + a.fst * 0 = a.snd k; ring)
  mul_one a := ext (mul_one _) (fun k => by change a.fst * 0 + 1 * a.snd k = a.snd k; ring)
  left_distrib a b c := ext (mul_add _ _ _) (fun k => by
    change a.fst * (b.snd k + c.snd k) + (b.fst + c.fst) * a.snd k =
      (a.fst * b.snd k + b.fst * a.snd k) + (a.fst * c.snd k + c.fst * a.snd k)
    ring)
  right_distrib a b c := ext (add_mul _ _ _) (fun k => by
    change (a.fst + b.fst) * c.snd k + c.fst * (a.snd k + b.snd k) =
      (a.fst * c.snd k + c.fst * a.snd k) + (b.fst * c.snd k + c.fst * b.snd k)
    ring)
  zero_mul a := ext (zero_mul _) (fun k => by change 0 * a.snd k + a.fst * 0 = 0; ring)
  mul_zero a := ext (mul_zero _) (fun k => by change a.fst * 0 + 0 * a.snd k = 0; ring)
  natCast_zero := ext Nat.cast_zero (fun _ => rfl)
  natCast_succ m := ext (Nat.cast_succ m) (fun _ => (add_zero 0).symm)
  intCast_ofNat m := ext (Int.cast_natCast m) (fun _ => rfl)
  intCast_negSucc m := ext (Int.cast_negSucc m) (fun _ => neg_zero.symm)

noncomputable instance (n : ℕ) : SMul ℂ (PrefixCarrier n) where
  smul c u := ⟨c * u.fst, fun k => c * u.snd k, fun k hk => by simp [u.vanish' k hk]⟩

noncomputable instance (n : ℕ) : Module ℂ (PrefixCarrier n) where
  one_smul _ := ext (one_mul _) (fun _ => one_mul _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _) (fun _ => mul_assoc _ _ _)
  smul_zero _ := ext (mul_zero _) (fun _ => mul_zero _)
  smul_add _ _ _ := ext (mul_add _ _ _) (fun _ => mul_add _ _ _)
  add_smul _ _ _ := ext (add_mul _ _ _) (fun _ => add_mul _ _ _)
  zero_smul _ := ext (zero_mul _) (fun _ => zero_mul _)

noncomputable instance (n : ℕ) : Algebra ℂ (PrefixCarrier n) :=
  Algebra.ofModule
    (fun c u v => ext (mul_assoc c u.fst v.fst) (fun k => by
      change (c * u.fst) * v.snd k + v.fst * (c * u.snd k) =
        c * (u.fst * v.snd k + v.fst * u.snd k)
      ring))
    (fun c u v => ext (mul_left_comm u.fst c v.fst) (fun k => by
      change u.fst * (c * v.snd k) + (c * v.fst) * u.snd k =
        c * (u.fst * v.snd k + v.fst * u.snd k)
      ring))

noncomputable instance (n : ℕ) : Norm (PrefixCarrier n) where
  norm u := ‖toL1 u‖

lemma norm_def {n : ℕ} (u : PrefixCarrier n) :
    ‖u‖ = ‖u.fst‖ + ∑ k ∈ Finset.range n, ‖u.snd k‖ := by
  change ‖toL1 u‖ = _
  rw [L1Carrier.norm_def]
  exact congrArg (‖u.fst‖ + ·) (tsum_norm_eq u)

noncomputable instance (n : ℕ) : NormedRing (PrefixCarrier n) where
  dist u v := ‖toL1 (u - v)‖
  dist_self u := by
    have h : toL1 (u - u) = 0 := L1Carrier.ext (sub_self _) (fun _ => sub_self _)
    rw [h, norm_zero]
  dist_comm u v := by
    change ‖toL1 u - toL1 v‖ = ‖toL1 v - toL1 u‖
    exact norm_sub_rev _ _
  dist_triangle u v w := by
    change ‖toL1 u - toL1 w‖ ≤ ‖toL1 u - toL1 v‖ + ‖toL1 v - toL1 w‖
    simpa only [dist_eq_norm] using dist_triangle (toL1 u) (toL1 v) (toL1 w)
  eq_of_dist_eq_zero {u v} h := by
    have heq : toL1 u = toL1 v := sub_eq_zero.mp (norm_eq_zero.mp h)
    exact ext (congrArg L1Carrier.fst heq) (fun k => congrFun (congrArg L1Carrier.snd heq) k)
  dist_eq x y := by
    change ‖toL1 (x - y)‖ = ‖toL1 (-x + y)‖
    have h : x - y = -( -x + y ) := by abel
    rw [h]
    change ‖-toL1 (-x + y)‖ = ‖toL1 (-x + y)‖
    exact norm_neg _
  norm_mul_le u v := norm_mul_le (toL1 u) (toL1 v)

noncomputable instance (n : ℕ) : NormedSpace ℂ (PrefixCarrier n) where
  norm_smul_le c u := norm_smul_le c (toL1 u)

noncomputable instance (n : ℕ) : NormedAlgebra ℂ (PrefixCarrier n) where
  norm_smul_le := norm_smul_le

noncomputable instance (n : ℕ) : CompleteSpace (PrefixCarrier n) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have huL1 : CauchySeq (fun m => toL1 (u m)) := Metric.cauchySeq_iff.mpr fun ε hε => by
    rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm r hr => hN m hm r hr⟩
  rcases cauchySeq_tendsto_of_complete huL1 with ⟨v, hv⟩
  have hvan : ∀ k, n ≤ k → v.snd k = 0 := fun k hk => by
    have hcoord : Tendsto (fun m => (u m).snd k) atTop (𝓝 (v.snd k)) :=
      Metric.tendsto_atTop.mpr fun ε hε => by
        rcases Metric.tendsto_atTop.mp hv ε hε with ⟨N, hN⟩
        refine ⟨N, fun m hm => lt_of_le_of_lt ?_ (hN m hm)⟩
        rw [dist_eq_norm, dist_eq_norm, L1Carrier.norm_def]
        exact (L1Carrier.norm_coord_le (toL1 (u m) - v) k).trans
          (le_add_of_nonneg_left (norm_nonneg (toL1 (u m) - v).fst))
    have hzero : (fun m => (u m).snd k) = fun _ => (0 : ℂ) := funext fun m => (u m).vanish' k hk
    exact tendsto_nhds_unique hcoord (hzero ▸ tendsto_const_nhds)
  refine ⟨⟨v.fst, v.snd, hvan⟩, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  rcases Metric.tendsto_atTop.mp hv ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm => hN m hm⟩

/-- The `k`-th basis vector `(0, e_k)` inside `PrefixCarrier n` for `k < n`. -/
def basisVec {n : ℕ} (k : ℕ) (_ : k < n) : PrefixCarrier n :=
  ⟨0, fun j => if j = k then 1 else 0, fun _ hj => if_neg (by omega)⟩

lemma decomp_attach {n : ℕ} (u : PrefixCarrier n) :
    u = algebraMap ℂ (PrefixCarrier n) u.fst +
      (Finset.range n).attach.sum (fun k =>
        u.snd k.1 • basisVec k.1 (Finset.mem_range.mp k.2)) := by
  let term : {k // k ∈ Finset.range n} → PrefixCarrier n :=
    fun k => u.snd k.1 • basisVec k.1 (Finset.mem_range.mp k.2)
  have hfst : ∀ s : Finset {k // k ∈ Finset.range n}, (s.sum term).fst = 0 := fun s => by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s _ ih =>
      rw [Finset.sum_cons]
      change u.snd a.1 * 0 + (s.sum term).fst = 0
      rw [ih, mul_zero, add_zero]
  have hsnd : ∀ (j : ℕ) (s : Finset {k // k ∈ Finset.range n}),
      (s.sum term).snd j = s.sum (fun k => if j = k.1 then u.snd k.1 else 0) := fun j s => by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change u.snd a.1 * (if j = a.1 then (1 : ℂ) else 0) + (s.sum term).snd j = _
      rw [ih]
      split_ifs <;> ring
  refine ext ?_ (fun j => ?_)
  · change u.fst = u.fst * 1 + ((Finset.range n).attach.sum term).fst
    rw [hfst, mul_one, add_zero]
  · change u.snd j = u.fst * 0 + ((Finset.range n).attach.sum term).snd j
    rw [hsnd, mul_zero, zero_add,
      Finset.sum_attach (Finset.range n) (fun k => if j = k then u.snd k else 0)]
    by_cases hj : j < n
    · rw [Finset.sum_eq_single j (fun k _ hkj => if_neg hkj.symm)
        (fun hnot => False.elim (hnot (Finset.mem_range.mpr hj))), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun k hk => if_neg (by
        have := Finset.mem_range.mp hk; omega)), u.vanish' j (le_of_not_gt hj)]

end PrefixCarrier

/-- `ℂ ⋉ {x : ℕ → ℂ | ∀ k ≥ n, x k = 0}` as an object of `ArensMichaelAlg`. -/
noncomputable def PrefixAlg (n : ℕ) : ArensMichaelAlg :=
  ofNormedAlg (PrefixCarrier n)

/-- Inclusion `PrefixAlg n ⟶ PrefixAlg m` for `n ≤ m`. -/
noncomputable def prefixHom {n m : ℕ} (hnm : n ≤ m) : PrefixAlg n ⟶ PrefixAlg m where
  toAlgHom :=
    ({ toFun := fun u => ⟨u.fst, u.snd, fun k hk => u.vanish' k (hnm.trans hk)⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl
       commutes' := fun _ => rfl } : PrefixCarrier n →ₐ[ℂ] PrefixCarrier m)
  continuous_toFun := by
    change Continuous (fun u : PrefixCarrier n =>
      (⟨u.fst, u.snd, fun k hk => u.vanish' k (hnm.trans hk)⟩ : PrefixCarrier m))
    exact Metric.continuous_iff.mpr fun _ ε hε => ⟨ε, hε, fun _ hv => hv⟩

/-! ## Object 5: `C00Alg = ℂ ⋉ c₀₀(ℕ)` with all weighted `ℓ¹` seminorms -/

/-- Carrier of `ℂ ⋉ c₀₀(ℕ)` (carrying its locally `m`-convex direct-limit topology). -/
structure C00Carrier : Type where
  fst : ℂ
  snd : ℕ →₀ ℂ

/-- Index type of nonnegative weights on `ℕ`. -/
def Weight : Type :=
  {w : ℕ → ℝ // ∀ k, 0 ≤ w k}

namespace Weight

def one : Weight := ⟨fun _ => 1, fun _ => zero_le_one⟩

instance : Inhabited Weight := ⟨one⟩

def sup (w₁ w₂ : Weight) : Weight :=
  ⟨fun k => max (w₁.1 k) (w₂.1 k), fun k => le_max_of_le_left (w₁.2 k)⟩

end Weight

namespace C00Carrier

lemma ext {u v : C00Carrier} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  cases u; cases v; cases h1; cases h2; rfl

noncomputable instance : Ring C00Carrier where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add u v := ⟨u.fst + v.fst, u.snd + v.snd⟩
  neg u := ⟨-u.fst, -u.snd⟩
  sub u v := ⟨u.fst - v.fst, u.snd - v.snd⟩
  mul u v := ⟨u.fst * v.fst, u.fst • v.snd + v.fst • u.snd⟩
  nsmul n u := ⟨n • u.fst, n • u.snd⟩
  zsmul n u := ⟨n • u.fst, n • u.snd⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  mul_assoc a b c := ext (mul_assoc _ _ _) (Finsupp.ext fun k => by
    change a.fst * b.fst * c.snd k + c.fst * (a.fst * b.snd k + b.fst * a.snd k) =
      a.fst * (b.fst * c.snd k + c.fst * b.snd k) + b.fst * c.fst * a.snd k
    ring)
  one_mul a := ext (one_mul _) (by change (1 : ℂ) • a.snd + a.fst • (0 : ℕ →₀ ℂ) = a.snd; simp)
  mul_one a := ext (mul_one _) (by change a.fst • (0 : ℕ →₀ ℂ) + (1 : ℂ) • a.snd = a.snd; simp)
  left_distrib a b c := ext (mul_add _ _ _) (Finsupp.ext fun k => by
    change a.fst * (b.snd k + c.snd k) + (b.fst + c.fst) * a.snd k =
      (a.fst * b.snd k + b.fst * a.snd k) + (a.fst * c.snd k + c.fst * a.snd k)
    ring)
  right_distrib a b c := ext (add_mul _ _ _) (Finsupp.ext fun k => by
    change (a.fst + b.fst) * c.snd k + c.fst * (a.snd k + b.snd k) =
      (a.fst * c.snd k + c.fst * a.snd k) + (b.fst * c.snd k + c.fst * b.snd k)
    ring)
  zero_mul a := ext (zero_mul _) (by change (0 : ℂ) • a.snd + a.fst • (0 : ℕ →₀ ℂ) = 0; simp)
  mul_zero a := ext (mul_zero _) (by change a.fst • (0 : ℕ →₀ ℂ) + (0 : ℂ) • a.snd = 0; simp)
  natCast_zero := ext Nat.cast_zero rfl
  natCast_succ n := ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := ext (Int.cast_natCast n) rfl
  intCast_negSucc n := ext (Int.cast_negSucc n) neg_zero.symm

noncomputable instance : SMul ℂ C00Carrier where
  smul c u := ⟨c * u.fst, c • u.snd⟩

noncomputable instance : Module ℂ C00Carrier where
  one_smul _ := ext (one_mul _) (one_smul ℂ _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (mul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (mul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_mul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_mul _) (zero_smul ℂ _)

noncomputable instance : Algebra ℂ C00Carrier :=
  Algebra.ofModule
    (fun c u v => ext (mul_assoc c u.fst v.fst) (Finsupp.ext fun k => by
      change (c * u.fst) * v.snd k + v.fst * (c * u.snd k) =
        c * (u.fst * v.snd k + v.fst * u.snd k)
      ring))
    (fun c u v => ext (mul_left_comm u.fst c v.fst) (Finsupp.ext fun k => by
      change u.fst * (c * v.snd k) + (c * v.fst) * u.snd k =
        c * (u.fst * v.snd k + v.fst * u.snd k)
      ring))

/-- Weighted sum `∑ k ∈ x.support, w k * ‖x k‖` on `ℕ →₀ ℂ`. -/
noncomputable def wsum (w : Weight) (x : ℕ →₀ ℂ) : ℝ :=
  ∑ k ∈ x.support, w.1 k * ‖x k‖

lemma wsum_eq_sum_of_subset (w : Weight) (x : ℕ →₀ ℂ) {F : Finset ℕ} (hF : x.support ⊆ F) :
    wsum w x = ∑ k ∈ F, w.1 k * ‖x k‖ :=
  Finset.sum_subset hF fun k _ hk => by
    rw [Finsupp.notMem_support_iff.mp hk, norm_zero, mul_zero]

lemma wsum_nonneg (w : Weight) (x : ℕ →₀ ℂ) : 0 ≤ wsum w x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (w.2 k) (norm_nonneg _)

lemma wsum_add_le (w : Weight) (x y : ℕ →₀ ℂ) : wsum w (x + y) ≤ wsum w x + wsum w y := by
  rw [wsum_eq_sum_of_subset w (x + y) Finsupp.support_add,
    wsum_eq_sum_of_subset w x Finset.subset_union_left,
    wsum_eq_sum_of_subset w y Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_add, Finsupp.add_apply]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (w.2 k)

lemma wsum_smul (w : Weight) (c : ℂ) (x : ℕ →₀ ℂ) : wsum w (c • x) = ‖c‖ * wsum w x := by
  rw [wsum_eq_sum_of_subset w (c • x) Finsupp.support_smul, wsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, norm_mul]
  ring

lemma term_le_wsum (w : Weight) (x : ℕ →₀ ℂ) (k : ℕ) : w.1 k * ‖x k‖ ≤ wsum w x := by
  by_cases hk : k ∈ x.support
  · exact Finset.single_le_sum (fun j _ => mul_nonneg (w.2 j) (norm_nonneg _)) hk
  · rw [Finsupp.notMem_support_iff.mp hk, norm_zero, mul_zero]
    exact wsum_nonneg w x

/-- The family of weighted `ℓ¹` algebra seminorms on `C00Carrier`. -/
noncomputable def pFam : SeminormFamily ℂ C00Carrier Weight := fun w =>
  { toFun := fun u => ‖u.fst‖ + wsum w u.snd
    map_zero' := by change ‖(0 : ℂ)‖ + wsum w 0 = 0; simp [wsum]
    add_le' := fun u v => by
      have h1 : ‖u.fst + v.fst‖ ≤ ‖u.fst‖ + ‖v.fst‖ := norm_add_le _ _
      have h2 : wsum w (u.snd + v.snd) ≤ wsum w u.snd + wsum w v.snd := wsum_add_le w _ _
      change ‖u.fst + v.fst‖ + wsum w (u.snd + v.snd) ≤ _
      linarith
    neg' := fun u => by
      change ‖-u.fst‖ + wsum w (-u.snd) = ‖u.fst‖ + wsum w u.snd
      simp [wsum]
    smul' := fun c u => by
      change ‖c * u.fst‖ + wsum w (c • u.snd) = ‖c‖ * (‖u.fst‖ + wsum w u.snd)
      rw [norm_mul, wsum_smul]
      ring }

lemma pFam_apply (w : Weight) (u : C00Carrier) :
    pFam w u = ‖u.fst‖ + wsum w u.snd := rfl

lemma pFam_submult (w : Weight) (u v : C00Carrier) :
    pFam w (u * v) ≤ pFam w u * pFam w v := by
  rw [pFam_apply, pFam_apply, pFam_apply]
  refine submult_ineq (wsum_nonneg w u.snd) (wsum_nonneg w v.snd) (norm_mul u.fst v.fst).le ?_
  calc
    wsum w (u.fst • v.snd + v.fst • u.snd)
        ≤ wsum w (u.fst • v.snd) + wsum w (v.fst • u.snd) := wsum_add_le w _ _
    _ = ‖u.fst‖ * wsum w v.snd + ‖v.fst‖ * wsum w u.snd := by rw [wsum_smul, wsum_smul]

lemma pFam_mono {w₁ w₂ : Weight} (h : ∀ k, w₁.1 k ≤ w₂.1 k) (u : C00Carrier) :
    pFam w₁ u ≤ pFam w₂ u := by
  rw [pFam_apply, pFam_apply]
  exact add_le_add le_rfl (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (h k) (norm_nonneg _))

lemma finset_sup_le_weight (s : Finset Weight) :
    ∃ w : Weight, s.sup pFam ≤ pFam w := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Weight.one, by simp⟩
  | cons a s _ ih =>
    rcases ih with ⟨w, hw⟩
    refine ⟨Weight.sup a w, ?_⟩
    rw [Finset.sup_cons]
    exact sup_le (fun u => pFam_mono (fun k => le_max_left _ _) u)
      (hw.trans fun u => pFam_mono (fun k => le_max_right _ _) u)

noncomputable instance : UniformSpace C00Carrier :=
  @IsTopologicalAddGroup.rightUniformSpace C00Carrier _
    pFam.moduleFilterBasis.topology
    pFam.addGroupFilterBasis.isTopologicalAddGroup

instance : IsTopologicalAddGroup C00Carrier :=
  pFam.addGroupFilterBasis.isTopologicalAddGroup

instance : IsUniformAddGroup C00Carrier :=
  isUniformAddGroup_of_addCommGroup

lemma withSeminorms_pFam : WithSeminorms pFam :=
  SeminormFamily.withSeminorms_of_hasBasis pFam pFam.addGroupFilterBasis.nhds_zero_hasBasis

lemma mem_nhds_zero_iff (S : Set C00Carrier) :
    S ∈ 𝓝 (0 : C00Carrier) ↔ ∃ (w : Weight) (r : ℝ), 0 < r ∧ ∀ u, pFam w u < r → u ∈ S := by
  rw [withSeminorms_pFam.hasBasis_zero_ball.mem_iff]
  constructor
  · rintro ⟨⟨s, r⟩, hr, hBS⟩
    have hr' : 0 < r := hr
    rcases finset_sup_le_weight s with ⟨w, hw⟩
    refine ⟨w, r, hr', fun u hu => hBS ?_⟩
    rw [Seminorm.mem_ball_zero]
    exact lt_of_le_of_lt (hw u) hu
  · rintro ⟨w, r, hr, hS⟩
    refine ⟨⟨{w}, r⟩, hr, fun u hu => hS u ?_⟩
    rw [Seminorm.mem_ball_zero, Finset.sup_singleton] at hu
    exact hu

instance : T2Space C00Carrier := by
  refine ⟨fun u v huv => ?_⟩
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hpos : 0 < pFam Weight.one (u - v) := by
    refine lt_of_le_of_ne (apply_nonneg _ _) (fun heq => hsub ?_)
    have h0 : ‖(u - v).fst‖ + wsum Weight.one (u - v).snd = 0 := heq.symm
    have hws : 0 ≤ wsum Weight.one (u - v).snd := wsum_nonneg Weight.one (u - v).snd
    have h1 : ‖(u - v).fst‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    have h2 : wsum Weight.one (u - v).snd = 0 := by linarith [norm_nonneg (u - v).fst]
    refine ext (norm_eq_zero.mp h1) (Finsupp.ext fun k => ?_)
    have hk : Weight.one.1 k * ‖(u - v).snd k‖ ≤ 0 :=
      (term_le_wsum Weight.one (u - v).snd k).trans h2.le
    have hk' : ‖(u - v).snd k‖ ≤ 0 := by simpa only [Weight.one, one_mul] using hk
    exact norm_eq_zero.mp (le_antisymm hk' (norm_nonneg _))
  have hcont : Continuous (pFam Weight.one) := withSeminorms_pFam.continuous_seminorm Weight.one
  let U : Set C00Carrier := {z | pFam Weight.one (z - u) < pFam Weight.one (u - v) / 2}
  let V : Set C00Carrier := {z | pFam Weight.one (z - v) < pFam Weight.one (u - v) / 2}
  refine ⟨U, V,
    isOpen_lt (hcont.comp (continuous_id.sub continuous_const)) continuous_const,
    isOpen_lt (hcont.comp (continuous_id.sub continuous_const)) continuous_const,
    by simp [U, half_pos hpos], by simp [V, half_pos hpos],
    Set.disjoint_left.mpr fun z hzU hzV => ?_⟩
  have htri : pFam Weight.one (u - v) ≤ pFam Weight.one (z - u) + pFam Weight.one (z - v) := by
    have heq : u - v = -(z - u) + (z - v) := by abel
    rw [heq]
    exact (map_add_le_add (pFam Weight.one) _ _).trans (by rw [map_neg_eq_map])
  have hU : pFam Weight.one (z - u) < pFam Weight.one (u - v) / 2 := hzU
  have hV : pFam Weight.one (z - v) < pFam Weight.one (u - v) / 2 := hzV
  linarith

lemma cauchy_entourage {ℱ : Filter C00Carrier} (hℱ : Cauchy ℱ) (w : Weight) {r : ℝ}
    (hr : 0 < r) : ∃ U ∈ ℱ, ∀ u ∈ U, ∀ v ∈ U, pFam w (v - u) < r := by
  have hN : {z : C00Carrier | pFam w z < r} ∈ 𝓝 (0 : C00Carrier) :=
    (mem_nhds_zero_iff _).mpr ⟨w, r, hr, fun _ h => h⟩
  have hent : {q : C00Carrier × C00Carrier | pFam w (q.2 - q.1) < r} ∈ uniformity C00Carrier := by
    rw [uniformity_eq_comap_nhds_zero']
    refine Filter.mem_comap.mpr ⟨{z : C00Carrier | pFam w z < r}, hN, fun q hq => ?_⟩
    have hq' : pFam w (q.2 + -q.1) < r := hq
    rwa [← sub_eq_add_neg] at hq'
  rcases Filter.mem_prod_self_iff.mp (hℱ.2 hent) with ⟨U, hU, hUU⟩
  exact ⟨U, hU, fun u hu v hv => hUU (Set.mk_mem_prod hu hv)⟩

instance : CompleteSpace C00Carrier := by
  refine ⟨fun {ℱ} hℱ => ?_⟩
  have hne : ℱ.NeBot := hℱ.1
  have hfst_cont : UniformContinuous (fun u : C00Carrier => u.fst) := by
    let f : C00Carrier →+ ℂ := AddMonoidHom.mk' (fun u : C00Carrier => u.fst) (fun _ _ => rfl)
    refine uniformContinuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    refine (mem_nhds_zero_iff _).mpr ⟨Weight.one, ε, hε, fun u hu => ?_⟩
    change dist u.fst 0 < ε
    rw [dist_zero_right]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (wsum_nonneg Weight.one u.snd)) hu
  have hsnd_cont : ∀ k : ℕ, UniformContinuous (fun u : C00Carrier => u.snd k) := fun k => by
    let f : C00Carrier →+ ℂ := AddMonoidHom.mk' (fun u : C00Carrier => u.snd k) (fun _ _ => rfl)
    refine uniformContinuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    refine (mem_nhds_zero_iff _).mpr ⟨Weight.one, ε, hε, fun u hu => ?_⟩
    change dist (u.snd k) 0 < ε
    rw [dist_zero_right]
    have hk : ‖u.snd k‖ ≤ wsum Weight.one u.snd := by
      simpa only [Weight.one, one_mul] using term_le_wsum Weight.one u.snd k
    exact lt_of_le_of_lt (hk.trans (le_add_of_nonneg_left (norm_nonneg u.fst))) hu
  rcases CompleteSpace.complete (hℱ.map hfst_cont) with ⟨cLim, hcLim⟩
  choose xLim hxLim using fun k => CompleteSpace.complete (hℱ.map (hsnd_cont k))
  have hfin : {k : ℕ | xLim k ≠ 0}.Finite := by
    by_contra hinf
    let wDiag : Weight :=
      ⟨fun k => if xLim k = 0 then 0 else 3 / ‖xLim k‖,
        fun k => by
          dsimp only
          split_ifs
          · exact le_rfl
          · exact div_nonneg (by norm_num) (norm_nonneg _)⟩
    rcases cauchy_entourage hℱ wDiag one_pos with ⟨U, hU, hUU⟩
    rcases hne.nonempty_of_mem hU with ⟨u₀, hu₀⟩
    have hinf' : ({k : ℕ | xLim k ≠ 0} \ (u₀.snd.support : Set ℕ)).Infinite :=
      Set.Infinite.sdiff hinf u₀.snd.support.finite_toSet
    rcases hinf'.nonempty with ⟨k₀, hk₀ne, hk₀not⟩
    have hu₀k : u₀.snd k₀ = 0 := Finsupp.notMem_support_iff.mp hk₀not
    have hpos : 0 < ‖xLim k₀‖ := norm_pos_iff.mpr hk₀ne
    have hnear : {v : C00Carrier | ‖v.snd k₀ - xLim k₀‖ < ‖xLim k₀‖ / 3} ∈ ℱ := by
      have hball : Metric.ball (xLim k₀) (‖xLim k₀‖ / 3) ∈ 𝓝 (xLim k₀) :=
        Metric.ball_mem_nhds (xLim k₀) (div_pos hpos (by norm_num))
      refine Filter.mem_of_superset (Filter.mem_map.mp (hxLim k₀ hball)) fun v hv => ?_
      change ‖v.snd k₀ - xLim k₀‖ < ‖xLim k₀‖ / 3
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hv
    rcases hne.nonempty_of_mem (Filter.inter_mem hU hnear) with ⟨v, hvU, hvNear⟩
    have hsmall : wDiag.1 k₀ * ‖v.snd k₀‖ < 1 := by
      have h1 := term_le_wsum wDiag (v - u₀).snd k₀
      have h2 := (le_add_of_nonneg_left (norm_nonneg (v - u₀).fst)).trans_lt (hUU u₀ hu₀ v hvU)
      have h3 : wDiag.1 k₀ * ‖v.snd k₀ - u₀.snd k₀‖ < 1 := lt_of_le_of_lt h1 h2
      simpa only [hu₀k, sub_zero] using h3
    have hwval : wDiag.1 k₀ = 3 / ‖xLim k₀‖ := if_neg hk₀ne
    rw [hwval, div_mul_eq_mul_div, div_lt_one hpos] at hsmall
    have hvlt : ‖v.snd k₀ - xLim k₀‖ < ‖xLim k₀‖ / 3 := hvNear
    have htri : ‖xLim k₀‖ ≤ ‖v.snd k₀‖ + ‖v.snd k₀ - xLim k₀‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (v.snd k₀) (v.snd k₀ - xLim k₀)
    linarith
  let uLim : C00Carrier :=
    ⟨cLim, Finsupp.onFinset hfin.toFinset xLim (fun k hk => hfin.mem_toFinset.mpr hk)⟩
  have huLim_snd : ∀ k, uLim.snd k = xLim k := fun _ => rfl
  refine ⟨uLim, fun S hS => ?_⟩
  have hS0 : (fun z => z + uLim) ⁻¹' S ∈ 𝓝 (0 : C00Carrier) :=
    (continuous_add_const uLim).continuousAt.preimage_mem_nhds
      (by simpa only [zero_add] using hS)
  rcases (mem_nhds_zero_iff _).mp hS0 with ⟨w, r, hr, hrS⟩
  rcases cauchy_entourage hℱ w (half_pos hr) with ⟨U, hU, hUU⟩
  refine Filter.mem_of_superset hU fun u hu => ?_
  have hle : pFam w (u - uLim) ≤ r / 2 := by
    let F : Finset ℕ := u.snd.support ∪ uLim.snd.support
    have hsub : (u - uLim).snd.support ⊆ F := fun k hk => by
      rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      by_contra hnot
      push Not at hnot
      exact Finsupp.mem_support_iff.mp hk (by
        change u.snd k - uLim.snd k = 0
        rw [hnot.1, hnot.2, sub_zero])
    rw [pFam_apply, wsum_eq_sum_of_subset w (u - uLim).snd hsub]
    have ht1 : Tendsto (fun v : C00Carrier => ‖u.fst - v.fst‖) ℱ (𝓝 ‖u.fst - uLim.fst‖) :=
      (tendsto_const_nhds.sub hcLim).norm
    have ht2 : Tendsto (fun v : C00Carrier => ∑ k ∈ F, w.1 k * ‖u.snd k - v.snd k‖) ℱ
        (𝓝 (∑ k ∈ F, w.1 k * ‖u.snd k - uLim.snd k‖)) :=
      tendsto_finsetSum F fun k _ => by
        have hxk : Tendsto (fun v : C00Carrier => v.snd k) ℱ (𝓝 (uLim.snd k)) := by
          rw [huLim_snd k]; exact hxLim k
        exact ((tendsto_const_nhds.sub hxk).norm).const_mul _
    by_contra hnotle
    have hgt : r / 2 < ‖u.fst - uLim.fst‖ + ∑ k ∈ F, w.1 k * ‖u.snd k - uLim.snd k‖ :=
      lt_of_not_ge hnotle
    have hev : {v : C00Carrier |
        r / 2 < ‖u.fst - v.fst‖ + ∑ k ∈ F, w.1 k * ‖u.snd k - v.snd k‖} ∈ ℱ :=
      (ht1.add ht2).eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hgt)
    rcases hne.nonempty_of_mem (Filter.inter_mem hU hev) with ⟨v, hvU, hvgt⟩
    have hFsub : (∑ k ∈ F, w.1 k * ‖u.snd k - v.snd k‖) ≤ wsum w (u - v).snd := by
      rw [wsum_eq_sum_of_subset w (u - v).snd (Finset.subset_union_right (s₁ := F))]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun k _ _ => mul_nonneg (w.2 k) (norm_nonneg _))
    have hle' : ‖u.fst - v.fst‖ + (∑ k ∈ F, w.1 k * ‖u.snd k - v.snd k‖) < r / 2 :=
      (add_le_add le_rfl hFsub).trans_lt (hUU v hvU u hu)
    exact (lt_irrefl (r / 2)) (lt_trans hvgt hle')
  have hmem : u - uLim ∈ (fun z => z + uLim) ⁻¹' S :=
    hrS (u - uLim) (lt_of_le_of_lt hle (by linarith))
  simpa only [Set.mem_preimage, sub_add_cancel] using hmem

end C00Carrier

/-- `ℂ ⋉ c₀₀(ℕ)` as an object of `ArensMichaelAlg`. -/
noncomputable def C00Alg : ArensMichaelAlg where
  carrier := C00Carrier
  ring := inferInstance
  algebra := inferInstance
  uniformSpace := inferInstance
  isUniformAddGroup := inferInstance
  completeSpace := inferInstance
  t2Space := inferInstance
  isArensMichael :=
    ⟨Weight, C00Carrier.pFam, C00Carrier.pFam_submult, C00Carrier.withSeminorms_pFam⟩

/-! ## Diagrams `diagK`, `diagG`, `diagH : ℕ ⥤ ArensMichaelAlg` and morphisms -/

/-- The finite-prefix diagram `n ↦ PrefixAlg n`. -/
noncomputable def diagK : ℕ ⥤ ArensMichaelAlg where
  obj := PrefixAlg
  map f := prefixHom (leOfHom f)
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

/-- The constant diagram `n ↦ L1Alg`. -/
noncomputable def diagG : ℕ ⥤ ArensMichaelAlg :=
  (Functor.const ℕ).obj L1Alg

/-- The tail-truncation diagram `n ↦ C0TailAlg n`. -/
noncomputable def diagH : ℕ ⥤ ArensMichaelAlg where
  obj := C0TailAlg
  map f := tailHom (leOfHom f)
  map_id n := hom_ext fun u => C0TailCarrier.ext rfl fun k => by
    change (if n ≤ k then u.snd k else 0) = u.snd k
    split_ifs with h
    · rfl
    · exact (u.vanish' k (lt_of_not_ge h)).symm
  map_comp {a b c} f g := hom_ext fun u => C0TailCarrier.ext rfl fun k => by
    have hbc : b ≤ c := leOfHom g
    change (if c ≤ k then u.snd k else 0) = if c ≤ k then (if b ≤ k then u.snd k else 0) else 0
    split_ifs with hc hb
    · rfl
    · exact False.elim (hb (hbc.trans hc))
    · rfl

/-- Underlying map of `α_n : L1Alg ⟶ C0TailAlg n`. -/
def alphaFun (n : ℕ) (u : L1Carrier) : C0TailCarrier n :=
  ⟨u.fst, fun k => if n ≤ k then u.snd k else 0,
    (tendsto_zero_iff_norm_tendsto_zero.mpr u.summable'.tendsto_atTop_zero).congr'
      (eventually_atTop.mpr ⟨n, fun _ hk => (if_pos hk).symm⟩),
    fun _ hk => if_neg (not_le_of_gt hk)⟩

/-- Morphism `α_n : L1Alg ⟶ C0TailAlg n` keeping the scalar and coordinates `≥ n`. -/
noncomputable def alphaHom (n : ℕ) : L1Alg ⟶ C0TailAlg n where
  toAlgHom :=
    ({ toFun := alphaFun n
       map_one' := C0TailCarrier.ext rfl fun _ => by dsimp [alphaFun]; split_ifs <;> rfl
       map_mul' := fun u v => C0TailCarrier.ext rfl fun k => by
         change (if n ≤ k then u.fst * v.snd k + v.fst * u.snd k else 0) =
           u.fst * (if n ≤ k then v.snd k else 0) + v.fst * (if n ≤ k then u.snd k else 0)
         split_ifs <;> ring
       map_zero' := C0TailCarrier.ext rfl fun _ => by dsimp [alphaFun]; split_ifs <;> rfl
       map_add' := fun u v => C0TailCarrier.ext rfl fun k => by
         change (if n ≤ k then u.snd k + v.snd k else 0) =
           (if n ≤ k then u.snd k else 0) + (if n ≤ k then v.snd k else 0)
         split_ifs <;> ring
       commutes' := fun c => C0TailCarrier.ext rfl fun k => by
         change (if n ≤ k then c * (0 : ℂ) else 0) = c * (0 : ℂ)
         split_ifs <;> ring } : L1Carrier →ₐ[ℂ] C0TailCarrier n)
  continuous_toFun := by
    change Continuous (alphaFun n)
    refine Metric.continuous_iff.mpr fun u ε hε => ⟨ε, hε, fun v hv => lt_of_le_of_lt ?_ hv⟩
    rw [dist_eq_norm, dist_eq_norm, C0TailCarrier.norm_def, L1Carrier.norm_def]
    refine add_le_add le_rfl (ciSup_le fun k => ?_)
    change ‖(if n ≤ k then v.snd k else 0) - (if n ≤ k then u.snd k else 0)‖ ≤ _
    split_ifs
    · exact L1Carrier.norm_coord_le (v - u) k
    · simp only [sub_zero, norm_zero]
      exact tsum_nonneg fun _ => norm_nonneg _

/-- Underlying map of `β_n : L1Alg ⟶ C0TailAlg n`. -/
def betaFun (n : ℕ) (u : L1Carrier) : C0TailCarrier n :=
  ⟨u.fst, 0, tendsto_const_nhds, fun _ _ => rfl⟩

/-- Morphism `β_n : L1Alg ⟶ C0TailAlg n` keeping only the scalar part. -/
noncomputable def betaHom (n : ℕ) : L1Alg ⟶ C0TailAlg n where
  toAlgHom :=
    ({ toFun := betaFun n
       map_one' := rfl
       map_mul' := fun u v => C0TailCarrier.ext rfl fun _ => by
         change (0 : ℂ) = u.fst * 0 + v.fst * 0; ring
       map_zero' := rfl
       map_add' := fun _ _ => C0TailCarrier.ext rfl fun _ => (add_zero 0).symm
       commutes' := fun c => C0TailCarrier.ext rfl fun _ => (mul_zero c).symm } :
      L1Carrier →ₐ[ℂ] C0TailCarrier n)
  continuous_toFun := by
    change Continuous (betaFun n)
    refine Metric.continuous_iff.mpr fun u ε hε => ⟨ε, hε, fun v hv => lt_of_le_of_lt ?_ hv⟩
    rw [dist_eq_norm, dist_eq_norm, C0TailCarrier.norm_def, L1Carrier.norm_def]
    refine add_le_add le_rfl (ciSup_le fun _ => ?_)
    change ‖(0 : ℂ) - 0‖ ≤ _
    simp only [sub_self, norm_zero]
    exact tsum_nonneg fun _ => norm_nonneg _

/-- Natural transformation `α : diagG ⟶ diagH`. -/
noncomputable def natAlpha : diagG ⟶ diagH where
  app := alphaHom
  naturality {n m} f := hom_ext fun u => C0TailCarrier.ext rfl fun k => by
    have hnm : n ≤ m := leOfHom f
    change (if m ≤ k then u.snd k else 0) =
      if m ≤ k then (if n ≤ k then u.snd k else 0) else 0
    split_ifs with hm hn
    · rfl
    · exact False.elim (hn (hnm.trans hm))
    · rfl

/-- Natural transformation `β : diagG ⟶ diagH`. -/
noncomputable def natBeta : diagG ⟶ diagH where
  app := betaHom
  naturality {n m} _ := hom_ext fun _ => C0TailCarrier.ext rfl fun k => by
    change (0 : ℂ) = if m ≤ k then 0 else 0
    split_ifs <;> rfl

/-- Isometric inclusion `ι_n : PrefixAlg n ⟶ L1Alg`. -/
noncomputable def iotaHom (n : ℕ) : PrefixAlg n ⟶ L1Alg where
  toAlgHom :=
    ({ toFun := PrefixCarrier.toL1
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl
       commutes' := fun _ => rfl } : PrefixCarrier n →ₐ[ℂ] L1Carrier)
  continuous_toFun := by
    change Continuous (PrefixCarrier.toL1 (n := n))
    exact Metric.continuous_iff.mpr fun _ ε hε => ⟨ε, hε, fun _ hv => hv⟩

/-- Natural transformation `ι : diagK ⟶ diagG`. -/
noncomputable def natIota : diagK ⟶ diagG where
  app := iotaHom
  naturality _ _ _ := hom_ext fun _ => L1Carrier.ext rfl fun _ => rfl

lemma natIota_condition : natIota ≫ natAlpha = natIota ≫ natBeta := by
  refine NatTrans.ext (funext fun n => hom_ext fun u => C0TailCarrier.ext rfl fun k => ?_)
  change (if n ≤ k then u.snd k else 0) = 0
  split_ifs with h
  · exact u.vanish' k h
  · rfl

/-- `Fork.ofι natIota natIota_condition` is an equalizer of `(natAlpha, natBeta)` in
`ℕ ⥤ ArensMichaelAlg`. -/
noncomputable def isLimitIotaFork :
    IsLimit (Fork.ofι natIota natIota_condition) := by
  refine Fork.IsLimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)
  · have hvan : ∀ (n : ℕ) (d : (s.pt.obj n).carrier) (k : ℕ),
        n ≤ k → ((s.ι.app n).toAlgHom d).snd k = 0 := fun n d k hk => by
      have hcond := congrArg (fun f : s.pt.obj n ⟶ C0TailAlg n =>
        (f.toAlgHom d).snd k) (NatTrans.congr_app s.condition n)
      have hcond' : (if n ≤ k then ((s.ι.app n).toAlgHom d).snd k else 0) = 0 := hcond
      rwa [if_pos hk] at hcond'
    let liftFun : ∀ n : ℕ, (s.pt.obj n).carrier → PrefixCarrier n := fun n d =>
      ⟨((s.ι.app n).toAlgHom d).fst, ((s.ι.app n).toAlgHom d).snd, hvan n d⟩
    refine
      { app := fun n =>
          { toAlgHom :=
              ({ toFun := liftFun n
                 map_one' := PrefixCarrier.ext
                   (congrArg L1Carrier.fst (s.ι.app n).toAlgHom.map_one)
                   (fun k => congrFun (congrArg L1Carrier.snd (s.ι.app n).toAlgHom.map_one) k)
                 map_mul' := fun x y => PrefixCarrier.ext
                   (congrArg L1Carrier.fst ((s.ι.app n).toAlgHom.map_mul x y))
                   (fun k => congrFun (congrArg L1Carrier.snd
                     ((s.ι.app n).toAlgHom.map_mul x y)) k)
                 map_zero' := PrefixCarrier.ext
                   (congrArg L1Carrier.fst (s.ι.app n).toAlgHom.map_zero)
                   (fun k => congrFun (congrArg L1Carrier.snd (s.ι.app n).toAlgHom.map_zero) k)
                 map_add' := fun x y => PrefixCarrier.ext
                   (congrArg L1Carrier.fst ((s.ι.app n).toAlgHom.map_add x y))
                   (fun k => congrFun (congrArg L1Carrier.snd
                     ((s.ι.app n).toAlgHom.map_add x y)) k)
                 commutes' := fun c => PrefixCarrier.ext
                   (congrArg L1Carrier.fst ((s.ι.app n).toAlgHom.commutes c))
                   (fun k => congrFun (congrArg L1Carrier.snd
                     ((s.ι.app n).toAlgHom.commutes c)) k) } :
                (s.pt.obj n).carrier →ₐ[ℂ] PrefixCarrier n)
            continuous_toFun := by
              change Continuous (liftFun n)
              let g : (s.pt.obj n).carrier → L1Carrier := (s.ι.app n).toAlgHom
              have hsrc : Continuous g := (s.ι.app n).continuous_toFun
              refine continuous_iff_continuousAt.mpr fun d₀ =>
                Metric.tendsto_nhds.mpr fun ε hε => ?_
              have hball : Metric.ball (g d₀) ε ∈ 𝓝 (g d₀) := Metric.ball_mem_nhds (g d₀) hε
              exact Filter.mem_of_superset (hsrc.continuousAt.preimage_mem_nhds hball)
                fun _ hd => hd }
        naturality := fun _ _ f => hom_ext fun d => by
          have hnat := congrArg (fun h : s.pt.obj _ ⟶ L1Alg => h.toAlgHom d)
            (s.ι.naturality f)
          exact PrefixCarrier.ext (congrArg L1Carrier.fst hnat)
            (fun k => congrFun (congrArg L1Carrier.snd hnat) k) }
  · exact NatTrans.ext (funext fun _ => hom_ext fun _ => L1Carrier.ext rfl fun _ => rfl)
  · refine NatTrans.ext (funext fun n => hom_ext fun d => ?_)
    have h := congrArg (fun h : s.pt.obj n ⟶ L1Alg => h.toAlgHom d)
      (NatTrans.congr_app hm n)
    exact PrefixCarrier.ext (congrArg L1Carrier.fst h)
      (fun k => congrFun (congrArg L1Carrier.snd h) k)

/-! ## The three colimit cocones in `ArensMichaelAlg` -/

/-- Cocone presenting `L1Alg` as the colimit of the constant diagram `diagG`. -/
noncomputable def l1Cocone : Cocone diagG where
  pt := L1Alg
  ι :=
    { app := fun _ => 𝟙 L1Alg
      naturality := fun _ _ _ => by simp [diagG] }

/-- `L1Alg` is a colimit of `diagG`. -/
noncomputable def isColimitL1 : IsColimit l1Cocone where
  desc s := s.ι.app 0
  fac s n := by
    have h := s.ι.naturality (homOfLE (Nat.zero_le n))
    simpa [diagG, l1Cocone] using h.symm
  uniq _ _ hm := (Category.id_comp _).symm.trans (hm 0)

/-- Scalar-part projection `C0TailAlg n ⟶ ScalarAlg`. -/
noncomputable def scalarProj (n : ℕ) : C0TailAlg n ⟶ ScalarAlg where
  toAlgHom :=
    ({ toFun := C0TailCarrier.fst
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl
       commutes' := fun c => mul_one c } : C0TailCarrier n →ₐ[ℂ] ℂ)
  continuous_toFun := by
    change Continuous (C0TailCarrier.fst : C0TailCarrier n → ℂ)
    exact Metric.continuous_iff.mpr fun u ε hε => ⟨ε, hε, fun v hv => lt_of_le_of_lt
      (by
        rw [dist_eq_norm, dist_eq_norm, C0TailCarrier.norm_def]
        exact le_add_of_nonneg_right (C0TailCarrier.iSup_nonneg (v - u))) hv⟩

/-- Cocone presenting `ScalarAlg` as the colimit of `diagH` in `ArensMichaelAlg`. -/
noncomputable def scalarCocone : Cocone diagH where
  pt := ScalarAlg
  ι :=
    { app := scalarProj
      naturality := fun _ _ _ => hom_ext fun _ => rfl }

/-- `ScalarAlg` is a colimit of `diagH` in `ArensMichaelAlg`. -/
noncomputable def isColimitScalar : IsColimit scalarCocone where
  desc s :=
    { toAlgHom := Algebra.ofId ℂ s.pt.carrier
      continuous_toFun := continuous_algebraMap_am s.pt }
  fac s n := hom_ext fun u => by
    let uTail : C0TailCarrier n := ⟨0, u.snd, u.tendsto', u.vanish'⟩
    have hsplit : u = algebraMap ℂ (C0TailCarrier n) u.fst + uTail :=
      C0TailCarrier.ext (by change u.fst = u.fst * 1 + 0; ring)
        (fun k => by change u.snd k = u.fst * 0 + u.snd k; ring)
    have hvan : (s.ι.app n).toAlgHom uTail = 0 := by
      rcases s.pt.isArensMichael with ⟨ι, p, _, hp⟩
      refine eq_zero_of_seminorms_zero hp fun i => ?_
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (apply_nonneg _ _)
      rw [zero_add]
      have hs0 : Continuous (fun z : C0TailCarrier 0 => (s.ι.app 0).toAlgHom z) :=
        (s.ι.app 0).continuous_toFun
      have hcont : Continuous (fun z : C0TailCarrier 0 => p i ((s.ι.app 0).toAlgHom z)) :=
        (hp.continuous_seminorm i).comp hs0
      have h0 : p i ((s.ι.app 0).toAlgHom 0) = 0 := by simp
      rcases Metric.continuousAt_iff.mp hcont.continuousAt ε hε with ⟨δ, hδ, hball⟩
      rcases Metric.tendsto_atTop.mp u.tendsto' (δ / 2) (half_pos hδ) with ⟨K, hK⟩
      let M : ℕ := max n K
      let zM : C0TailCarrier 0 :=
        ⟨0, fun k => if M ≤ k then u.snd k else 0,
          u.tendsto'.congr' (eventually_atTop.mpr ⟨M, fun k hk => (if_pos hk).symm⟩),
          fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
      have hzM : ‖zM‖ < δ := by
        rw [C0TailCarrier.norm_def]
        have hsup : (⨆ k, ‖zM.snd k‖) ≤ δ / 2 := ciSup_le fun k => by
          change ‖if M ≤ k then u.snd k else 0‖ ≤ δ / 2
          split_ifs with hMk
          · have hk := hK k ((le_max_right n K).trans hMk)
            rw [dist_zero_right] at hk
            exact hk.le
          · rw [norm_zero]
            exact (half_pos hδ).le
        have hfst0 : ‖zM.fst‖ = 0 := norm_zero
        linarith
      have hpi : p i ((s.ι.app 0).toAlgHom zM) < ε := by
        have hdist : dist zM 0 < δ := by rwa [dist_zero_right]
        have hb := hball hdist
        have hzero : p i ((s.ι.app 0).toAlgHom (0 : C0TailCarrier 0)) = 0 := h0
        rw [Real.dist_eq, hzero, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at hb
        exact hb
      have hmatch : (diagH.map (homOfLE (Nat.zero_le M))).toAlgHom zM =
          (diagH.map (homOfLE (le_max_left n K))).toAlgHom uTail :=
        C0TailCarrier.ext rfl fun k => by
          change (if M ≤ k then (if M ≤ k then u.snd k else 0) else 0) =
            if M ≤ k then u.snd k else 0
          split_ifs <;> rfl
      have heq : (s.ι.app n).toAlgHom uTail = (s.ι.app 0).toAlgHom zM := by
        have h1 := congrArg (fun f : C0TailAlg n ⟶ s.pt => f.toAlgHom uTail)
          (s.w (homOfLE (le_max_left n K)))
        have h2 := congrArg (fun f : C0TailAlg 0 ⟶ s.pt => f.toAlgHom zM)
          (s.w (homOfLE (Nat.zero_le M)))
        exact h1.symm.trans ((congrArg (s.ι.app M).toAlgHom hmatch.symm).trans h2)
      rwa [heq]
    let φn : C0TailCarrier n →ₐ[ℂ] s.pt.carrier := (s.ι.app n).toAlgHom
    change algebraMap ℂ s.pt.carrier u.fst = φn u
    conv_rhs => rw [hsplit]
    rw [map_add, AlgHom.commutes]
    exact (add_zero _).symm.trans (congrArg _ hvan.symm)
  uniq s m _ := hom_ext fun c => by
    change m.toAlgHom (algebraMap ℂ ScalarAlg.carrier c) = algebraMap ℂ s.pt.carrier c
    exact m.toAlgHom.commutes c

/-- Underlying inclusion `PrefixCarrier n → C00Carrier`. -/
noncomputable def prefixToC00Fun (n : ℕ) (u : PrefixCarrier n) : C00Carrier :=
  ⟨u.fst, Finsupp.onFinset (Finset.range n) u.snd
    (fun k hk => Finset.mem_range.mpr (lt_of_not_ge fun hnk => hk (u.vanish' k hnk)))⟩

lemma prefixToC00Fun_support (n : ℕ) (u : PrefixCarrier n) :
    (prefixToC00Fun n u).snd.support ⊆ Finset.range n := by
  intro k hk
  exact Finset.mem_range.mpr
    (lt_of_not_ge fun hnk => Finsupp.mem_support_iff.mp hk (u.vanish' k hnk))

/-- Canonical inclusion `PrefixAlg n ⟶ C00Alg`. -/
noncomputable def prefixToC00 (n : ℕ) : PrefixAlg n ⟶ C00Alg where
  toAlgHom :=
    ({ toFun := prefixToC00Fun n
       map_one' := C00Carrier.ext rfl (Finsupp.ext fun _ => rfl)
       map_mul' := fun _ _ => C00Carrier.ext rfl (Finsupp.ext fun _ => rfl)
       map_zero' := C00Carrier.ext rfl (Finsupp.ext fun _ => rfl)
       map_add' := fun _ _ => C00Carrier.ext rfl (Finsupp.ext fun _ => rfl)
       commutes' := fun _ => C00Carrier.ext rfl (Finsupp.ext fun _ => rfl) } :
      PrefixCarrier n →ₐ[ℂ] C00Carrier)
  continuous_toFun := by
    let f : PrefixCarrier n →+ C00Carrier :=
      AddMonoidHom.mk' (prefixToC00Fun n)
        (fun _ _ => C00Carrier.ext rfl (Finsupp.ext fun _ => rfl))
    change Continuous (prefixToC00Fun n)
    refine continuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero, C00Carrier.withSeminorms_pFam.tendsto_nhds _ 0]
    intro w ε hε
    let M : ℝ := 1 + ∑ k ∈ Finset.range n, w.1 k
    have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => w.2 k)
    refine Metric.eventually_nhds_iff.mpr ⟨ε / M, div_pos hε hM, fun u hu => ?_⟩
    rw [dist_zero_right, PrefixCarrier.norm_def] at hu
    rw [sub_zero, C00Carrier.pFam_apply,
      C00Carrier.wsum_eq_sum_of_subset w (f u).snd (prefixToC00Fun_support n u)]
    have hwle : ∀ k ∈ Finset.range n, w.1 k ≤ M := fun k hk =>
      (Finset.single_le_sum (fun j _ => w.2 j) hk).trans (by dsimp [M]; linarith)
    have h1 : ‖u.fst‖ ≤ M * ‖u.fst‖ :=
      le_mul_of_one_le_left (norm_nonneg _)
        (by dsimp [M]; linarith [Finset.sum_nonneg (s := Finset.range n) fun k _ => w.2 k])
    have h2 : (∑ k ∈ Finset.range n, w.1 k * ‖u.snd k‖) ≤
        M * ∑ k ∈ Finset.range n, ‖u.snd k‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (hwle k hk) (norm_nonneg _)
    have hbound : ‖(f u).fst‖ + (∑ k ∈ Finset.range n, w.1 k * ‖(f u).snd k‖) ≤
        M * (‖u.fst‖ + ∑ k ∈ Finset.range n, ‖u.snd k‖) := by
      change ‖u.fst‖ + (∑ k ∈ Finset.range n, w.1 k * ‖u.snd k‖) ≤ _
      linarith
    exact lt_of_le_of_lt hbound ((lt_div_iff₀' hM).mp hu)

/-- Cocone presenting `C00Alg` as the colimit of `diagK` in `ArensMichaelAlg`. -/
noncomputable def c00Cocone : Cocone diagK where
  pt := C00Alg
  ι :=
    { app := prefixToC00
      naturality := fun _ _ _ => hom_ext fun _ => C00Carrier.ext rfl (Finsupp.ext fun _ => rfl) }

/-- Algebra map out of `C00Carrier` induced by a cocone `s` on `diagK`. -/
noncomputable def descC00AlgHom (s : Cocone diagK) : C00Carrier →ₐ[ℂ] s.pt.carrier := by
  let d : ℕ → s.pt.carrier := fun k =>
    (s.ι.app (k + 1)).toAlgHom (PrefixCarrier.basisVec k (Nat.lt_succ_self k))
  have hd_compat : ∀ (k n : ℕ) (hk : k < n),
      (s.ι.app n).toAlgHom (PrefixCarrier.basisVec k hk) = d k := fun k n hk =>
    congrArg (fun f : PrefixAlg (k + 1) ⟶ s.pt =>
      f.toAlgHom (PrefixCarrier.basisVec k (Nat.lt_succ_self k))) (s.w (homOfLE hk))
  have hd_mul : ∀ k j : ℕ, d k * d j = 0 := fun k j => by
    let m : ℕ := max (k + 1) (j + 1)
    have hk : k < m := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
    have hj : j < m := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
    let φm : PrefixCarrier m →ₐ[ℂ] s.pt.carrier := (s.ι.app m).toAlgHom
    have hzero : PrefixCarrier.basisVec (n := m) k hk * PrefixCarrier.basisVec j hj = 0 :=
      PrefixCarrier.ext (zero_mul 0) fun _ => by
        change (0 : ℂ) * _ + 0 * _ = 0
        ring
    rw [← hd_compat k m hk, ← hd_compat j m hj]
    change φm (PrefixCarrier.basisVec k hk) * φm (PrefixCarrier.basisVec j hj) = 0
    rw [← map_mul, hzero, map_zero]
  let lin : (ℕ →₀ ℂ) →ₗ[ℂ] s.pt.carrier :=
    { toFun := fun x => x.sum (fun k z => z • d k)
      map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => zero_smul ℂ _)
        (fun _ _ _ => add_smul _ _ _)
      map_smul' := fun c x => by
        change ∑ k ∈ (c • x).support, (c * x k) • d k = c • ∑ k ∈ x.support, x k • d k
        rw [Finset.sum_subset Finsupp.support_smul
          (fun k _ hk => by
            have h0 : c * x k = 0 := Finsupp.notMem_support_iff.mp hk
            rw [h0, zero_smul]),
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_smul c (x k) (d k) }
  have hlin_mul : ∀ x y : ℕ →₀ ℂ, lin x * lin y = 0 := fun x y => by
    change (∑ k ∈ x.support, x k • d k) * (∑ j ∈ y.support, y j • d j) = 0
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hd_mul k j, smul_zero, smul_zero]
  exact
    { toFun := fun u => algebraMap ℂ s.pt.carrier u.fst + lin u.snd
      map_one' := by change algebraMap ℂ s.pt.carrier 1 + lin 0 = 1; simp
      map_zero' := by change algebraMap ℂ s.pt.carrier 0 + lin 0 = 0; simp
      map_add' := fun u v => by
        change algebraMap ℂ s.pt.carrier (u.fst + v.fst) + lin (u.snd + v.snd) = _
        rw [map_add, map_add]
        abel
      map_mul' := fun u v => by
        change algebraMap ℂ s.pt.carrier (u.fst * v.fst) +
          lin (u.fst • v.snd + v.fst • u.snd) =
          (algebraMap ℂ s.pt.carrier u.fst + lin u.snd) *
            (algebraMap ℂ s.pt.carrier v.fst + lin v.snd)
        rw [map_mul, map_add, LinearMap.map_smul, LinearMap.map_smul,
          mul_add, add_mul, add_mul, hlin_mul, add_zero,
          ← Algebra.smul_def u.fst (lin v.snd),
          ← Algebra.commutes v.fst (lin u.snd),
          ← Algebra.smul_def v.fst (lin u.snd)]
        abel
      commutes' := fun c => by
        change algebraMap ℂ s.pt.carrier (c * 1) + lin (c • 0) = algebraMap ℂ s.pt.carrier c
        simp }

lemma descC00AlgHom_apply (s : Cocone diagK) (u : C00Carrier) :
    descC00AlgHom s u = algebraMap ℂ s.pt.carrier u.fst +
      u.snd.sum (fun k z =>
        z • (s.ι.app (k + 1)).toAlgHom (PrefixCarrier.basisVec k (Nat.lt_succ_self k))) := rfl

lemma descC00_fac (s : Cocone diagK) (n : ℕ) (u : PrefixCarrier n) :
    descC00AlgHom s (prefixToC00Fun n u) = (s.ι.app n).toAlgHom u := by
  let d : ℕ → s.pt.carrier := fun k =>
    (s.ι.app (k + 1)).toAlgHom (PrefixCarrier.basisVec k (Nat.lt_succ_self k))
  have hd_compat : ∀ (k : ℕ) (hk : k < n),
      (s.ι.app n).toAlgHom (PrefixCarrier.basisVec k hk) = d k := fun k hk =>
    congrArg (fun f : PrefixAlg (k + 1) ⟶ s.pt =>
      f.toAlgHom (PrefixCarrier.basisVec k (Nat.lt_succ_self k))) (s.w (homOfLE hk))
  rw [descC00AlgHom_apply]
  have hsub : (prefixToC00Fun n u).snd.support ⊆ Finset.range n :=
    prefixToC00Fun_support n u
  have hsum : (prefixToC00Fun n u).snd.sum (fun k z => z • d k) =
      ∑ k ∈ Finset.range n, u.snd k • d k :=
    Finset.sum_subset hsub fun k _ hk => by
      have h0 : u.snd k = 0 := Finsupp.notMem_support_iff.mp hk
      change u.snd k • d k = 0
      rw [h0, zero_smul]
  let φn : PrefixCarrier n →ₐ[ℂ] s.pt.carrier := (s.ι.app n).toAlgHom
  change algebraMap ℂ s.pt.carrier u.fst + (prefixToC00Fun n u).snd.sum (fun k z => z • d k) =
    φn u
  rw [hsum]
  conv_rhs => rw [PrefixCarrier.decomp_attach u]
  rw [map_add, AlgHom.commutes, map_sum]
  congr 1
  rw [← Finset.sum_attach (Finset.range n) (fun k => u.snd k • d k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AlgHom.map_smul_of_tower]
  exact congrArg (u.snd k.1 • ·) (hd_compat k.1 (Finset.mem_range.mp k.2)).symm

/-- `C00Alg` is a colimit of `diagK` in `ArensMichaelAlg`. -/
noncomputable def isColimitC00 : IsColimit c00Cocone where
  desc s :=
    { toAlgHom := descC00AlgHom s
      continuous_toFun := by
        let d : ℕ → s.pt.carrier := fun k =>
          (s.ι.app (k + 1)).toAlgHom (PrefixCarrier.basisVec k (Nat.lt_succ_self k))
        rcases s.pt.isArensMichael with ⟨ι, q, _, hq⟩
        change Continuous (descC00AlgHom s).toAddMonoidHom
        refine continuous_of_continuousAt_zero (descC00AlgHom s).toAddMonoidHom ?_
        rw [ContinuousAt, map_zero, hq.tendsto_nhds _ 0]
        intro i ε hε
        let wi : Weight := ⟨fun k => q i (d k), fun k => apply_nonneg (q i) _⟩
        let C : ℝ := max 1 (q i 1)
        have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
        refine (C00Carrier.mem_nhds_zero_iff _).mpr ⟨wi, ε / C, div_pos hε hC, fun u hu => ?_⟩
        change q i (descC00AlgHom s u - 0) < ε
        rw [sub_zero, descC00AlgHom_apply]
        have h1 : q i (algebraMap ℂ s.pt.carrier u.fst) ≤ C * ‖u.fst‖ := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right 1 (q i 1)) (norm_nonneg _)
        have hqsum : ∀ S : Finset ℕ,
            q i (∑ k ∈ S, u.snd k • d k) ≤ ∑ k ∈ S, q i (u.snd k • d k) := fun S => by
          induction S using Finset.cons_induction with
          | empty => simp
          | cons a S _ ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact (map_add_le_add (q i) _ _).trans (add_le_add le_rfl ih)
        have h2 : q i (∑ k ∈ u.snd.support, u.snd k • d k) ≤ C * C00Carrier.wsum wi u.snd := by
          calc
            q i (∑ k ∈ u.snd.support, u.snd k • d k)
                ≤ ∑ k ∈ u.snd.support, q i (u.snd k • d k) := hqsum u.snd.support
            _ = C00Carrier.wsum wi u.snd := Finset.sum_congr rfl fun k _ => by
                rw [map_smul_eq_mul, mul_comm]
            _ ≤ C * C00Carrier.wsum wi u.snd :=
                le_mul_of_one_le_left (C00Carrier.wsum_nonneg wi u.snd) (le_max_left _ _)
        have htot : q i (algebraMap ℂ s.pt.carrier u.fst + ∑ k ∈ u.snd.support, u.snd k • d k) ≤
            C * C00Carrier.pFam wi u := by
          refine (map_add_le_add (q i) _ _).trans ?_
          rw [C00Carrier.pFam_apply, mul_add]
          exact add_le_add h1 h2
        exact lt_of_le_of_lt htot ((lt_div_iff₀' hC).mp hu) }
  fac s n := hom_ext (descC00_fac s n)
  uniq s m hm := hom_ext fun u => by
    let N : ℕ := u.snd.support.sup id + 1
    let uPre : PrefixCarrier N :=
      ⟨u.fst, fun k => u.snd k, fun k hk => by
        refine Finsupp.notMem_support_iff.mp fun hmem => ?_
        have hle : k ≤ u.snd.support.sup id := Finset.le_sup (f := id) hmem
        omega⟩
    have heq : prefixToC00Fun N uPre = u := C00Carrier.ext rfl (Finsupp.ext fun _ => rfl)
    have h1 := congrArg (fun f : PrefixAlg N ⟶ s.pt => f.toAlgHom uPre) (hm N)
    change m.toAlgHom u = descC00AlgHom s u
    rw [← heq]
    exact h1.trans (descC00_fac s N uPre).symm

/-- The canonical continuous algebra inclusion `C00Alg ⟶ L1Alg`. -/
noncomputable def c00ToL1 : C00Alg ⟶ L1Alg :=
  isColimitC00.desc { pt := L1Alg, ι := natIota }

lemma c00ToL1_coord (u : C00Carrier) (k : ℕ) :
    (c00ToL1.toAlgHom u).snd k = u.snd k := by
  let N : ℕ := max (k + 1) (u.snd.support.sup id + 1)
  let uPre : PrefixCarrier N :=
    ⟨u.fst, fun j => u.snd j, fun j hj => by
      refine Finsupp.notMem_support_iff.mp fun hmem => ?_
      have hle : j ≤ u.snd.support.sup id := Finset.le_sup (f := id) hmem
      have hN : u.snd.support.sup id + 1 ≤ N := le_max_right _ _
      omega⟩
  have heq : prefixToC00Fun N uPre = u := C00Carrier.ext rfl (Finsupp.ext fun _ => rfl)
  have hfac := congrArg (fun f : PrefixAlg N ⟶ L1Alg => (f.toAlgHom uPre).snd k)
    (isColimitC00.fac { pt := L1Alg, ι := natIota } N)
  rw [← heq]
  exact hfac

/-! ## Failure of exactness of small filtrant inductive limits in `ArensMichaelAlg` -/

/-- Small filtrant inductive limits in `ArensMichaelAlg` are NOT exact. -/
theorem not_hasExactFilteredColimits (hColim : HasColimitsOfSize.{0, 0} ArensMichaelAlg) :
    ¬ @HasExactFilteredColimits ArensMichaelAlg _ hColim := by
  intro hExact
  have hPres : PreservesFiniteLimits (colim (J := ℕ) (C := ArensMichaelAlg)) := hExact ℕ
  let F : (ℕ ⥤ ArensMichaelAlg) ⥤ ArensMichaelAlg := colim (J := ℕ) (C := ArensMichaelAlg)
  have hPresPair : PreservesLimitsOfShape WalkingParallelPair F :=
    hPres.preservesFiniteLimits WalkingParallelPair
  have hLimCone : IsLimit (F.mapCone (Fork.ofι natIota natIota_condition)) :=
    isLimitOfPreserves F isLimitIotaFork
  let isoK : F.obj diagK ≅ C00Alg :=
    (colimit.isColimit diagK).coconePointUniqueUpToIso isColimitC00
  let isoG : F.obj diagG ≅ L1Alg :=
    (colimit.isColimit diagG).coconePointUniqueUpToIso isColimitL1
  let isoH : F.obj diagH ≅ ScalarAlg :=
    (colimit.isColimit diagH).coconePointUniqueUpToIso isColimitScalar
  have hAlphaEqBeta : F.map natAlpha = F.map natBeta := by
    rw [← cancel_mono isoH.hom]
    refine colimit.hom_ext fun n => ?_
    have hA : colimit.ι diagG n ≫ F.map natAlpha ≫ isoH.hom =
        natAlpha.app n ≫ scalarCocone.ι.app n := by
      have h3 : colimit.ι diagG n ≫ F.map natAlpha = natAlpha.app n ≫ colimit.ι diagH n :=
        ι_colimMap natAlpha n
      rw [← Category.assoc, h3, Category.assoc]
      exact congrArg (natAlpha.app n ≫ ·)
        ((colimit.isColimit diagH).comp_coconePointUniqueUpToIso_hom isColimitScalar n)
    have hB : colimit.ι diagG n ≫ F.map natBeta ≫ isoH.hom =
        natBeta.app n ≫ scalarCocone.ι.app n := by
      have h3 : colimit.ι diagG n ≫ F.map natBeta = natBeta.app n ≫ colimit.ι diagH n :=
        ι_colimMap natBeta n
      rw [← Category.assoc, h3, Category.assoc]
      exact congrArg (natBeta.app n ≫ ·)
        ((colimit.isColimit diagH).comp_coconePointUniqueUpToIso_hom isColimitScalar n)
    rw [hA, hB]
    exact hom_ext fun _ => rfl
  let testFork : Fork (F.map natAlpha) (F.map natBeta) :=
    Fork.ofι isoG.inv (congrArg (isoG.inv ≫ ·) hAlphaEqBeta)
  let testCone : Cone (parallelPair natAlpha natBeta ⋙ F) :=
    (Cone.postcompose (diagramIsoParallelPair _).inv).obj testFork
  let lift : L1Alg ⟶ F.obj diagK := hLimCone.lift testCone
  have hlift : lift ≫ F.map natIota = isoG.inv := by
    have h0 := hLimCone.fac testCone WalkingParallelPair.zero
    have h1 : (testCone.π.app WalkingParallelPair.zero) = isoG.inv := Category.comp_id _
    exact h0.trans h1
  let sec : L1Alg ⟶ C00Alg := lift ≫ isoK.hom
  have hinc : isoK.inv ≫ F.map natIota ≫ isoG.hom = c00ToL1 := by
    refine isColimitC00.hom_ext fun n => ?_
    have h1 : c00Cocone.ι.app n ≫ isoK.inv = colimit.ι diagK n :=
      (colimit.isColimit diagK).comp_coconePointUniqueUpToIso_inv isColimitC00 n
    have h2 : colimit.ι diagG n ≫ isoG.hom = l1Cocone.ι.app n :=
      (colimit.isColimit diagG).comp_coconePointUniqueUpToIso_hom isColimitL1 n
    have h3 : colimit.ι diagK n ≫ F.map natIota = natIota.app n ≫ colimit.ι diagG n :=
      ι_colimMap natIota n
    have hstep1 : c00Cocone.ι.app n ≫ isoK.inv ≫ F.map natIota ≫ isoG.hom =
        (colimit.ι diagK n ≫ F.map natIota) ≫ isoG.hom :=
      congrArg (fun g => (g ≫ F.map natIota) ≫ isoG.hom) h1
    have hstep2 : (colimit.ι diagK n ≫ F.map natIota) ≫ isoG.hom =
        natIota.app n ≫ (colimit.ι diagG n ≫ isoG.hom) :=
      congrArg (· ≫ isoG.hom) h3
    have hstep3 : natIota.app n ≫ (colimit.ι diagG n ≫ isoG.hom) = natIota.app n :=
      congrArg (natIota.app n ≫ ·) h2
    exact hstep1.trans (hstep2.trans (hstep3.trans
      (isColimitC00.fac { pt := L1Alg, ι := natIota } n).symm))
  have hret : sec ≫ c00ToL1 = 𝟙 L1Alg := by
    calc
      sec ≫ c00ToL1
          = lift ≫ isoK.hom ≫ isoK.inv ≫ F.map natIota ≫ isoG.hom := by
            rw [hinc]; simp only [sec, Category.assoc]
      _ = (lift ≫ F.map natIota) ≫ isoG.hom := by
            rw [Iso.hom_inv_id_assoc, Category.assoc]
      _ = 𝟙 L1Alg := by
            rw [hlift, Iso.inv_hom_id]
  have hgeom_sum : Summable (fun k : ℕ => ‖((2⁻¹ : ℂ) ^ k)‖) := by
    have h : (fun k : ℕ => ‖((2⁻¹ : ℂ) ^ k)‖) = fun k : ℕ => ((2⁻¹ : ℝ) ^ k) := by
      funext k
      rw [norm_pow, norm_inv, Complex.norm_ofNat]
    rw [h]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let geom : L1Carrier := ⟨0, fun k => (2⁻¹ : ℂ) ^ k, hgeom_sum⟩
  let img : C00Carrier := sec.toAlgHom geom
  let kBad : ℕ := img.snd.support.sup id + 1
  have hcoord : img.snd kBad = (2⁻¹ : ℂ) ^ kBad := by
    rw [← c00ToL1_coord img kBad]
    exact congrArg (fun f : L1Alg ⟶ L1Alg => (f.toAlgHom geom).snd kBad) hret
  have hne : img.snd kBad ≠ 0 := by
    rw [hcoord]
    exact pow_ne_zero kBad (inv_ne_zero two_ne_zero)
  have hle : kBad ≤ img.snd.support.sup id :=
    Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
  omega

end Mo75007Proof

/-- Disproof of MathOverflow 75007: the category of Arens-Michael algebras fails Property 2
(exactness of small filtrant inductive limits), so it does not satisfy the three Kashiwara-Schapira
sheafification properties. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75007.main) :=
  fun ⟨_, hColim, hExact, _⟩ => Mo75007Proof.not_hasExactFilteredColimits hColim hExact
