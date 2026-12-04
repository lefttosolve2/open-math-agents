import OMAStatements.S_mo_498377

namespace Mo498377Branches

private def initialSegment (b : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => b i.val)

private theorem prefix_length (b : ℕ → Bool) (n : ℕ) :
    (initialSegment b n).length = n := by
  simp [initialSegment]

private def code (b : ℕ → Bool) (n : ℕ) : ℕ :=
  Encodable.encode (initialSegment b n)

private theorem prefix_eq_of_code_eq {b c : ℕ → Bool} {n m : ℕ}
    (h : code b n = code c m) : initialSegment b n = initialSegment c m :=
  Encodable.encode_injective h

private theorem length_eq_of_code_eq {b c : ℕ → Bool} {n m : ℕ}
    (h : code b n = code c m) : n = m := by
  simpa only [prefix_length] using congrArg List.length (prefix_eq_of_code_eq h)

/-- Codes of the finite initial segments of an infinite binary sequence. -/
def branch (b : ℕ → Bool) : Set ℕ :=
  Set.range (code b)

theorem branch_infinite (b : ℕ → Bool) : (branch b).Infinite := by
  exact Set.infinite_range_of_injective (fun _ _ h => length_eq_of_code_eq h)

private theorem values_eq_of_code_eq {b c : ℕ → Bool} {n k : ℕ}
    (h : code b n = code c n) (hk : k < n) : b k = c k := by
  have hp := prefix_eq_of_code_eq h
  have hb : k < (initialSegment b n).length := by simpa only [prefix_length] using hk
  have hc : k < (initialSegment c n).length := by simpa only [prefix_length] using hk
  have hget := congrArg (fun xs : List Bool => xs[k]?) hp
  change (initialSegment b n)[k]? = (initialSegment c n)[k]? at hget
  rw [List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hc] at hget
  simpa [initialSegment] using Option.some.inj hget

theorem branch_inter_finite {b c : ℕ → Bool} (h : b ≠ c) :
    (branch b ∩ branch c).Finite := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, b k ≠ c k :=
    not_forall.mp (fun hn => h (funext hn))
  refine (Set.finite_range (fun i : Fin (k + 1) => code b i.val)).subset ?_
  rintro z ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  have heq : m = n := length_eq_of_code_eq hm
  subst m
  have hnk : n ≤ k := le_of_not_gt (fun hkn => hk (values_eq_of_code_eq hm.symm hkn))
  exact ⟨⟨n, Nat.lt_succ_of_le hnk⟩, rfl⟩

end Mo498377Branches

open Filter Set
open scoped BigOperators Topology Classical
open BoundedContinuousFunction

namespace Mo498377Phillips

abbrev BS := ℕ →ᵇ ℝ

noncomputable def chi (s : Set ℕ) : BS := by
  classical
  apply BoundedContinuousFunction.mkOfDiscrete (fun n => if n ∈ s then 1 else 0) 1
  intro m n
  split_ifs <;> norm_num [Real.dist_eq]

@[simp] theorem chi_apply (s : Set ℕ) (n : ℕ) :
    chi s n = (if n ∈ s then 1 else 0) := by
  classical
  simp [chi]

private theorem sum_eval {ι : Type*} (F : Finset ι) (g : ι → BS) (i : ℕ) :
    (∑ b ∈ F, g b) i = ∑ b ∈ F, g b i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert b F h ih => simp [Finset.sum_insert, h]

private theorem norm_disjoint_sum {ι : Type*} (F : Finset ι)
    (A : ι → Set ℕ) (c : ι → ℝ) (hc : ∀ b, |c b| ≤ 1)
    (hA : ∀ b ∈ F, ∀ d ∈ F, b ≠ d → Disjoint (A b) (A d)) :
    ‖∑ b ∈ F, c b • chi (A b)‖ ≤ 1 := by
  classical
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro i
  rw [sum_eval]
  by_cases h : ∃ b ∈ F, i ∈ A b
  · obtain ⟨b, hb, hi⟩ := h
    rw [Finset.sum_eq_single b]
    · simpa [chi_apply, hi, Real.norm_eq_abs] using hc b
    · intro d hd hdb
      have hn : i ∉ A d := fun hid =>
        (Set.disjoint_left.mp (hA d hd b hb hdb)) hid hi
      simp [chi_apply, hn]
    · intro hn
      exact (hn hb).elim
  · have hzero : ∀ b ∈ F, (c b • chi (A b)) i = 0 := by
      intro b hb
      have hn : i ∉ A b := fun hi => h ⟨b, hb, hi⟩
      simp [chi_apply, hn]
    rw [Finset.sum_eq_zero hzero]
    simp

private theorem sum_abs_bound {ι : Type*} (A : ι → Set ℕ)
    (hA : ∀ b d, b ≠ d → (A b ∩ A d).Finite)
    (W : Set ℕ) (hsub : ∀ b, A b ⊆ W)
    (Q : BS →L[ℝ] BS)
    (hQ : ∀ f : BS, (Function.support f).Finite → Function.support f ⊆ W → Q f = 0)
    (F : Finset ι) (i : ℕ) :
    ∑ b ∈ F, |Q (chi (A b)) i| ≤ ‖Q‖ := by
  classical
  let O (b : ι) : Set ℕ := ⋃ d ∈ (↑(F.erase b) : Set ι), A b ∩ A d
  let D (b : ι) : Set ℕ := A b \ O b
  have hf (b : ι) : (O b).Finite := by
    apply (F.erase b).finite_toSet.biUnion
    intro d hd
    exact hA b d (Ne.symm (Finset.mem_erase.mp hd).1)
  have hdj : ∀ b ∈ F, ∀ d ∈ F, b ≠ d → Disjoint (D b) (D d) := by
    intro b hb d hd hbd
    apply Set.disjoint_left.mpr
    intro i hi hj
    apply hi.2
    exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨Ne.symm hbd, hd⟩, ⟨hi.1, hj.1⟩⟩⟩
  have hχ (b : ι) : Q (chi (D b)) = Q (chi (A b)) := by
    have hs : (Function.support (chi (D b) - chi (A b))).Finite := by
      apply (hf b).subset
      intro n hn
      by_contra hout
      apply hn
      change (chi (D b)) n - (chi (A b)) n = 0
      simp [D, hout]
    have hws : Function.support (chi (D b) - chi (A b)) ⊆ W := by
      intro n hn
      apply hsub b
      by_contra hout
      apply hn
      change (chi (D b)) n - (chi (A b)) n = 0
      simp [D, hout]
    have hz := hQ _ hs hws
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  let c (b : ι) : ℝ := if 0 ≤ Q (chi (A b)) i then 1 else -1
  have hc (b : ι) : |c b| ≤ 1 := by
    simp only [c]
    split_ifs <;> norm_num
  let x : BS := ∑ b ∈ F, c b • chi (D b)
  have hx : ‖x‖ ≤ 1 := norm_disjoint_sum F D c hc hdj
  have hxi : Q x i = ∑ b ∈ F, |Q (chi (A b)) i| := by
    dsimp only [x]
    rw [map_sum, sum_eval]
    apply Finset.sum_congr rfl
    intro b _
    rw [map_smul, hχ]
    change c b * Q (chi (A b)) i = _
    simp only [c]
    split_ifs with hb
    · simp [abs_of_nonneg hb]
    · simp [abs_of_neg (lt_of_not_ge hb)]
  calc
    _ = Q x i := hxi.symm
    _ ≤ ‖Q x i‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖Q x‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
    _ ≤ ‖Q‖ * ‖x‖ := Q.le_opNorm x
    _ ≤ ‖Q‖ := by simpa using mul_le_mul_of_nonneg_left hx (norm_nonneg Q)

/-- The diagonal characteristic functions of an uncountable almost-disjoint
family obstruct a bounded extension of the identity from null sequences. -/
theorem noProjection {ι : Type*} [Uncountable ι] (A : ι → Set ℕ)
    (hInf : ∀ b, (A b).Infinite)
    (hA : ∀ b d, b ≠ d → (A b ∩ A d).Finite)
    (W : Set ℕ) (hsub : ∀ b, A b ⊆ W)
    (P : BS →L[ℝ] BS)
    (hP : ∀ f : BS, (Function.support f).Finite → Function.support f ⊆ W → P f = f)
    (h₀ : ∀ f : BS, Tendsto (P f) atTop (𝓝 0)) : False := by
  classical
  let Q : BS →L[ℝ] BS := ContinuousLinearMap.id ℝ BS - P
  have hQ (f : BS) (hf : (Function.support f).Finite)
      (hfw : Function.support f ⊆ W) : Q f = 0 := by
    change f - P f = 0
    rw [hP f hf hfw, sub_self]
  let bad (i n : ℕ) : Set ι := {b | 1 ≤ (n : ℝ) * |Q (chi (A b)) i|}
  have hfin (i n : ℕ) : (bad i n).Finite := by
    by_contra h
    obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) * ‖Q‖)
    obtain ⟨F, hF, hcard⟩ := (show (bad i n).Infinite from h).exists_subset_card_eq N
    have h1 : (F.card : ℝ) ≤ ∑ b ∈ F, (n : ℝ) * |Q (chi (A b)) i| := by
      simpa using (Finset.sum_le_sum fun b hb => hF hb :
        (∑ _b ∈ F, (1 : ℝ)) ≤ ∑ b ∈ F, (n : ℝ) * |Q (chi (A b)) i|)
    rw [← Finset.mul_sum, hcard] at h1
    exact (not_lt_of_ge (h1.trans (mul_le_mul_of_nonneg_left
      (sum_abs_bound A hA W hsub Q hQ F i) (Nat.cast_nonneg n)))) hN
  have hcover : (⋃ i : ℕ, ⋃ n : ℕ, bad i n).Countable :=
    Set.countable_iUnion fun i => Set.countable_iUnion fun n => (hfin i n).countable
  have hnot : (⋃ i : ℕ, ⋃ n : ℕ, bad i n) ≠ (Set.univ : Set ι) := by
    intro h
    exact Set.not_countable_univ (h ▸ hcover)
  have hb : ∃ b : ι, b ∉ ⋃ i : ℕ, ⋃ n : ℕ, bad i n := by
    by_contra! h
    apply hnot
    ext b
    simp [h b]
  obtain ⟨b, hb⟩ := hb
  have hzero : Q (chi (A b)) = 0 := by
    ext i
    change Q (chi (A b)) i = 0
    by_contra hne
    have hpos : 0 < |Q (chi (A b)) i| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |Q (chi (A b)) i|)
    have hbn : b ∈ bad i n := ((div_lt_iff₀ hpos).mp hn).le
    exact hb (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, hbn⟩⟩)
  change chi (A b) - P (chi (A b)) = 0 at hzero
  rw [sub_eq_zero] at hzero
  have hlim : Tendsto (chi (A b)) atTop (𝓝 0) := hzero.symm ▸ h₀ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  apply hInf b
  apply (Set.finite_Iio N).subset
  intro i hi
  by_contra hlt
  specialize hN i (le_of_not_gt hlt)
  simp [chi_apply, hi] at hN

end Mo498377Phillips

open Filter Set
open scoped Topology

namespace Mo498377Phillips

abbrev BSOver (𝕜 : Type*) [RCLike 𝕜] := ℕ →ᵇ 𝕜

private noncomputable def postcompose {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E →L[ℝ] F) :
    (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp u u.lipschitz
      map_add' := fun f g => by
        ext n
        simp
      map_smul' := fun r f => by
        ext n
        simp }
    ‖u‖ (fun f => by
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro n
      change ‖u (f n)‖ ≤ ‖u‖ * ‖f‖
      exact (u.le_opNorm (f n)).trans
        (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm n) (norm_nonneg u)))

private theorem postcompose_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E →L[ℝ] F)
    (f : ℕ →ᵇ E) (n : ℕ) : postcompose u f n = u (f n) :=
  rfl

/-- The same obstruction for scalar fields of real or complex type, obtained
by extending a real sequence into that field and taking the real part. -/
theorem noProjectionRCLike {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Uncountable ι]
    (A : ι → Set ℕ) (hInf : ∀ b, (A b).Infinite)
    (hA : ∀ b d, b ≠ d → (A b ∩ A d).Finite)
    (W : Set ℕ) (hsub : ∀ b, A b ⊆ W)
    (P : BSOver 𝕜 →L[𝕜] BSOver 𝕜)
    (hP : ∀ f : BSOver 𝕜, (Function.support f).Finite → Function.support f ⊆ W → P f = f)
    (h₀ : ∀ f : BSOver 𝕜, Tendsto (P f) atTop (𝓝 0)) : False := by
  let ofR : BS →L[ℝ] BSOver 𝕜 := postcompose RCLike.ofRealCLM
  let toR : BSOver 𝕜 →L[ℝ] BS := postcompose RCLike.reCLM
  let P' := toR.comp ((P.restrictScalars ℝ).comp ofR)
  have hf_support (f : BS) : Function.support (ofR f) = Function.support f := by
    ext n
    simp [ofR, Function.mem_support, postcompose_apply]
  apply noProjection A hInf hA W hsub P'
  · intro f hf hfw
    have hfix := hP (ofR f) (by rwa [hf_support]) (by rwa [hf_support])
    change toR (P (ofR f)) = f
    rw [hfix]
    ext n
    simp [ofR, toR, postcompose_apply]
  · intro f
    have hlim := (RCLike.continuous_re (K := 𝕜)).continuousAt.tendsto.comp (h₀ (ofR f))
    change Tendsto (fun n => RCLike.re (P (ofR f) n)) atTop (𝓝 0)
    simpa [Function.comp_def] using hlim

end Mo498377Phillips

open scoped ZeroAtInfty Cardinal Topology
open Filter Set Cardinal

noncomputable section

namespace Mo498377UpperRCLike

abbrev Seq (𝕜 : Type) [TopologicalSpace 𝕜] [Zero 𝕜] := C₀(ℕ, 𝕜)
abbrev Space (𝕜 : Type) [TopologicalSpace 𝕜] [Zero 𝕜] := Seq 𝕜 × Seq 𝕜

variable {𝕜 : Type} [RCLike 𝕜]

def unit (k : ℕ) : (Seq 𝕜) where
  toFun n := if n = k then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    simp [show n ≠ k by omega]

@[simp] theorem unit_apply (k n : ℕ) : unit (𝕜 := 𝕜) k n = if n = k then 1 else 0 := rfl

def truncate (x : (Seq 𝕜)) (N : ℕ) : (Seq 𝕜) := ∑ n ∈ Finset.range N, (x n) • unit n

theorem truncate_apply (x : (Seq 𝕜)) (N n : ℕ) :
    truncate x N n = if n < N then x n else 0 := by
  let ev : (Seq 𝕜) →+ 𝕜 := ⟨⟨fun f => f n, rfl⟩, fun _ _ => rfl⟩
  change ev (∑ k ∈ Finset.range N, (x k) • unit k) = _
  rw [map_sum]
  change (∑ k ∈ Finset.range N, (x k) * (if n = k then 1 else 0)) = _
  simp [mul_ite, Finset.sum_ite_eq]

theorem truncate_tendsto (x : (Seq 𝕜)) : Tendsto (truncate x) atTop (𝓝 x) := by
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  obtain ⟨M,hM⟩ := hx (ε/2) (by linarith)
  refine ⟨M, fun N hN => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (b := ε / 2) ?_ (by linarith)
  change ‖(truncate x N - x).toBCF‖ ≤ ε / 2
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro n
  change ‖truncate x N n - x n‖ ≤ ε / 2
  rw [truncate_apply]
  by_cases hn : n < N
  · simp [hn]
    positivity
  · simpa [hn, dist_eq_norm] using (hM n (hN.trans (Nat.le_of_not_gt hn))).le

def vectors (i : Bool × ℕ) : (Space 𝕜) :=
  if i.1 then (unit i.2, 0) else (0, unit i.2)

theorem map_ext {Y : Type} [TopologicalSpace Y] [T2Space Y] [AddCommMonoid Y] [Module 𝕜 Y]
    {F G : (Space 𝕜) →L[𝕜] Y} (h : ∀ i, F (vectors i) = G (vectors i)) : F = G := by
  apply ContinuousLinearMap.ext
  intro x
  have hh (N : ℕ) :
      F (truncate x.1 N, truncate x.2 N) = G (truncate x.1 N, truncate x.2 N) := by
    have hf (a b : (Seq 𝕜)) : (a,b) = (a,0) + (0,b) := by simp
    have h₁ (A : (Space 𝕜) →L[𝕜] Y) :
        A (truncate x.1 N, 0) = ∑ n ∈ Finset.range N, x.1 n • A (vectors (true,n)) := by
      let a := A.comp (ContinuousLinearMap.inl 𝕜 (Seq 𝕜) (Seq 𝕜))
      change a (truncate x.1 N) = _
      rw [truncate, map_sum]
      simp [a, vectors]
    have h₂ (A : (Space 𝕜) →L[𝕜] Y) :
        A (0, truncate x.2 N) = ∑ n ∈ Finset.range N, x.2 n • A (vectors (false,n)) := by
      let a := A.comp (ContinuousLinearMap.inr 𝕜 (Seq 𝕜) (Seq 𝕜))
      change a (truncate x.2 N) = _
      rw [truncate, map_sum]
      simp [a, vectors]
    rw [hf (truncate x.1 N) (truncate x.2 N)]
    simp only [map_add, h₁, h₂, h]
  have ht : Tendsto (fun N => (truncate x.1 N, truncate x.2 N)) atTop (𝓝 x) :=
    (truncate_tendsto x.1).prodMk_nhds (truncate_tendsto x.2)
  exact tendsto_nhds_unique_of_eventuallyEq
    ((F.continuous.tendsto x).comp ht)
    ((G.continuous.tendsto x).comp ht) (Eventually.of_forall hh)

private theorem cardinal_index : #(Bool × ℕ) = ℵ₀ := by
  apply le_antisymm (mk_le_aleph0_iff.mpr inferInstance)
  have hi : Function.Injective (fun n : ℕ => (false,n)) := fun _ _ e => congrArg Prod.snd e
  simpa only [mk_nat] using mk_le_of_injective hi

private theorem card_arrow_le_continuum {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [AddCommMonoid Y] [Module 𝕜 Y] (h : #Y ≤ 𝔠) :
    #((Space 𝕜) →L[𝕜] Y) ≤ 𝔠 := by
  have hi : Function.Injective (fun (F : (Space 𝕜) →L[𝕜] Y) i => F (vectors i)) :=
    fun _ _ e => map_ext (fun i => congrFun e i)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow, lift_id, lift_id, cardinal_index, ← continuum_power_aleph0]
  exact power_le_power_right h

theorem upper_bound : #((Space 𝕜) →L[𝕜] ((Space 𝕜) →L[𝕜] (Space 𝕜))) ≤ 𝔠 := by
  suffices h : #(Space 𝕜) ≤ 𝔠 from card_arrow_le_continuum (card_arrow_le_continuum h)
  let f (x : (Space 𝕜)) (i : Bool × ℕ) : 𝕜 := if i.1 then x.1 i.2 else x.2 i.2
  have hi : Function.Injective f := by
    intro a b h
    apply Prod.ext
    · apply ZeroAtInftyContinuousMap.ext
      intro n
      simpa [f] using congrFun h (true,n)
    · apply ZeroAtInftyContinuousMap.ext
      intro n
      simpa [f] using congrFun h (false,n)
  have h𝕜 : #𝕜 ≤ 𝔠 := by
    have hi𝕜 : Function.Injective (fun z : 𝕜 => (RCLike.re z, RCLike.im z)) :=
      fun _ _ h => RCLike.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact (mk_le_of_injective hi𝕜).trans (by simp [mk_prod, mk_real, continuum_mul_self])
  apply (mk_le_of_injective hi).trans
  rw [mk_arrow, lift_id, lift_id, cardinal_index, ← continuum_power_aleph0]
  exact power_le_power_right h𝕜

end Mo498377UpperRCLike

open Filter
open scoped Topology ZeroAtInfty Cardinal Classical

namespace OMA.S_mo_498377

noncomputable section

private abbrev BS (𝕜 : Type) [RCLike 𝕜] := BoundedContinuousFunction ℕ 𝕜

variable {𝕜 : Type} [RCLike 𝕜]

private def null (f : ℕ → 𝕜) (h : Tendsto f atTop (𝓝 0)) : (CNull 𝕜) where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using h

private theorem null_atTop (x : (CNull 𝕜)) : Tendsto x atTop (𝓝 0) := by
  simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x

private theorem null_norm_at (x : (CNull 𝕜)) (i : ℕ) : ‖x i‖ ≤ ‖x‖ :=
  x.toBCF.norm_coe_le_norm i

private theorem null_norm_le (x : (CNull 𝕜)) (r : ℝ) :
    ‖x‖ ≤ r ↔ ∀ i, ‖x i‖ ≤ r :=
  BoundedContinuousFunction.norm_le_of_nonempty (f := x.toBCF)

private def unit (i : ℕ) : (CNull 𝕜) :=
  null (fun j => if j = i then 1 else 0) <| by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with j hj
    simp [ne_of_gt hj]

@[simp] private theorem unit_val (i j : ℕ) : unit (𝕜 := 𝕜) i j = (if j = i then 1 else 0) := rfl

@[simp] private theorem unit_norm (i : ℕ) : ‖unit (𝕜 := 𝕜) i‖ = 1 := by
  apply le_antisymm
  · apply (null_norm_le _ _).2
    intro j
    by_cases h : j = i <;> simp [h]
  · simpa using null_norm_at (unit (𝕜 := 𝕜) i) i

private def bounded (f : ℕ → 𝕜) (r : ℝ) (h : ∀ i, ‖f i‖ ≤ r) : (BS 𝕜) :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f r h

private def keepB (D : Set ℕ) : (BS 𝕜) →L[𝕜] (BS 𝕜) := by
  classical
  let fun' (f : (BS 𝕜)) : (BS 𝕜) :=
    bounded (fun i => if i ∈ D then f i else 0) ‖f‖ <| fun i => by
      by_cases hi : i ∈ D
      · simpa only [if_pos hi] using f.norm_coe_le_norm i
      · simpa only [if_neg hi, norm_zero] using norm_nonneg f
  exact LinearMap.mkContinuous
    { toFun := fun'
      map_add' := by intro f g; apply BoundedContinuousFunction.ext; intro i; change (if i ∈ D then f i + g i else 0) = _; by_cases hi : i ∈ D <;> simp [fun', bounded, hi]
      map_smul' := by intro c f; apply BoundedContinuousFunction.ext; intro i; change (if i ∈ D then c * f i else 0) = _; by_cases hi : i ∈ D <;> simp [fun', bounded, hi] }
    1 (fun f => by
      rw [one_mul]
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro i
      change ‖if i ∈ D then f i else 0‖ ≤ ‖f‖
      by_cases hi : i ∈ D
      · simpa only [if_pos hi] using f.norm_coe_le_norm i
      · simpa only [if_neg hi, norm_zero] using norm_nonneg f)

@[simp] private theorem keepB_val (D : Set ℕ) (f : (BS 𝕜)) (i : ℕ) :
    keepB D f i = (if i ∈ D then f i else 0) := by classical exact rfl

private def keep (D : Set ℕ) : (CNull 𝕜) →L[𝕜] (CNull 𝕜) := by
  classical
  let fun' (f : (CNull 𝕜)) : (CNull 𝕜) := null (keepB D f.toBCF) <| by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (null_atTop f) ε hε] with i hi
    by_cases h : i ∈ D
    · rw [keepB_val, if_pos h]
      exact hi
    · simpa only [keepB_val, if_neg h, dist_self] using hε
  exact LinearMap.mkContinuous
    { toFun := fun'
      map_add' := by intro f g; apply ZeroAtInftyContinuousMap.ext; intro i; change (if i ∈ D then f i + g i else 0) = _; by_cases hi : i ∈ D <;> simp [fun', null, hi, keepB_val]
      map_smul' := by intro c f; apply ZeroAtInftyContinuousMap.ext; intro i; change (if i ∈ D then c * f i else 0) = _; by_cases hi : i ∈ D <;> simp [fun', null, hi, keepB_val] }
    1 (fun f => by
      rw [one_mul]
      apply (null_norm_le _ _).2
      intro i
      change ‖if i ∈ D then f i else 0‖ ≤ ‖f‖
      by_cases hi : i ∈ D
      · simpa only [if_pos hi] using null_norm_at f i
      · simpa only [if_neg hi, norm_zero] using norm_nonneg f)

@[simp] private theorem keep_val (D : Set ℕ) (f : (CNull 𝕜)) (i : ℕ) :
    keep D f i = (if i ∈ D then f i else 0) := by classical exact rfl

private theorem norm_keep (D : Set ℕ) (f : (CNull 𝕜)) : ‖keep D f‖ ≤ ‖f‖ := by
  apply (null_norm_le _ _).2
  intro i
  classical
  by_cases hi : i ∈ D
  · simpa only [keep_val, if_pos hi] using null_norm_at f i
  · simpa only [keep_val, if_neg hi, norm_zero] using norm_nonneg f

private def diag (a : (BS 𝕜)) : (CNull 𝕜) →L[𝕜] (CNull 𝕜) := by
  let fun' (x : (CNull 𝕜)) : (CNull 𝕜) := null (fun i => a i * x i) <| by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < ‖a‖ + 1 := by positivity
    filter_upwards [Metric.tendsto_nhds.mp (null_atTop x) (ε / (‖a‖ + 1)) (div_pos hε hpos)] with i hi
    rw [dist_zero_right] at hi ⊢
    rw [norm_mul]
    have ha : ‖a i‖ ≤ ‖a‖ + 1 := (a.norm_coe_le_norm i).trans (by linarith)
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ hpos).mp hi)
  exact LinearMap.mkContinuous
    { toFun := fun'
      map_add' := by intro f g; apply ZeroAtInftyContinuousMap.ext; intro i; change a i * (f i + g i) = a i * f i + a i * g i; ring
      map_smul' := by intro c f; apply ZeroAtInftyContinuousMap.ext; intro i; change a i * (c * f i) = c * (a i * f i); ring }
    ‖a‖ (fun x => by
      apply (null_norm_le _ _).2
      intro i
      change ‖a i * x i‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (a.norm_coe_le_norm i) (null_norm_at x i) (norm_nonneg _) (norm_nonneg _))

@[simp] private theorem diag_val (a : (BS 𝕜)) (x : (CNull 𝕜)) (i : ℕ) :
    diag a x i = a i * x i := rfl

private theorem diag_norm (a : (BS 𝕜)) : ‖diag a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (null_norm_le _ _).2
  intro i
  rw [diag_val, norm_mul]
  exact mul_le_mul (a.norm_coe_le_norm i) (null_norm_at x i) (norm_nonneg _) (norm_nonneg _)

private def embedBCF : (CNull 𝕜) →L[𝕜] (BS 𝕜) :=
  LinearMap.mkContinuous
    { toFun := ZeroAtInftyContinuousMap.toBCF
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      change ‖x.toBCF‖ ≤ 1 * ‖x‖
      simp)

@[simp] private theorem embedBCF_val (x : (CNull 𝕜)) (i : ℕ) : embedBCF x i = x i := rfl

private def evaluation (i : ℕ) : (CNull 𝕜) →L[𝕜] 𝕜 :=
  (BoundedContinuousFunction.evalCLM 𝕜 i).comp embedBCF

@[simp] private theorem evaluation_val (i : ℕ) (x : (CNull 𝕜)) : evaluation i x = x i := rfl

private def diagonal (a : (BS 𝕜)) : (Operators 𝕜) :=
  (0 : (Seq 𝕜) →L[𝕜] (CNull 𝕜)).prod ((diag a).comp (ContinuousLinearMap.snd 𝕜 (CNull 𝕜) (CNull 𝕜)))

@[simp] private theorem diagonal_val (a : (BS 𝕜)) (w : (Seq 𝕜)) :
    diagonal a w = (0, diag a w.2) := rfl

private def diagonalL : (BS 𝕜) →L[𝕜] (Operators 𝕜) := by
  let L : (BS 𝕜) →ₗ[𝕜] (Operators 𝕜) :=
    { toFun := diagonal (𝕜 := 𝕜)
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro w
        apply Prod.ext
        · simp [diagonal_val]
        · apply ZeroAtInftyContinuousMap.ext
          intro i
          simp [diagonal_val, diag_val, add_mul]
      map_smul' := by
        intro r a
        apply ContinuousLinearMap.ext
        intro w
        apply Prod.ext
        · simp [diagonal_val]
        · apply ZeroAtInftyContinuousMap.ext
          intro i
          simp [diagonal_val, diag_val, mul_assoc, smul_eq_mul] }
  refine LinearMap.mkContinuous (𝕜 := 𝕜) (𝕜₂ := 𝕜) (E := BS 𝕜)
    (F := Operators 𝕜) (σ := RingHom.id 𝕜) L 1 ?_
  intro a
  change ‖diagonal a‖ ≤ 1 * ‖a‖
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  simp only [diagonal_val, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact ((diag a).le_of_opNorm_le (diag_norm a) w.2).trans
    (mul_le_mul_of_nonneg_left (le_max_right ‖w.1‖ ‖w.2‖) (norm_nonneg _))

private theorem diagonalL_apply (f : BS 𝕜) : diagonalL f = diagonal f := rfl

private def build (S : Set ℕ) (a : (Seq 𝕜)) : (Operators 𝕜) :=
  let u := ((evaluation 0).comp (ContinuousLinearMap.fst 𝕜 (CNull 𝕜) (CNull 𝕜))).smulRight (keep Sᶜ a.1)
  let v := ((evaluation 0).comp (ContinuousLinearMap.snd 𝕜 (CNull 𝕜) (CNull 𝕜))).smulRight a.2
  (u + v).prod ((diag (embedBCF (keep S a.1))).comp (ContinuousLinearMap.snd 𝕜 (CNull 𝕜) (CNull 𝕜)))

@[simp] private theorem build_val (S : Set ℕ) (a w : (Seq 𝕜)) :
    build S a w = (w.1 0 • keep Sᶜ a.1 + w.2 0 • a.2, diag (embedBCF (keep S a.1)) w.2) :=
  rfl

private theorem build_norm (S : Set ℕ) (a : (Seq 𝕜)) : ‖build S a‖ ≤ 2 * ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [build_val, Prod.norm_def, max_le_iff]
  have ha1 : ‖a.1‖ ≤ ‖a‖ := le_max_left _ _
  have ha2 : ‖a.2‖ ≤ ‖a‖ := le_max_right _ _
  have hw1 : ‖w.1 0‖ ≤ ‖w‖ := (null_norm_at _ _).trans (le_max_left _ _)
  have hw2 : ‖w.2 0‖ ≤ ‖w‖ := (null_norm_at _ _).trans (le_max_right _ _)
  constructor
  · calc
      _ ≤ ‖w.1 0 • keep Sᶜ a.1‖ + ‖w.2 0 • a.2‖ := norm_add_le _ _
      _ = ‖w.1 0‖ * ‖keep Sᶜ a.1‖ + ‖w.2 0‖ * ‖a.2‖ := by simp only [norm_smul]
      _ ≤ ‖w‖ * ‖a‖ + ‖w‖ * ‖a‖ :=
        add_le_add (mul_le_mul hw1 ((norm_keep _ _).trans ha1) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hw2 ha2 (norm_nonneg _) (norm_nonneg _))
      _ = 2 * ‖a‖ * ‖w‖ := by ring
  · have hn : ‖diag (embedBCF (keep S a.1))‖ ≤ ‖a‖ :=
      (diag_norm _).trans ((norm_keep _ _).trans ha1)
    calc
      _ ≤ ‖a‖ * ‖w.2‖ := (diag (embedBCF (keep S a.1))).le_of_opNorm_le hn _
      _ ≤ ‖a‖ * ‖w‖ := mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg w)]

private def buildL (S : Set ℕ) : (Seq 𝕜) →L[𝕜] (Operators 𝕜) := by
  let L : (Seq 𝕜) →ₗ[𝕜] (Operators 𝕜) :=
    { toFun := build (𝕜 := 𝕜) S
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro w
        apply Prod.ext <;> apply ZeroAtInftyContinuousMap.ext <;> intro i <;>
          simp [build_val, diag_val, smul_add, add_mul, smul_eq_mul] <;> ring
      map_smul' := by
        intro c a
        apply ContinuousLinearMap.ext
        intro w
        apply Prod.ext <;> apply ZeroAtInftyContinuousMap.ext <;> intro i <;>
          by_cases hi : i ∈ S <;> simp [build_val, diag_val, smul_smul, hi, smul_eq_mul] <;> ring }
  exact LinearMap.mkContinuous (𝕜 := 𝕜) (𝕜₂ := 𝕜) (E := Seq 𝕜)
    (F := Operators 𝕜) (σ := RingHom.id 𝕜) L 2 (build_norm S)

@[simp] private theorem buildL_val (S : Set ℕ) (a : (Seq 𝕜)) : buildL S a = build S a := rfl

private theorem input_norm_left : ‖((unit 0, 0) : (Seq 𝕜))‖ = 1 := by
  simp [Prod.norm_def]

private theorem input_norm_right (i : ℕ) : ‖((0, unit i) : (Seq 𝕜))‖ = 1 := by
  simp [Prod.norm_def]

private theorem input_left (S : Set ℕ) (a : (Seq 𝕜)) :
    build S a (unit 0, 0) = (keep Sᶜ a.1, 0) := by
  simp [build_val]

private theorem input_right0 (S : Set ℕ) (a : (Seq 𝕜)) :
    (build S a (0, unit 0)).1 = a.2 := by
  simp [build_val]

private theorem input_right (S : Set ℕ) (a : (Seq 𝕜)) (i : ℕ) :
    (build S a (0, unit i)).2 i = keep S a.1 i := by
  simp [build_val]

private theorem bound_below (S : Set ℕ) (a : (Seq 𝕜)) : ‖a‖ ≤ ‖build S a‖ := by
  rw [Prod.norm_def, max_le_iff]
  have leftEval : ‖build S a (unit 0, 0)‖ ≤ ‖build S a‖ := by
    simpa [input_norm_left] using (build S a).le_opNorm ((unit 0, 0) : (Seq 𝕜))
  have rightEval (i : ℕ) : ‖build S a (0, unit i)‖ ≤ ‖build S a‖ := by
    simpa [input_norm_right] using (build S a).le_opNorm ((0, unit i) : (Seq 𝕜))
  constructor
  · apply (null_norm_le _ _).mpr
    intro i
    classical
    by_cases hi : i ∈ S
    · have hk := null_norm_at (build S a (0, unit i)).2 i
      rw [input_right, keep_val, if_pos hi] at hk
      exact hk.trans ((le_max_right _ _).trans (rightEval i))
    · have hk := null_norm_at (build S a (unit 0, 0)).1 i
      have hi' : i ∈ Sᶜ := hi
      rw [input_left, keep_val, if_pos hi'] at hk
      rw [input_left, Prod.norm_def] at leftEval
      exact hk.trans ((le_max_left _ _).trans leftEval)
  · have hk : ‖(build S a (0, unit 0)).1‖ ≤ ‖build S a (0, unit 0)‖ := le_max_left _ _
    rw [input_right0] at hk
    exact hk.trans (rightEval 0)

private def marked (S : Set ℕ) : (Embedding 𝕜) :=
  ⟨buildL S, 1, zero_lt_one, fun a => by simpa using bound_below S a⟩

private theorem marked_apply (S : Set ℕ) (a : Seq 𝕜) :
    (marked S).1 a = build S a := rfl

private def domainKeep (D : Set ℕ) : (Seq 𝕜) →L[𝕜] (Seq 𝕜) :=
  ((keep D).comp (ContinuousLinearMap.fst 𝕜 (CNull 𝕜) (CNull 𝕜))).prod 0

@[simp] private theorem domainKeep_val (D : Set ℕ) (a : (Seq 𝕜)) :
    domainKeep D a = (keep D a.1, 0) := rfl

private def Splits (J : (Embedding 𝕜)) (D : Set ℕ) : Prop :=
  ∃ R : (Operators 𝕜) →L[𝕜] (Seq 𝕜), ∀ a, R (J.1 (domainKeep D a)) = domainKeep D a

private theorem splits_eq {J K : (Embedding 𝕜)} (e : Equivalent J K) (D : Set ℕ) :
    Splits J D ↔ Splits K D := by
  obtain ⟨T, hT⟩ := e
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R.comp T.symm.toContinuousLinearMap, fun a => ?_⟩
    change R (T.symm (K.1 (domainKeep D a))) = _
    rw [← hT, T.symm_apply_apply, hR]
  · rintro ⟨R, hR⟩
    refine ⟨R.comp T.toContinuousLinearMap, fun a => ?_⟩
    change R (T (J.1 (domainKeep D a))) = _
    rw [hT, hR]

private theorem splits_of_disjoint (D S : Set ℕ) (h : Disjoint D S) :
    Splits (marked (𝕜 := 𝕜) S) D := by
  let R : (Operators 𝕜) →L[𝕜] (Seq 𝕜) :=
    ((keep D).comp ((ContinuousLinearMap.fst 𝕜 (CNull 𝕜) (CNull 𝕜)).comp
      (ContinuousLinearMap.apply 𝕜 (Seq 𝕜) ((unit 0, 0) : (Seq 𝕜))))).prod 0
  refine ⟨R, fun a => ?_⟩
  rw [marked_apply]
  change (keep D (build S (domainKeep D a) (unit 0, 0)).1, 0) = domainKeep D a
  rw [input_left]
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro i
    classical
    by_cases hi : i ∈ D
    · have hs : i ∈ Sᶜ := fun hh => (Set.disjoint_left.mp h hi hh).elim
      simp [hi, hs]
    · simp [hi]
  · rfl


private theorem supported_null (f : BS 𝕜) (hf : (Function.support f).Finite) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [Filter.mem_cofinite.mpr hf] with i hi
  exact Eq.symm hi

private theorem not_splits (D S : Set ℕ) (hDS : D ⊆ S) (hD : D.Infinite) :
    ¬Splits (marked (𝕜 := 𝕜) S) D := by
  rintro ⟨R, hR⟩
  let E := hD.natEmbedding D
  let e : ℕ ↪ ℕ := E.trans (Function.Embedding.subtype _)
  let A (b : ℕ → Bool) := e '' Mo498377Branches.branch b
  have hAinf b : (A b).Infinite :=
    (Mo498377Branches.branch_infinite b).image e.injective.injOn
  have hAfin b c (h : b ≠ c) : (A b ∩ A c).Finite := by
    rw [← Set.image_inter e.injective]
    exact (Mo498377Branches.branch_inter_finite h).image e
  have hA b : A b ⊆ D := by
    rintro _ ⟨n, _, rfl⟩
    exact (E n).2
  let P : BS 𝕜 →L[𝕜] BS 𝕜 := embedBCF.comp
    ((ContinuousLinearMap.fst 𝕜 (CNull 𝕜) (CNull 𝕜)).comp (R.comp (diagonalL.comp (keepB D))))
  let : Uncountable (ℕ → Bool) := Cardinal.aleph0_lt_mk_iff.mp <| by
    simpa [Cardinal.mk_arrow, Cardinal.two_power_aleph0] using
      (Cardinal.aleph0_lt_continuum : (Cardinal.aleph0 : Cardinal.{0}) < Cardinal.continuum)
  apply Mo498377Phillips.noProjectionRCLike A hAinf hAfin D hA P
  · intro f hf hsub
    let x := null f (supported_null f hf)
    have hvalue (i : ℕ) (hi : i ∉ D) : f i = 0 :=
      Function.notMem_support.mp fun hh => hi (hsub hh)
    have hx (i : ℕ) : x i = f i := rfl
    have hmaskB : keepB D f = f := by
      ext i
      by_cases hi : i ∈ D <;> simp [hi, hvalue]
    have hkD : keep D x = x := by
      ext i
      by_cases hi : i ∈ D
      · simp [hi]
      · simpa [hi, hx] using (hvalue i hi).symm
    have hkS : keep S x = x := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simpa [hi, hx] using (hvalue i (fun hh => hi (hDS hh))).symm
    have hkC : keep Sᶜ x = 0 := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi]
      · have hi' : i ∈ Sᶜ := hi
        simpa [hi', hx] using hvalue i (fun hh => hi (hDS hh))
    have hBC : embedBCF x = f := by ext i; rfl
    have hdiag : build S (x, 0) = diagonal f := by
      apply ContinuousLinearMap.ext
      intro a
      simp [build_val, diagonal_val, hkS, hkC, hBC]
    have hr := hR (x, 0)
    simp only [marked_apply, domainKeep_val, hkD] at hr
    rw [hdiag] at hr
    simp only [P, ContinuousLinearMap.comp_apply, diagonalL_apply]
    change embedBCF (R (diagonal (keepB D f))).1 = f
    rw [hmaskB, hr, hBC]
  · intro f
    simp only [P, ContinuousLinearMap.comp_apply, diagonalL_apply]
    exact null_atTop (R (diagonal (keepB D f))).1

private theorem branch_distinct :
    Function.Injective (fun b : ℕ → Bool =>
      Quotient.mk (embeddingSetoid 𝕜) (marked (Mo498377Branches.branch b))) := by
  intro b c h
  by_contra hne
  let S := Mo498377Branches.branch b
  let T := Mo498377Branches.branch c
  let D := S \ T
  have hD : D.Infinite := by
    have hi : S.Infinite := Mo498377Branches.branch_infinite b
    have hf : (S ∩ T).Finite := Mo498377Branches.branch_inter_finite hne
    exact (hi.sdiff hf).mono (by intro i hi; exact ⟨hi.1, fun ht => hi.2 ⟨hi.1, ht⟩⟩)
  have hdT : Disjoint D T := Set.disjoint_left.mpr fun _ hi ht => hi.2 ht
  have equiv : Equivalent (marked (𝕜 := 𝕜) S) (marked T) := Quotient.exact h
  exact not_splits D S (fun _ hi => hi.1) hD
    ((splits_eq equiv D).mpr (splits_of_disjoint D T hdT))

private theorem c0_index : Cardinal.mk (Orbits 𝕜) = 𝔠 := by
  apply le_antisymm
  · exact Cardinal.mk_quotient_le.trans (Cardinal.mk_subtype_le _ |>.trans
      (Mo498377UpperRCLike.upper_bound (𝕜 := 𝕜)))
  · have hc : Cardinal.mk (ℕ → Bool) = 𝔠 := by
      simp [Cardinal.two_power_aleph0]
    rw [← hc]
    exact Cardinal.mk_le_of_injective (branch_distinct (𝕜 := 𝕜))

end
end OMA.S_mo_498377

open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_498377.main := @OMA.S_mo_498377.c0_index
