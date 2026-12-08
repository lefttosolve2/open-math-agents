import OMAStatements.S_mo_285462

open NumberField Filter Ideal UniqueFactorizationMonoid
open scoped NumberField Topology
namespace OMA

abbrev rationalIdeal (ℓ : ℕ) : Ideal ℤ := span { (ℓ : ℤ) }
def Supplies (K : Type*) [Field K] [NumberField K] (ℓ d : ℕ) := ∃ P : Fin d ↪ Ideal (𝓞 K), ∀ i, Prime (P i) ∧ absNorm (P i) = ℓ

lemma ideal_sum_near (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ s : ℝ in 𝓝[>] 1, HasSum (fun I : Ideal (𝓞 K) => (absNorm I : ℝ)^(-s)) ‖dedekindZeta K s‖ := by
  have hn : (dedekindZeta_residue K : ℂ) ≠ 0 := by exact_mod_cast dedekindZeta_residue_ne_zero K
  filter_upwards [(tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne hn, self_mem_nhdsWithin] with s hs hs'
  have hpos : 0 < s := lt_trans zero_lt_one (show 1 < s from hs')
  let a (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  have hser : LSeriesSummable (fun k => (a k : ℂ)) s := by
    by_contra h
    exact hs (by rw [dedekindZeta, LSeries.eq_zero_of_not_LSeriesSummable _ _ h, mul_zero])
  have term (n : ℕ) : LSeries.term (fun k => (a k : ℂ)) s n = (((a n:ℝ) * (n:ℝ)^(-s) : ℝ):ℂ) := by
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (neg_ne_zero.mpr hpos.ne')]
    · rw [LSeries.term_of_ne_zero hn, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast
      rfl
  have hasA : HasSum (fun n => (a n:ℝ) * (n:ℝ)^(-s)) ‖dedekindZeta K s‖ := by
    convert (Complex.summable_ofReal.mp (hser.congr term)).hasSum using 1
    unfold dedekindZeta LSeries
    change ‖∑' n, LSeries.term (fun k => (a k : ℂ)) s n‖ = _
    simp_rw [term]
    rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun n => by positivity))]
  let f (v : Σ n : ℕ, {I : Ideal (𝓞 K) // absNorm I = n}) := (absNorm v.2.1 : ℝ)^(-s)
  have fib (n : ℕ) : HasSum (fun i => f ⟨n,i⟩) ((a n:ℝ)*(n:ℝ)^(-s)) := by
    classical
    have : Finite {I : Ideal (𝓞 K) // absNorm I = n} := (Ideal.finite_setOf_absNorm_eq n).to_subtype
    letI := Fintype.ofFinite {I : Ideal (𝓞 K) // absNorm I = n}
    convert hasSum_fintype (fun _ : {I : Ideal (𝓞 K) // absNorm I = n} => (n:ℝ)^(-s)) using 1
    · ext i
      simp [f,i.property]
    · simp [a, Nat.card_eq_fintype_card, nsmul_eq_mul]
  have hsum : Summable f := (summable_sigma_of_nonneg (fun i => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr ⟨fun n => (fib n).summable, hasA.summable.congr fun n => (fib n).tsum_eq.symm⟩
  apply (Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => absNorm I)).hasSum_iff.mp
  change HasSum f _
  rw [← hasA.tsum_eq, ← tsum_congr (fun n => (fib n).tsum_eq), ← hsum.tsum_sigma' (fun n => (fib n).summable)]
  exact hsum.hasSum

lemma prod_ideal_pow_inj {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    {P : ι → Ideal (𝓞 K)} (hI : Function.Injective P) (hp : ∀ i, Prime (P i)) :
    Function.Injective (fun e : ι → ℕ => ∏ i, P i ^ e i) := by
  classical
  have key (e : ι → ℕ) (i : ι) (t : Finset ι) : (normalizedFactors (∏ j ∈ t, P j ^ e j)).count (P i) = if i ∈ t then e i else 0 := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty, normalizedFactors_one]; simp
    | @insert k t hk ih =>
      rw [Finset.prod_insert hk, normalizedFactors_mul (pow_ne_zero _ (hp _).ne_zero) (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hp _).ne_zero)), Multiset.count_add, ih, normalizedFactors_of_irreducible_pow (hp _).irreducible, normalize_eq]
      by_cases h : k=i
      · subst k; simp [hk]
      · simp [Multiset.mem_replicate, hI.eq_iff, Ne.symm h]
  intro e e' he
  dsimp only at he
  ext i
  simpa only [Finset.mem_univ, if_true] using (key e i Finset.univ).symm.trans ((congrArg (fun I => (normalizedFactors I).count (P i)) he).trans (key e' i Finset.univ))

lemma local_product_bound {K ι : Type*} [Field K] [NumberField K] [Fintype ι] (P : ι → Ideal (𝓞 K)) (hI : Function.Injective P) (hp : ∀ i, Prime (P i)) (s : ℝ) (hs : 1 < s) (Z : ℝ) (hZ : HasSum (fun I : Ideal (𝓞 K) => (absNorm I : ℝ)^(-s)) Z) :
    (∏ i, (1 - (absNorm (P i):ℝ)^(-s))⁻¹) ≤ Z := by
  classical
  let w (i : ι) := (absNorm (P i):ℝ)^(-s)
  have hw (i : ι) : w i < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg _ (by linarith)
    have h0 : absNorm (P i) ≠ 0 := absNorm_eq_zero_iff.not.mpr (hp i).ne_zero
    have h1 : absNorm (P i) ≠ 1 := absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime (hp i)).ne_top
    exact_mod_cast (by omega : 1 < absNorm (P i))
  have hl := tendsto_finsetProd Finset.univ fun i _ => (hasSum_geometric_of_lt_one (show 0 ≤ w i by dsimp [w]; positivity) (hw i)).tendsto_sum_nat
  apply le_of_tendsto' hl
  intro m
  let g (e : ι → ℕ) := ∏ i, P i ^ e i
  have he (e : ι → ℕ) : (absNorm (g e):ℝ)^(-s) = ∏ i, (w i) ^ e i := by
    simp [g, map_prod, Nat.cast_prod, Real.finsetProd_rpow, Real.rpow_pow_comm, w]
  rw [Finset.prod_univ_sum]
  simp_rw [← he]
  have hh := hZ.summable.sum_le_tsum ((Fintype.piFinset (fun _ : ι => Finset.range m)).image g) (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Finset.sum_image (fun a _ b _ h => prod_ideal_pow_inj hI hp h), hZ.tsum_eq] at hh
  exact hh

lemma supply_bound (K : Type*) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) (Z : ℝ) (hZ : HasSum (fun I : Ideal (𝓞 K) => (absNorm I : ℝ)^(-s)) Z) (T : Finset Nat.Primes) (d : ℕ) (hT : ∀ q ∈ T, Supplies K q d) :
    (∏ q ∈ T, (1 - ((q:ℕ):ℝ)^(-s))⁻¹)^d ≤ Z := by
  classical
  choose P hP using fun q : T => hT _ q.property
  let g (i : T × Fin d) := P i.1 i.2
  have hn (i : T × Fin d) : absNorm (g i) = (i.1.val:ℕ) := (hP _ _).2
  have hi : Function.Injective g := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have eq : a = b := Subtype.ext (Subtype.ext ((hn (a,i)).symm.trans ((congrArg _ h).trans (hn (b,j)))))
    subst b
    exact Prod.ext rfl ((P a).injective h)
  have h := local_product_bound g hi (fun i => (hP _ _).1) s hs Z hZ
  simp_rw [hn] at h
  rw [Fintype.prod_prod_type] at h
  rw [← Finset.prod_coe_sort T]
  simpa only [Prod.fst, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow] using h

lemma real_prime_product {s : ℝ} (hs : 1 < s) : HasProd (fun q : Nat.Primes => (1 - ((q:ℕ):ℝ)^(-s))⁻¹) ‖riemannZeta s‖ := by
  have h := riemannZeta_eulerProduct_hasProd (s := (s:ℂ)) (by simpa using hs)
  apply h.norm.congr_fun
  intro q
  have hlt : ((q:ℕ):ℝ)^(-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast q.property.one_lt) (by linarith)
  have hh : ((q:ℕ):ℂ)^(-(s:ℂ)) = (((q:ℕ):ℝ)^(-s):ℝ) := by push_cast [Complex.ofReal_cpow (Nat.cast_nonneg _)]; rfl
  rw [hh, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)]

lemma norm_pole {f : ℝ → ℂ} {r : ℂ} (h : Tendsto (fun s : ℝ => ((s:ℂ)-1) * f s) (𝓝[>] 1) (𝓝 r)) : Tendsto (fun s : ℝ => (s-1) * ‖f s‖) (𝓝[>] 1) (𝓝 ‖r‖) := by
  apply Tendsto.congr' _ h.norm
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 1 < s at hs
  change ‖((s:ℂ)-1) * _‖ = _
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs)]

lemma comparison_impossible (E C : Type*) [Field E] [NumberField E] [Field C] [NumberField C] (D : ℝ)
    (h : ∀ᶠ s : ℝ in 𝓝[>] 1, ‖riemannZeta s‖ ^ 6 ≤ D * (‖dedekindZeta E s‖ ^ 2 * ‖dedekindZeta C s‖ ^ 3)) : False := by
  have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro x hx hh
    change (x:ℂ) = 1 at hh
    exact (show 1 < x from hx).ne' (by exact_mod_cast hh)
  have hR := (norm_pole (riemannZeta_residue_one.comp ht)).pow 6
  have h1 : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)).sub_const 1
  have hE := norm_pole (tendsto_sub_one_mul_dedekindZeta_nhdsGT E)
  have hC := norm_pole (tendsto_sub_one_mul_dedekindZeta_nhdsGT C)
  have hz := (tendsto_const_nhds (x := D)).mul (h1.mul ((hE.pow 2).mul (hC.pow 3)))
  have hf := le_of_tendsto_of_tendsto hR hz (by
    filter_upwards [h] with s hs
    have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg ((s-1)^3))
    convert hh using 1 <;> ring)
  norm_num at hf

lemma combine (s : ℝ) (hs : 1 < s) (N : ℕ) (good : Nat.Primes → Prop) [DecidablePred good] (Z W : ℝ) (z : 0 ≤ Z) (w : 0 ≤ W)
    (a : ∀ T : Finset Nat.Primes, (∀ q ∈ T, N < q.val ∧ good q) → (∏ q ∈ T, (1-((q:ℕ):ℝ)^(-s))⁻¹)^3 ≤ Z)
    (b : ∀ T : Finset Nat.Primes, (∀ q ∈ T, N < q.val ∧ ¬good q) → (∏ q ∈ T, (1-((q:ℕ):ℝ)^(-s))⁻¹)^2 ≤ W) :
    ‖riemannZeta s‖ ^ 6 ≤ ((2:ℝ)^(N+1))^6 * (Z^2 * W^3) := by
  classical
  let f (q : Nat.Primes) := (1-((q:ℕ):ℝ)^(-s))⁻¹
  have hf (q : Nat.Primes) : 0 ≤ f q ∧ f q ≤ 2 := by
    have hq : 2 ≤ ((q:ℕ):ℝ) := by exact_mod_cast q.property.two_le
    have hr : ((q:ℕ):ℝ)^(-s) ≤ 2⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hq (by norm_num))
    have ht : 0 < 1 - ((q:ℕ):ℝ)^(-s) := by linarith
    exact ⟨(inv_pos.mpr ht).le, (inv_le_comm₀ ht (by norm_num)).mpr (by linarith)⟩
  apply le_of_tendsto' ((real_prime_product hs).pow 6 : Tendsto _ atTop _)
  intro T
  let U := T.filter fun q : Nat.Primes => N < q.val
  let V := T.filter fun q : Nat.Primes => ¬ N < q.val
  have hvcard : V.card ≤ N+1 := by
    have sub : V.image Subtype.val ⊆ Finset.range (N+1) := by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp (Finset.mem_filter.mp hq).2))
    calc V.card = (V.image Subtype.val).card := (Finset.card_image_of_injective V Subtype.val_injective).symm
         _ ≤ _ := (Finset.card_le_card sub).trans_eq (Finset.card_range _)
  have hv : V.prod f ≤ (2:ℝ)^(N+1) := calc
    _ ≤ ∏ q ∈ V, (2:ℝ) := Finset.prod_le_prod (fun i _ => (hf i).1) (fun i _ => (hf i).2)
    _ ≤ _ := by simp; gcongr <;> norm_num
  have ha := a (U.filter good) (fun q h => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2, (Finset.mem_filter.mp h).2⟩)
  have hb := b (U.filter (fun q => ¬good q)) (fun q h => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2, (Finset.mem_filter.mp h).2⟩)
  let A := (U.filter good).prod f
  let B := (U.filter (fun q => ¬good q)).prod f
  have ht : V.prod f * (A*B) = T.prod f := by
    change V.prod f * ((U.filter good).prod f * (U.filter _).prod f) = _
    rw [Finset.prod_filter_mul_prod_filter_not, mul_comm, Finset.prod_filter_mul_prod_filter_not]
  have hnon (V : Finset Nat.Primes) : 0 ≤ V.prod f := Finset.prod_nonneg fun i _ => (hf i).1
  have hA : 0 ≤ A := hnon _
  have hB : 0 ≤ B := hnon _
  change (∏ q ∈ T, (f q)^6) ≤ _
  rw [Finset.prod_pow, ← ht]
  calc
    _ = (V.prod f)^6 * ((A^3)^2 * (B^2)^3) := by ring
    _ ≤ _ := by gcongr <;> first | assumption | apply hnon | positivity

lemma no_cover (E C : Type*) [Field E] [NumberField E] [Field C] [NumberField C] (N : ℕ) (g : Nat.Primes → Prop) (a : ∀ q, N < q.val → g q → Supplies E q 3) (b : ∀ q, N < q.val → ¬g q → Supplies C q 2) : False := by
  classical
  apply comparison_impossible E C (((2:ℝ)^(N+1))^6)
  filter_upwards [ideal_sum_near E, ideal_sum_near C, self_mem_nhdsWithin] with s he hc hs
  change 1 < s at hs
  apply combine s hs N g _ _ (norm_nonneg _) (norm_nonneg _)
  · exact fun T hT => supply_bound E s hs _ he T 3 (fun q hq => a q (hT q hq).1 (hT q hq).2)
  · exact fun T hT => supply_bound C s hs _ hc T 2 (fun q hq => b q (hT q hq).1 (hT q hq).2)

lemma supplies_of_split (K : Type*) [Field K] [NumberField K] {ℓ d : ℕ} [Fact ℓ.Prime]
    (hd : d ≤ Module.finrank ℚ K) (hef : ∀ Q ∈ (rationalIdeal ℓ).primesOver (𝓞 K), Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1) : Supplies K ℓ d := by
  classical
  let q := rationalIdeal ℓ
  have hp : ℓ.Prime := Fact.out
  have hq : q ≠ ⊥ := by simpa [q,rationalIdeal] using hp.ne_zero
  let t := q.primesOver (𝓞 K)
  have : Finite t := (Algebra.QuasiFinite.finite_primesOver q).to_subtype
  letI := Fintype.ofFinite t
  have hc : Fintype.card t = Module.finrank ℚ K := by
    have H : ∑ P : t, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = Module.finrank ℚ K := by
      rw [sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
    simpa [fun P : t => (hef _ P.property).1, fun P : t => (hef _ P.property).2] using H
  let f := (Fin.castLEEmb (hd.trans_eq hc.symm)).trans (Fintype.equivFin t).symm.toEmbedding
  refine ⟨f.trans (Function.Embedding.subtype _), fun i => ?_⟩
  let P := (f i).1
  have hP : P.IsPrime := (f i).2.1
  have hPq : P.LiesOver q := (f i).2.2
  have h0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hq P
  have : P.IsMaximal := hP.isMaximal h0
  refine ⟨prime_of_isPrime h0 hP, ?_⟩
  change absNorm P = ℓ
  rw [absNorm_eq_pow_inertiaDeg' P hp, inertiaDeg'_eq_inertiaDeg, (hef _ (f i).property).2, pow_one]

lemma cyclo_supply (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [NeZero p] (hp : 3 ≤ p) (hn : ¬ℓ ∣ p) (hm : Nat.ModEq p ℓ 1) : Supplies (CyclotomicField p ℚ) ℓ 2 := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := by
    convert CyclotomicField.isCyclotomicExtension p ℚ <;> rfl
  apply supplies_of_split
  · rw [IsCyclotomicExtension.Rat.finrank p _, Nat.totient_prime (Fact.out : p.Prime)]
    omega
  · intro Q hQ
    have := hQ.1
    have := hQ.2
    refine ⟨IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd ℓ _ Q hn, ?_⟩
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd ℓ _ Q hn]
    have he : (ℓ : ZMod p) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff ℓ 1 p).mpr hm
    simp [he]

open Polynomial

lemma card_le_of_pow_fixed (k : Type*) [CommRing k] [IsDomain k] [Finite k]
    (ℓ : ℕ) (hℓ : 1 < ℓ) (h : ∀ x : k, x ^ ℓ = x) : Nat.card k ≤ ℓ := by
  classical
  letI := Fintype.ofFinite k
  let f := (X ^ ℓ - X : k[X])
  have hd : f.natDegree = ℓ := by simp [f, natDegree_sub_eq_left_of_natDegree_lt, hℓ]
  have hn : f ≠ 0 := fun hh => by simp [hh] at hd; omega
  have incl : Finset.univ ⊆ f.roots.toFinset := fun x _ => by simpa [Multiset.mem_toFinset, mem_roots hn, IsRoot.def, f] using sub_eq_zero.mpr (h x)
  rw [Nat.card_eq_fintype_card]
  exact ((Finset.card_le_card incl).trans f.roots.toFinset_card_le).trans (f.card_roots' |>.trans_eq hd)

lemma fixed_supply {K : Type*} [Field K] [NumberField K] (E : IntermediateField ℚ K) {ℓ : ℕ} [Fact ℓ.Prime] (hd : 3 ≤ Module.finrank ℚ E) (hu : Algebra.IsUnramifiedIn (𝓞 K) (rationalIdeal ℓ)) (hf : ∀ Q : Ideal (𝓞 E), Q.IsPrime → Q.LiesOver (rationalIdeal ℓ) → ∀ x : 𝓞 E ⧸ Q, x ^ ℓ = x) : Supplies E ℓ 3 := by
  apply supplies_of_split _ hd
  intro Q hQ
  have hp : ℓ.Prime := Fact.out
  have := hQ.1
  have := hQ.2
  have hq0 : rationalIdeal ℓ ≠ ⊥ := by simpa [rationalIdeal] using hp.ne_zero
  have hQ0 := Ideal.ne_bot_of_liesOver_of_ne_bot hq0 Q
  have : Q.IsMaximal := hQ.1.isMaximal hQ0
  constructor
  · obtain ⟨⟨P,hP,hPQ⟩⟩ := Q.nonempty_primesOver (S := 𝓞 K)
    have hPq : P.LiesOver (rationalIdeal ℓ) := .trans P Q _
    have he := hu.ramificationIdx_eq_one hPq
    rw [Ideal.ramificationIdx_tower (q := Q)] at he
    exact Nat.eq_one_of_mul_eq_one_right he
  · have : Finite (𝓞 E ⧸ Q) := Q.finiteQuotientOfFreeOfNeBot hQ0
    have hle : absNorm Q ≤ ℓ := card_le_of_pow_fixed (𝓞 E ⧸ Q) ℓ hp.one_lt (hf Q hQ.1 hQ.2)
    rw [absNorm_eq_pow_inertiaDeg' Q hp, inertiaDeg'_eq_inertiaDeg] at hle
    have h := Q.inertiaDeg_pos ℤ
    have h' : ℓ ^ Q.inertiaDeg ℤ ≤ ℓ ^ 1 := by simpa using hle
    have hh := (Nat.pow_le_pow_iff_right hp.one_lt).mp h'
    omega

lemma quotient_pow_fixed {K B : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [Group B]
    (ρ : (K ≃ₐ[ℚ] K) →* B) (ℓ : ℕ) [Fact ℓ.Prime]
    (hf : ∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver (rationalIdeal ℓ) → ∀ σ : K ≃ₐ[ℚ] K,
      (galRestrict' ℤ (𝓞 K) (𝓞 K) σ.toAlgHom).IsArithFrobAt P → ρ σ = 1)
    (Q : Ideal (𝓞 (IntermediateField.fixedField ρ.ker))) [Q.IsPrime] [Q.LiesOver (rationalIdeal ℓ)] :
    ∀ x : (𝓞 (IntermediateField.fixedField ρ.ker)) ⧸ Q, x ^ ℓ = x := by
  let E := IntermediateField.fixedField ρ.ker
  obtain ⟨⟨P,hP,hPQ⟩⟩ := Q.nonempty_primesOver (S := 𝓞 K)
  have hPq : P.LiesOver (rationalIdeal ℓ) := .trans P Q _
  have hp : ℓ.Prime := Fact.out
  have hn : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := rationalIdeal ℓ) (by simpa [rationalIdeal] using hp.ne_zero) P
  have : Finite (𝓞 K ⧸ P) := P.finiteQuotientOfFreeOfNeBot hn
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) P
  have eqφ : galRestrict' ℤ (𝓞 K) (𝓞 K) σ.toAlgHom = MulSemiringAction.toAlgHom ℤ (𝓞 K) σ := by
    ext x
    exact algebraMap_galRestrict'_apply ℤ (𝓞 K) (𝓞 K) σ.toAlgHom x
  have hs := hf P hP hPq σ (eqφ ▸ hσ)
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq]
  rw [hPQ.over, Ideal.mem_comap, map_sub, map_pow]
  let z := algebraMap (𝓞 E) (𝓞 K) y
  have hh := hσ z
  have hz : (MulSemiringAction.toAlgHom ℤ (𝓞 K) σ) z = z := by
    apply Subtype.ext
    exact y.1.2 ⟨σ,hs⟩
  rw [hz, ← hPq.over, Int.card_ideal_quot] at hh
  simpa only [neg_sub] using P.neg_mem hh

lemma pow_move {B : Type*} [CommGroup B] (f : MulAut B) (x : B)
    (h : f (f x / x) = f x / x) (m : ℕ) : (f ^ m) x = (f x / x) ^ m * x := by
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ' f, MulAut.mul_apply, ih, map_mul, map_pow, h, pow_succ, mul_assoc, div_mul_cancel]

lemma filtration_trivial {Γ A : Type*} [Group Γ] [AddCommGroup A] {p m : ℕ}
    (hp : p.Prime) (hA : IsPGroup p (Multiplicative A))
    (ρ : Γ →* MulAut (Multiplicative A)) (hf : S_mo_285462.EtaleAdmissible p ρ)
    (σ : Γ) (hm : ρ σ ^ m = 1) (hpm : ¬ p ∣ m) : ρ σ = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,F,h0,hl,hs⟩ := hf
  have fix : ∀ i : Fin (n+1), ∀ x : A, x ∈ F i → ρ σ (Multiplicative.ofAdd x) = Multiplicative.ofAdd x := by
    intro i
    induction i using Fin.induction with
    | zero =>
      intro x hx
      simp only [h0, AddSubgroup.mem_bot] at hx
      subst x
      exact map_one _
    | succ i ih =>
      intro x hx
      let y := Multiplicative.ofAdd x
      let d := ρ σ y / y
      have hfix : ρ σ d = d := ih _ ((hs i).2.2 σ x hx)
      have heq := pow_move (ρ σ) y hfix m
      rw [hm] at heq
      have hd : d ^ m = 1 := by simpa [d, MulAut.one_apply] using (eq_comm.mp heq)
      have : d = 1 := by
        by_contra h
        exact hpm ((hA.dvd_orderOf h).trans (orderOf_dvd_of_pow_eq_one hd))
      exact div_eq_one.mp this
  ext y
  exact fix (Fin.last n) y.toAdd (by rw [hl]; exact AddSubgroup.mem_top _)

lemma action_fixed_degree {K B : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K] [Group B]
    (ρ : (K ≃ₐ[ℚ] K) →* B) : Module.finrank ℚ (IntermediateField.fixedField ρ.ker) = Nat.card ρ.range := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField, Subgroup.index]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_285462.main := by
  intro N p hN hp hodd hcop K hK hnum halg
  obtain rfl : halg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  intro hgal hunram A hadd hfin hpgrp ρ hadm hfrob σ
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨u,hu⟩ := hodd; omega
  apply OMA.filtration_trivial hp hpgrp ρ hadm σ (congrArg Subtype.val (pow_card_eq_one' (x := ρ.rangeRestrict σ)))
  intro hdvd
  let E := IntermediateField.fixedField ρ.ker
  have hd : 3 ≤ Module.finrank ℚ E := by
    rw [OMA.action_fixed_degree ρ]
    exact hp3.trans (Nat.le_of_dvd Nat.card_pos hdvd)
  apply OMA.no_cover E (CyclotomicField p ℚ) (N*p) (fun q => ¬ Nat.ModEq p q.val 1)
  · intro q hq hmod
    have : Fact q.val.Prime := ⟨q.property⟩
    have hnot : ¬ q.val ∣ N*p := fun h => (not_le.mpr hq) (Nat.le_of_dvd (Nat.mul_pos hN hp.pos) h)
    apply OMA.fixed_supply E hd (hunram q q.property (fun h => hnot (dvd_mul_of_dvd_left h _)))
    exact fun Q hP hQ => @OMA.quotient_pow_fixed K _ _ _ _ _ ρ q _ (hfrob q q.property hmod hnot) Q hP hQ
  · intro q hq hh
    have : Fact q.val.Prime := ⟨q.property⟩
    apply OMA.cyclo_supply p q hp3 _ (not_not.mp hh)
    intro h
    exact (not_le.mpr hq) (Nat.le_of_dvd (Nat.mul_pos hN hp.pos) (dvd_mul_of_dvd_right h _))