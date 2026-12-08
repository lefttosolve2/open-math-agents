import OMAStatements.S_mo_511552

open UniqueFactorizationMonoid NumberField Filter OMA.S_mo_511552
namespace CC

lemma small_exp {m : ℕ} (hm : 0 < m) (n : ℕ) : (n+1)^m ≤ m^m * 2^n := by
  have h₁ : n + 1 ≤ m * (n / m + 1) := by
    have hh := Nat.mod_lt n hm
    have h := Nat.mod_add_div n m
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h₂ : n / m + 1 ≤ 2^(n / m) := Nat.lt_two_pow_self
  calc
    _ ≤ (m * 2^(n/m))^m := Nat.pow_le_pow_left (h₁.trans (Nat.mul_le_mul_left _ h₂)) _
    _ = m^m * 2^(n/m*m) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n m))

lemma card_exps {α β : Type*} [DecidableEq β] (F : Finset α) (v : α → Multiset β)
    (m : Multiset β) (hv : ∀ x ∈ F, v x ≤ m) (hi : Set.InjOn v F) :
    F.card ≤ ∏ p ∈ m.toFinset, (m.count p + 1) := by
  classical
  let f (x : F) (p : m.toFinset) : Fin (m.count p.val + 1) :=
    ⟨(v x).count p.val, Nat.lt_succ_of_le ((Multiset.le_iff_count.mp (hv x x.2)) _)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply hi x.2 y.2
    ext p
    by_cases hp : p ∈ m.toFinset
    · exact congrArg Fin.val (congrFun hxy ⟨p, hp⟩)
    · have h0 : m.count p = 0 := Multiset.count_eq_zero.mpr (by simpa using hp)
      have hx := Multiset.le_iff_count.mp (hv x x.2) p
      have hy := Multiset.le_iff_count.mp (hv y y.2) p
      omega
  simpa only [Fintype.card_pi, Fintype.card_fin, Fintype.card_coe, Finset.prod_coe_sort m.toFinset (fun i => m.count i + 1)] using Fintype.card_le_of_injective f hf

lemma cost_prod {α : Type*} (s B : Finset α) (a N : α → ℕ) (m : ℕ) (hm : 0 < m)
    (hlarge : ∀ p ∈ s, p ∉ B → 2^m ≤ N p) (hn : ∀ p ∈ s, 2 ≤ N p) :
    (∏ p ∈ s, (a p + 1))^m ≤ (m^m)^B.card * ∏ p ∈ s, N p ^ a p := by
  classical
  let c (p : α) := if p ∈ B then m^m else 1
  have h₁ (p) (hp : p ∈ s) : (a p + 1)^m ≤ c p * N p ^ a p := by
    by_cases hb : p ∈ B
    · simp only [c, if_pos hb]
      exact (small_exp hm _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hn _ hp) _))
    · simp only [c, if_neg hb, one_mul]
      calc
        _ ≤ (2 ^ a p)^m := Nat.pow_le_pow_left Nat.lt_two_pow_self _
        _ = (2 ^ m)^a p := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left (hlarge _ hp hb) _
  have h₂ : ∏ p ∈ s, c p ≤ (m^m)^B.card := by
    simp only [c, ← Finset.prod_filter, Finset.prod_const]
    apply Nat.pow_le_pow_right (by positivity)
    exact Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
  rw [← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ s, c p * N p ^ a p := Finset.prod_le_prod' h₁
    _ = _ := Finset.prod_mul_distrib
    _ ≤ _ := Nat.mul_le_mul_right _ h₂

lemma ideal_count (K : Type*) [Field K] [NumberField K] (m : ℕ) (hm : 0 < m) :
    ∃ C : ℕ, ∀ (I : Ideal (𝓞 K)), I ≠ 0 → ∀ F : Finset (Ideal (𝓞 K)), (∀ J ∈ F, J ∣ I) → F.card^m ≤ C * Ideal.absNorm I := by
  classical
  let B := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) (2^m)).toFinset
  refine ⟨(m^m)^B.card, fun I hI F hF => ?_⟩
  let L := normalizedFactors I
  have hJ : ∀ J ∈ F, J ≠ 0 := fun J hJ => ne_zero_of_dvd_ne_zero hI (hF J hJ)
  have hcard : F.card ≤ ∏ P ∈ L.toFinset, (L.count P + 1) := by
    apply card_exps F normalizedFactors
    · exact fun J hj => (dvd_iff_normalizedFactors_le_normalizedFactors (hJ J hj) hI).mp (hF J hj)
    · intro J hJ' Q hQ he
      exact associated_iff_eq.mp ((associated_iff_normalizedFactors_eq_normalizedFactors (hJ J hJ') (hJ Q hQ)).mpr he)
  have hcost (P) (hP : P ∈ L.toFinset) : 2 ≤ Ideal.absNorm P := by
    have hp := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
    have h₀ := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
    have h₁ : Ideal.absNorm P ≠ 1 := by simpa using hp.not_isUnit
    omega
  have hbig (P) (_ : P ∈ L.toFinset) (hP : P ∉ B) : 2^m ≤ Ideal.absNorm P := by simp [B] at hP; omega
  have hprod : (∏ P ∈ L.toFinset, Ideal.absNorm P ^ L.count P) = Ideal.absNorm I := by
    simp_rw [← map_pow Ideal.absNorm]
    rw [← map_prod, ← Finset.prod_multiset_count, (associated_iff_eq.mp (prod_normalizedFactors hI) : L.prod = I)]
  exact (Nat.pow_le_pow_left hcard m).trans (hprod ▸ cost_prod _ B _ _ m hm hbig hcost)

section NumberFields
variable {K : Type*} [Field K] [NumberField K]

lemma norm_formula (x : 𝓞 K) : (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ φ : K →+* ℂ, ‖φ (x : K)‖ := by
  rw [Ideal.absNorm_span_singleton, ← norm_prod]
  have h : ∏ φ : K →+* ℂ, φ (x : K) = ((Algebra.norm ℚ (x : K) : ℚ) : ℂ) := by
    trans ∏ φ : K →ₐ[ℚ] ℂ, φ (x : K)
    · exact Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ (fun _ => rfl)
    · exact (Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)).symm
  rw [h, ← Algebra.coe_norm_int]; simp

lemma log_bound {ι : Type*} [Fintype ι] (f : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ ∑ i, f i) (hle : ∀ i, f i ≤ B) (i : ι) : -(Fintype.card ι * B) ≤ f i := by
  classical
  have h := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hle j)
  have h' := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hd : (((Finset.univ : Finset ι).erase i).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_card (Finset.erase_subset i Finset.univ)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_right hd hB]

lemma same_bin (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (h : ⌊Real.log u⌋ = ⌊Real.log v⌋) : u / v ≤ Real.exp 1 := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div hu.ne' hv.ne']
  have h₁ := Int.lt_floor_add_one (Real.log u)
  have h₂ := Int.floor_le (Real.log v)
  rw [h] at h₁; linarith

lemma fiber_bound (K : Type*) [Field K] [NumberField K] : ∃ C : ℕ, ∀ (F : Finset (𝓞 K)) (y : 𝓞 K), y ≠ 0 →
    (∀ x ∈ F, y ∣ x ∧ ∀ φ : K →+* ℂ, ‖φ (x : K)‖ / ‖φ (y : K)‖ ≤ Real.exp 1) → F.card ≤ C := by
  classical
  let s := (Embeddings.finite_of_norm_le K ℂ (Real.exp 1)).toFinset
  refine ⟨s.card, fun F y hy hF => ?_⟩
  have hy' : (y : K) ≠ 0 := by exact_mod_cast hy
  apply Finset.card_le_card_of_injOn (fun x : 𝓞 K => (x : K) / y)
  · intro x hx
    obtain ⟨⟨u, hu⟩, h⟩ := hF x hx
    have hh : (x : K) / y = (u : K) := by rw [hu]; push_cast; field_simp
    change _ ∈ s
    refine (Set.Finite.mem_toFinset _).mpr ⟨?_, fun φ => by simpa only [map_div₀, norm_div] using h φ⟩
    change IsIntegral ℤ ((x:K)/y); rw [hh]; exact u.property
  · intro x hx z hz he
    exact Subtype.ext ((div_left_inj' hy').mp he)

lemma gen_cell (K : Type*) [Field K] [NumberField K] : ∃ C : ℕ, ∀ (F : Finset (𝓞 K)),
    (∀ x ∈ F, x ≠ 0) → (∀ x ∈ F, ∀ y ∈ F, Ideal.span {x} = Ideal.span {y} ∧ ∀ φ : K →+* ℂ, ⌊Real.log ‖φ (x : K)‖⌋ = ⌊Real.log ‖φ (y : K)‖⌋) → F.card ≤ C := by
  classical
  obtain ⟨C, hC⟩ := fiber_bound K
  refine ⟨C, fun F hn h => ?_⟩
  obtain hF | ⟨y, hy⟩ := F.eq_empty_or_nonempty
  · simp [hF]
  apply hC F y (hn _ hy)
  intro x hx
  obtain ⟨hid, hlog⟩ := h x hx y hy
  refine ⟨Ideal.span_singleton_le_span_singleton.mp hid.le, fun φ => same_bin _ _ ?_ ?_ (hlog _)⟩
  · exact norm_pos_iff.mpr ((map_ne_zero φ).mpr (by exact_mod_cast hn x hx))
  · exact norm_pos_iff.mpr ((map_ne_zero φ).mpr (by exact_mod_cast hn y hy))

lemma bin_box {H : ℝ} (hH : 0 ≤ H) (x : 𝓞 K) (hx : x ≠ 0) (h : ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ Real.exp H) :
    let d := Fintype.card (K →+* ℂ)
    ∀ φ : K →+* ℂ, ⌊Real.log ‖φ (x : K)‖⌋ ∈ Finset.Icc (-((d:ℤ)+1) * ⌈H⌉ - 1) ⌈H⌉ := by
  classical
  intro d φ
  let f (φ : K →+* ℂ) := Real.log ‖φ (x : K)‖
  have hp (φ : K →+* ℂ) : 0 < ‖φ (x : K)‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr (by exact_mod_cast hx))
  have hle (φ) : f φ ≤ H := (Real.log_le_iff_le_exp (hp φ)).mpr (h φ)
  have hn : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using hx
  have hs : 0 ≤ ∑ i, f i := by
    rw [← Real.log_prod (fun i _ => (hp i).ne'), ← norm_formula]
    apply Real.log_nonneg; exact_mod_cast Nat.pos_of_ne_zero hn
  have hl := log_bound f hH hs hle φ
  have hceil := Int.le_ceil H
  rw [Finset.mem_Icc]; constructor
  · apply Int.le_floor.mpr
    push_cast
    change -(d * H) ≤ f φ at hl
    change _ ≤ f φ
    nlinarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) d)]
  · exact_mod_cast (Int.floor_le (f φ)).trans ((hle φ).trans hceil)

lemma bins_count (F : Finset (𝓞 K)) {H : ℝ} (hH : 1 ≤ H) :
    let d := Fintype.card (K →+* ℂ)
    (∀ x ∈ F, ∀ φ : K →+* ℂ, ⌊Real.log ‖φ (x : K)‖⌋ ∈ Finset.Icc (-((d : ℤ)+1) * ⌈H⌉ - 1) ⌈H⌉) →
    ((F.image (fun (x : 𝓞 K) (φ : K →+* ℂ) => ⌊Real.log ‖φ (x : K)‖⌋)).card : ℝ) ≤ ((d + 4 : ℝ) * (2*H))^d := by
  classical
  intro d hb
  let B := Finset.Icc (-((d:ℤ)+1) * ⌈H⌉ - 1) ⌈H⌉
  let a (x : 𝓞 K) (φ : K →+* ℂ) := ⌊Real.log ‖φ (x : K)‖⌋
  let g (z : F.image a) (φ : K →+* ℂ) : B := ⟨z.val φ, by obtain ⟨x, hx, he⟩ := Finset.mem_image.mp z.2; rw [← he]; exact hb x hx φ⟩
  have hg : Function.Injective g := fun z w he => Subtype.ext (funext (fun φ => congrArg Subtype.val (congrFun he φ)))
  have hnat : (F.image a).card ≤ B.card^d := by simpa [d] using Fintype.card_le_of_injective g hg
  change ((F.image a).card : ℝ) ≤ _
  refine (Nat.cast_le.mpr hnat).trans ?_
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  have ht := Int.ceil_lt_add_one H
  have he := Int.le_ceil H
  have h0 : 0 ≤ ⌈H⌉ := Int.ceil_nonneg (by linarith)
  have hB : (B.card : ℤ) = (d+2 : ℤ)*⌈H⌉ + 2 := by
    simp only [B, Int.card_Icc]
    rw [Int.toNat_of_nonneg (by nlinarith [mul_nonneg (Int.natCast_nonneg d) h0])]; ring
  have hB' : (B.card : ℝ) = (d+2 : ℝ)*(⌈H⌉:ℤ) + 2 := by exact_mod_cast hB
  rw [hB']; nlinarith [mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α := ℝ) d), mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) d)]

lemma generators (K : Type*) [Field K] [NumberField K] : ∃ C : ℕ, ∀ (F : Finset (𝓞 K)) (H : ℝ), 1 ≤ H → (∀ x ∈ F, x ≠ 0 ∧ ∀ φ : K →+* ℂ, ‖φ (x:K)‖ ≤ Real.exp H) → (F.card:ℝ) ≤ (F.image (fun x => Ideal.span {x})).card * (C * H^(Fintype.card (K →+* ℂ))) := by
  classical
  let d := Fintype.card (K →+* ℂ)
  obtain ⟨C,hC⟩ := gen_cell K
  refine ⟨C*((d+4)*2)^d, fun F H hH hF => ?_⟩
  let g (x : 𝓞 K) (φ : K →+* ℂ) := ⌊Real.log ‖φ (x:K)‖⌋
  let f (x : 𝓞 K) := (Ideal.span {x}, g x)
  let T := F.image (fun x => Ideal.span {x}) ×ˢ F.image g
  have hm : ∀ x ∈ F, f x ∈ T := fun x hx => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  have hcard : F.card ≤ ((F.image (fun x => Ideal.span {x})).card * (F.image g).card) * C := calc
    _ = ∑ y ∈ T, (F.filter (fun x => f x = y)).card := Finset.card_eq_sum_card_fiberwise hm
    _ ≤ ∑ y ∈ T, C := by
      apply Finset.sum_le_sum; intro y _
      apply hC _ (fun x hx => (hF _ (Finset.mem_filter.mp hx).1).1)
      intro x hx z hz
      have he := Prod.mk.inj (show f x = f z from ((Finset.mem_filter.mp hx).2).trans (Finset.mem_filter.mp hz).2.symm)
      exact ⟨he.1, congrFun he.2⟩
    _ = _ := by simp [T]
  have hb := bins_count F hH (fun x hx => bin_box (by linarith) x (hF x hx).1 (hF x hx).2)
  change ((F.image g).card:ℝ) ≤ _ at hb
  have hc := Nat.cast_le (α := ℝ).mpr hcard
  push_cast at hc ⊢
  refine hc.trans ?_
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (Nat.cast_nonneg C)
    _ = _ := by simp only [d, mul_pow]; ring

lemma absorb {D m : ℕ} {C a e : ℝ} (hm : 0 < m) (hae : a < e*m) :
    ∀ᶠ H : ℝ in atTop, ∀ N : ℕ, (N : ℝ)^m ≤ C * (H^D * Real.exp (a*H)) → (N : ℝ) ≤ Real.exp (e*H) := by
  have he : 0 < e*m - a := by linarith
  have hlim := (tendsto_exp_mul_div_rpow_atTop (D:ℝ) _ he).eventually_ge_atTop C
  filter_upwards [hlim, eventually_gt_atTop (0:ℝ)] with H h hH N hN
  rw [Real.rpow_natCast, le_div_iff₀ (pow_pos hH _)] at h
  apply le_of_pow_le_pow_left₀ hm.ne' (Real.exp_pos _).le
  rw [← Real.exp_nat_mul]
  calc
    _ ≤ (C * H^D) * Real.exp (a*H) := by rwa [mul_assoc]
    _ ≤ Real.exp ((e*m-a)*H) * Real.exp (a*H) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma field_est (K : Type*) [Field K] [NumberField K] {e : ℝ} (he : 0 < e) :
    ∀ᶠ H : ℝ in atTop, ∀ (t : 𝓞 K), t ≠ 0 → (∀ φ : K →+* ℂ, ‖φ (t : K)‖ ≤ Real.exp (2*H)) →
      ∀ (F : Finset (𝓞 K)), (∀ x ∈ F, x ∣ t ∧ ∀ φ : K →+* ℂ, ‖φ (x:K)‖ ≤ Real.exp H) → (F.card:ℝ) ≤ Real.exp (e*H) := by
  classical
  let d := Fintype.card (K →+* ℂ)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*d/e : ℝ)
  have hme : (2*d:ℝ) < e*m := by rw [mul_comm e]; exact (div_lt_iff₀ he).mp hm
  have hm' : 0 < m := by exact_mod_cast (lt_of_le_of_lt (by positivity : (0:ℝ) ≤ 2*d/e) hm)
  obtain ⟨A,hA⟩ := ideal_count K m hm'
  obtain ⟨B,hB⟩ := generators K
  filter_upwards [absorb (C := (A:ℝ)*B^m) (D := d*m) hm' hme, eventually_ge_atTop (1:ℝ)] with H h hH
  intro t ht hT F hF
  apply h
  let I := Ideal.span {t}
  let J := F.image (fun x => Ideal.span {x})
  have hg := hB F H hH (fun x hx => ⟨ne_zero_of_dvd_ne_zero ht (hF _ hx).1, (hF _ hx).2⟩)
  have hI : I ≠ 0 := by simpa [I] using ht
  have hi := hA I hI J (by rintro _ hj; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj; exact Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr (hF x hx).1))
  have hN : (Ideal.absNorm I:ℝ) ≤ Real.exp (2*d*H) := by
    change (Ideal.absNorm (Ideal.span {t}):ℝ) ≤ _
    rw [norm_formula]
    calc
      _ ≤ ∏ _φ : K →+* ℂ, Real.exp (2*H) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun φ _ => hT φ)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]; congr 1; dsimp [d]; ring
  have hi' : (J.card:ℝ)^m ≤ A*Real.exp (2*d*H) := (show (J.card:ℝ)^m ≤ A * (Ideal.absNorm I:ℝ) by exact_mod_cast hi).trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
  calc
    _ ≤ ((J.card:ℝ)* (B * H^d))^m := pow_le_pow_left₀ (by positivity) hg _
    _ = (J.card:ℝ)^m * ((B:ℝ)^m * H^(d*m)) := by rw [mul_pow, mul_pow, pow_mul]
    _ ≤ (A*Real.exp (2*d*H)) * ((B:ℝ)^m * H^(d*m)) := by gcongr
    _ = _ := by ring
end NumberFields

abbrev lc {k : ℕ} {R : Type*} [CommRing R] (a : Fin k → R) (v : Fin k → ℤ) : R := ∑ i, (v i : R)*a i

def Good {k : ℕ} {R : Type*} [CommRing R] (a b : Fin k → R) (e H : ℝ) : Prop := by
  classical
  exact ∀ t : R, t ≠ 0 → ∀ F : Finset (Fin k → ℤ), (∀ v ∈ F, (∀ i, |(v i:ℝ)| ≤ Real.exp H) ∧ lc a v * lc b v = t) → ((F.image (lc a)).card:ℝ) ≤ Real.exp (e*H)

lemma denom {K : Type*} [Field K] [NumberField K] {k : ℕ} (a : Fin k → K) :
    ∃ D : K, D ≠ 0 ∧ ∃ c : Fin k → 𝓞 K, ∀ v : Fin k → ℤ, ((lc c v : 𝓞 K) : K) = D * lc a v := by
  classical
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) a
  choose c hc using h
  refine ⟨(D.val : K), ?_, c, fun v => ?_⟩
  · exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp D.2
  · change ∀ i, (c i : K) = (D.val : K) * a i at hc
    simp [lc, Finset.mul_sum, hc, mul_left_comm]

lemma arch_bound {K : Type*} [Field K] [NumberField K] {k : ℕ} (c : Fin k → 𝓞 K) :
    ∀ᶠ H : ℝ in atTop, ∀ v : Fin k → ℤ, (∀ i, |(v i:ℝ)| ≤ Real.exp H) → ∀ φ : K →+* ℂ, ‖φ ((lc c v : 𝓞 K) : K)‖ ≤ Real.exp (2*H) := by
  classical
  let f (φ : K →+* ℂ) := ∑ i, ‖φ (c i : K)‖
  let C := ∑ φ, f φ
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop C] with H hH
  intro v hv φ
  have hφ : f φ ≤ C := Finset.single_le_sum (f := f) (by intros; dsimp [f]; positivity) (Finset.mem_univ φ)
  calc
    _ = ‖∑ i, (v i:ℂ) * φ (c i : K)‖ := by simp [lc]
    _ ≤ ∑ i, ‖(v i:ℂ) * φ (c i : K)‖ := norm_sum_le ..
    _ ≤ ∑ i, Real.exp H * ‖φ (c i : K)‖ := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_mul]; gcongr; simpa using hv i
    _ = Real.exp H * f φ := (Finset.mul_sum ..).symm
    _ ≤ Real.exp H * Real.exp H := by gcongr; exact hφ.trans hH
    _ = _ := by rw [← Real.exp_add, two_mul]

lemma field_good {K : Type*} [Field K] [NumberField K] {k : ℕ} (a b : Fin k → K) {e : ℝ} (he : 0 < e) : ∀ᶠ H in atTop, Good a b e H := by
  classical
  obtain ⟨D,hD,c,hc⟩ := denom a
  obtain ⟨E,hE,d,hd⟩ := denom b
  have ht : Tendsto (fun H : ℝ => 2*H) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (field_est K (e := e/2) (by positivity)), arch_bound c, arch_bound d] with H h A B
  intro t htn F hF
  rcases F.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp [(Real.exp_pos _).le]
  let u := lc c v₀ * lc d v₀
  have huv (v) (hv : v ∈ F) : ((lc c v * lc d v : 𝓞 K) : K) = (D*E)*t := by
    change ((lc c v : 𝓞 K) : K) * ((lc d v : 𝓞 K) : K) = _
    rw [hc, hd, ← (hF v hv).2]; ring
  have hu : u ≠ 0 := by
    intro hh
    have hzero := congrArg (fun x : 𝓞 K => (x : K)) hh
    change ((lc c v₀ * lc d v₀ : 𝓞 K) : K) = 0 at hzero
    rw [huv v₀ hv₀] at hzero
    exact mul_ne_zero (mul_ne_zero hD hE) htn hzero
  have hr := h u hu (fun φ => by
    change ‖φ (((lc c v₀:𝓞 K):K)*((lc d v₀:𝓞 K):K))‖ ≤ _
    rw [map_mul, norm_mul, two_mul (2*H), Real.exp_add]
    exact mul_le_mul (A _ (hF _ hv₀).1 _) (B _ (hF _ hv₀).1 _) (norm_nonneg _) (Real.exp_pos _).le) (F.image (lc c)) (by
      intro x hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨⟨lc d v, Subtype.ext ((huv v₀ hv₀).trans (huv v hv).symm)⟩, A _ (hF _ hv).1⟩)
  have hinj : Function.Injective (D * ·) := fun _ _ h => mul_left_cancel₀ hD h
  have heq : (F.image (lc a)).card ≤ (F.image (lc c)).card := by
    rw [← Finset.card_image_of_injective _ hinj, Finset.image_image]
    have hh : (D * ·) ∘ lc a = ((↑) : 𝓞 K → K) ∘ lc c := funext (fun v => (hc v).symm)
    rw [hh, ← Finset.image_image]; exact Finset.card_image_le
  exact ((Nat.cast_le.mpr heq).trans hr).trans_eq (by congr 1; ring)

lemma map_lc {k : ℕ} {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (a : Fin k → A) (v : Fin k → ℤ) : f (lc a v) = lc (f ∘ a) v := by simp [lc]

section Specialize
variable {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]

lemma max_detect (x : A) (hx : x ≠ 0) : ∃ m : MaximalSpectrum A, x ∉ m.asIdeal := by
  classical
  have hJ := isJacobsonRing_iff_prime_eq.mp (isJacobsonRing_of_finiteType (A := ℚ) (B := A)) (⊥ : Ideal A) (by infer_instance)
  by_contra! h
  apply hx
  have hmem : x ∈ (⊥ : Ideal A).jacobson := by
    apply Submodule.mem_sInf.mpr; intro I hI; exact h ⟨I, hI.2⟩
  simpa [hJ] using hmem

lemma finite_detect (W : Submodule ℚ A) [Module.Finite ℚ W] : ∃ s : Finset (MaximalSpectrum A), ∀ x ∈ W, x ≠ 0 → ∃ m ∈ s, x ∉ m.asIdeal := by
  classical
  let K (m : MaximalSpectrum A) : Submodule ℚ W := (m.asIdeal.restrictScalars ℚ).comap W.subtype
  obtain ⟨s, hs⟩ := Finset.exists_inf_le K
  refine ⟨s, fun x hx hn => ?_⟩
  by_contra! h
  obtain ⟨m, hm⟩ := max_detect x hn
  apply hm
  suffices (⟨x, hx⟩ : W) ∈ s.inf K from hs m this
  simpa [Submodule.mem_finsetInf, K] using h

lemma lc_mem {k : ℕ} (a : Fin k → A) (v : Fin k → ℤ) : lc a v ∈ Submodule.span ℚ (Set.range a) := by
  apply Submodule.sum_mem; intro i _
  simpa [Algebra.smul_def] using (Submodule.span ℚ (Set.range a)).smul_mem ((v i : ℤ) : ℚ) (Submodule.subset_span (Set.mem_range_self i))

lemma detect_triple {k : ℕ} (a b : Fin k → A) : ∃ s : Finset (MaximalSpectrum A), ∀ v w z : Fin k → ℤ, let t := lc a v * lc b v; t ≠ 0 → lc a w ≠ lc a z → ∃ m ∈ s, t ∉ m.asIdeal ∧ lc a w - lc a z ∉ m.asIdeal := by
  classical
  let X := Submodule.span ℚ (Set.range a)
  let Y := Submodule.span ℚ (Set.range b)
  have hx : X.FG := Submodule.fg_span (Set.finite_range _)
  have hy : Y.FG := Submodule.fg_span (Set.finite_range _)
  letI := Module.Finite.of_fg ((hx.mul hy).mul hx)
  obtain ⟨s,hs⟩ := finite_detect (X*Y*X)
  refine ⟨s, ?_⟩; intro v w z t ht hwz
  have h := hs (t * (lc a w - lc a z)) (Submodule.mul_mem_mul (Submodule.mul_mem_mul (lc_mem a v) (lc_mem b v)) (X.sub_mem (lc_mem a w) (lc_mem a z))) (mul_ne_zero ht (sub_ne_zero.mpr hwz))
  obtain ⟨m,hm,hn⟩ := h
  exact ⟨m,hm,fun h => hn (Ideal.mul_mem_right _ _ h), fun h => hn (Ideal.mul_mem_left _ _ h)⟩

lemma fg_good {k : ℕ} (a b : Fin k → A) {e : ℝ} (he : 0 < e) : ∀ᶠ H in atTop, Good a b e H := by
  classical
  obtain ⟨s,hs⟩ := detect_triple a b
  let u := e / (s.card + 1)
  have hu : 0 < u := by dsimp [u]; positivity
  let f (m : MaximalSpectrum A) := Ideal.Quotient.mk m.asIdeal
  have hq (m : MaximalSpectrum A) : ∀ᶠ H in atTop, Good (f m ∘ a) (f m ∘ b) u H := by
    letI := Ideal.Quotient.field m.asIdeal
    letI := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m.asIdeal)
    letI := NumberField.of_module_finite ℚ (A ⧸ m.asIdeal)
    exact field_good _ _ hu
  filter_upwards [(s.eventually_all).mpr (fun m _ => hq m), eventually_ge_atTop (0:ℝ)] with H hall hH
  intro t ht F hF
  obtain hem | ⟨v₀,h₀⟩ := F.eq_empty_or_nonempty
  · simp [hem, (Real.exp_pos _).le]
  let T := s.filter (fun m => f m t ≠ 0)
  let P (m : MaximalSpectrum A) := F.image (lc (f m ∘ a))
  let g (z : F.image (lc a)) (m : T) : P m := ⟨f m z, by
    obtain ⟨w,hw,hwz⟩ := Finset.mem_image.mp z.2
    rw [← hwz, map_lc]; exact Finset.mem_image_of_mem _ hw⟩
  have hg : Function.Injective g := by
    intro x y heq; apply Subtype.ext
    obtain ⟨w,hw,hwx⟩ := Finset.mem_image.mp x.2
    obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp y.2
    rw [← hwx, ← hzy]; by_contra hn
    obtain ⟨m,hm,hmt,hmz⟩ := hs v₀ w z (by rwa [(hF _ h₀).2]) hn
    rw [(hF _ h₀).2] at hmt
    have hmT : m ∈ T := Finset.mem_filter.mpr ⟨hm, Ideal.Quotient.eq_zero_iff_mem.not.mpr hmt⟩
    have eq := congrArg Subtype.val (congrFun heq ⟨m,hmT⟩)
    change f m x.val = f m y.val at eq
    exact hmz (Ideal.Quotient.eq.mp (hwx ▸ hzy ▸ eq))
  have hc : (F.image (lc a)).card ≤ ∏ m : T, (P m).card := by simpa [Fintype.card_pi] using Fintype.card_le_of_injective g hg
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  calc
    _ ≤ ∏ _m : T, Real.exp (u*H) := by
      apply Finset.prod_le_prod (by intros; positivity); intro m _
      have hm := Finset.mem_filter.mp m.2
      exact hall m hm.1 (f m t) hm.2 F (fun v hv => ⟨(hF v hv).1, by rw [← map_lc, ← map_lc, ← map_mul, (hF v hv).2]⟩)
    _ ≤ Real.exp (e*H) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hc' : (T.card:ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le _ _
      have hu' : u*(s.card+1) = e := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right (show (T.card:ℝ)*u ≤ e by nlinarith [mul_le_mul_of_nonneg_right hc' hu.le]) hH]
end Specialize

lemma complex_good {k : ℕ} (a b : Fin k → ℂ) {e : ℝ} (he : 0 < e) : ∀ᶠ H in atTop, Good a b e H := by
  classical
  let S := Set.range a ∪ Set.range b
  let A := Algebra.adjoin ℚ S
  letI : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite ((Set.finite_range a).union (Set.finite_range b))
  let c (i) : A := ⟨a i, Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self i))⟩
  let d (i) : A := ⟨b i, Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self i))⟩
  have hc (v) : (lc c v : A).val = lc a v := by simp [lc, c]
  have hd (v) : (lc d v : A).val = lc b v := by simp [lc, d]
  filter_upwards [fg_good c d he] with H h
  intro t ht F hF
  obtain hem | ⟨v₀,h₀⟩ := F.eq_empty_or_nonempty
  · simp [hem, (Real.exp_pos _).le]
  let T := lc c v₀ * lc d v₀
  have hT : T.val = t := by change (lc c v₀ : A).val * (lc d v₀ : A).val = t; rw [hc,hd]; exact (hF _ h₀).2
  have hT' : T ≠ 0 := fun he => ht (hT ▸ congrArg Subtype.val he)
  have hres := h T hT' F (fun v hv => ⟨(hF _ hv).1, Subtype.ext (by change (lc c v : A).val * (lc d v : A).val = _; rw [hc, hd, hT]; exact (hF _ hv).2)⟩)
  have hh : lc a = Subtype.val ∘ lc c := funext (fun v => (hc v).symm)
  rw [hh, ← Finset.image_image, Finset.card_image_of_injective _ Subtype.val_injective]
  convert! hres using 1 <;> congr!

lemma coords_aux {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {k : ℕ}
    (p : Seminorm ℝ V) (hp : ∀ x, p x = 0 → x = 0) (P : Fin k → V →ₗ[ℝ] ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x i, |P i x| ≤ C * p x := by
  let q : AddGroupNorm V := { p.toAddGroupSeminorm with eq_zero_of_map_eq_zero' := hp }
  letI : NormedAddCommGroup V := q.toNormedAddCommGroup
  letI : NormedSpace ℝ V := { norm_smul_le := fun r x => (map_smul_eq_mul p r x).le }
  let f (i : Fin k) : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (P i)
  refine ⟨∑ i, ‖f i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun x i => ?_⟩
  exact (f i |>.le_opNorm x).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => ‖f j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) (apply_nonneg p x))

lemma repr_plane {k : ℕ} (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ a : Fin k → ℂ, ∀ v : Fin k → ℤ, lc a v = Complex.orthonormalBasisOneI.repr.symm (π (fun i => (v i : ℝ))) := by
  classical
  let P := Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.toLinearMap.comp π
  refine ⟨fun i => P (Pi.single i 1), fun v => ?_⟩
  have h : (fun i => (v i : ℝ)) = ∑ i, (v i : ℝ) • Pi.single i 1 := by ext j; simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply]
  change _ = P _
  rw [h, map_sum]; simp [lc, Complex.real_smul]

lemma geom_count {k : ℕ} (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p : Seminorm ℝ (Fin k → ℝ)) (hp : ∀ x, p x = 0 → x = 0)
    (hi : Function.Injective (fun v : Fin k → ℤ => π (fun i => (v i:ℝ))))
    {e : ℝ} (he : 0 < e) : ∀ᶠ S : ℝ in atTop, (maxMultiplicity π p S:ℝ) ≤ S^e := by
  classical
  obtain ⟨a,ha⟩ := repr_plane π
  obtain ⟨C,hC,hP⟩ := coords_aux p hp (fun i => LinearMap.proj i)
  have hinj : Function.Injective (lc a) := by intro v w he; rw [ha, ha] at he; exact hi (Complex.orthonormalBasisOneI.repr.symm.injective he)
  have hlim : Tendsto (fun S : ℝ => 2 * Real.log S) atTop atTop := Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [hlim.eventually (complex_good a (star ∘ a) (e := e/2) (by positivity)), eventually_gt_atTop (1:ℝ), eventually_ge_atTop C] with S h hS hCS
  have hpos : 0 < S := by linarith
  have hpow : Real.exp (e/2*(2*Real.log S)) = S^e := by rw [Real.rpow_def_of_pos hpos]; congr 1; ring
  let T (r : NNReal) := {v : Fin k → ℤ | p (fun i => (v i:ℝ)) ≤ S ∧ ‖π (fun i => (v i:ℝ))‖ = (r:ℝ)}
  have hb {r} {v} (hv : v ∈ T r) (i) : |(v i:ℝ)| ≤ Real.exp (2*Real.log S) := by
    rw [two_mul, Real.exp_add, Real.exp_log hpos]
    exact (hP _ i).trans ((mul_le_mul_of_nonneg_left hv.1 hC).trans (mul_le_mul_of_nonneg_right hCS hpos.le))
  have hfin (r) : (T r).Finite := by
    let N : ℤ := ⌈Real.exp (2*Real.log S)⌉
    apply (Set.Finite.pi' (fun _ : Fin k => Set.finite_Icc (-N) N)).subset
    intro v hv i
    have hle := (hb hv i).trans (Int.le_ceil _)
    exact_mod_cast abs_le.mp hle
  have hcard (r) : ((T r).ncard:ℝ) ≤ S^e := by
    rw [Set.ncard_eq_toFinset_card _ (hfin r)]
    let F := (hfin r).toFinset
    by_cases hr : (r:ℝ) = 0
    · have hsub : F ⊆ {0} := by
        intro v hv
        have hh := ((hfin r).mem_toFinset.mp hv).2
        rw [hr, norm_eq_zero] at hh
        have hzero : π (fun i => ((0 : Fin k → ℤ) i : ℝ)) = 0 := by simp; exact map_zero π
        exact Finset.mem_singleton.mpr (hi (hh.trans hzero.symm))
      exact (show (F.card:ℝ) ≤ 1 by exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)).trans (Real.one_le_rpow hS.le he.le)
    · have h' := h ((r:ℂ)^2) (pow_ne_zero _ (by exact_mod_cast hr)) F (by
        intro v hv
        have hv' := (hfin r).mem_toFinset.mp hv
        refine ⟨hb hv', ?_⟩
        have hstar : lc (star ∘ a) v = starRingEnd ℂ (lc a v) := by simp [lc, mul_comm]
        rw [hstar, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha, LinearIsometryEquiv.norm_map, hv'.2]; push_cast; rfl)
      simpa only [Finset.card_image_of_injective _ hinj, hpow] using h'
  unfold maxMultiplicity
  apply (Nat.le_floor_iff (Real.rpow_nonneg hpos.le e)).mp
  apply ciSup_le
  intro r
  exact (Nat.le_floor_iff (Real.rpow_nonneg hpos.le e)).mpr (hcard r)

lemma limsup_of_power_estimate (m : ℝ → ℕ) (h : ∀ e : ℝ, 0 < e → ∀ᶠ S : ℝ in atTop, (m S : ℝ) ≤ S ^ e) :
    limsup (fun S : ℝ => Real.log (m S : ℝ) / Real.log S) atTop ≤ 0 := by
  apply le_of_forall_gt
  intro e he
  obtain ⟨d, hd, hde⟩ := exists_between he
  apply lt_of_le_of_lt _ hde
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_eventually_le (atTop : Filter ℝ) (x := 0)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with S hS
    apply div_nonneg _ (Real.log_pos hS).le
    cases hm : m S with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
  · filter_upwards [h d hd, eventually_gt_atTop (1 : ℝ)] with S hM hS
    apply (div_le_iff₀ (Real.log_pos hS)).mpr
    by_cases hm : m S = 0
    · simp [hm, (mul_pos hd (Real.log_pos hS)).le]
    have hlog := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) hM
    rwa [Real.log_rpow (by linarith : 0 < S)] at hlog
end CC

theorem OMA.solution : type_of% @OMA.S_mo_511552.main := by
  rintro ⟨k, π, p, -, hi, hp, h⟩
  exact h.not_ge (CC.limsup_of_power_estimate _ (fun _ he => CC.geom_count π p hp hi he))