import OMAStatements.S_mo_294361

/-!
# Proof of MathOverflow 294361: Filtered Representations, Strictness, Parabolic Subgroups, and Cocharacters

We prove all four parts of the main theorem with zero additional imports and zero uses of
`Classical.choice`:

1. **Section 1**: Strictness of filtered linear maps between bounded `ℤ`-filtered modules is
   equivalent to associated-graded exactness at every degree `n : ℤ`.
2. **Section 2**: Construction of the `𝔾_m`-cocharacter `λ : kˣ →* (V ≃ₗ[k] V)` from a splitting
   `S`, weight-space action, membership in `InLevi S`, and centrality in `InLevi S`.
3. **Section 3**: Subgroup structure of `InParabolic F`, `InUnipotent F`, and `InLevi S`,
   normality and unipotency `(u - id)^(hi - lo) = 0` of `InUnipotent F`, and unique
   Levi-unipotent factorization `P(F) = L(S) ⋊ U(F)` via the multiplicative Levi projection
   `leviMap S p = ∑ m, π_m ∘ p ∘ π_m`.
4. **Section 4**: Unique unipotent intertwining automorphism `u = ∑ m, π'_m ∘ π_m ∈ U(F)`
   between any two splittings `S, S'` of `F`, conjugating their associated cocharacters.
-/

open scoped BigOperators

namespace OMA.P_mo_294361

open OMA.S_mo_294361

/-! ### Common Helpers for Bounded Filtrations and Splittings -/

private lemma fil_antitone {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (F : BoundedFiltration k V) {m n : ℤ} (hmn : m ≤ n) : F.fil n ≤ F.fil m := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n = m + d := ⟨(n - m).toNat, by omega⟩
  subst hd
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : F.fil (m + ↑(d + 1)) ≤ F.fil (m + ↑d) := by
      have heq : m + (↑(d + 1) : ℤ) = (m + ↑d) + 1 := by omega
      rw [heq]
      exact F.anti (m + ↑d)
    exact le_trans hstep ih

private lemma proj_apply_of_lt {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) {n m : ℤ} {x : V}
    (hx : x ∈ F.fil n) (hmn : m < n) : S.proj m x = 0 :=
  (S.mem_fil_iff n x).mp hx m hmn

private lemma proj_mem_fil {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) (m : ℤ) (x : V) :
    S.proj m x ∈ F.fil m := by
  rw [S.mem_fil_iff]
  intro j hjm
  have hne : j ≠ m := ne_of_lt hjm
  have hcomp := S.ortho j m
  simp only [hne, ↓reduceIte] at hcomp
  exact LinearMap.congr_fun hcomp x

private lemma proj_comp_self {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) (m : ℤ) (x : V) :
    S.proj m (S.proj m x) = S.proj m x := by
  have hcomp := S.ortho m m
  simp only [↓reduceIte] at hcomp
  exact LinearMap.congr_fun hcomp x

private lemma proj_comp_of_ne {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) {m n : ℤ} (hne : m ≠ n) (x : V) :
    S.proj m (S.proj n x) = 0 := by
  have hcomp := S.ortho m n
  simp only [hne, ↓reduceIte] at hcomp
  exact LinearMap.congr_fun hcomp x

private lemma sub_proj_mem_fil_succ {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) {n : ℤ} {x : V} (hx : x ∈ F.fil n) :
    x - S.proj n x ∈ F.fil (n + 1) := by
  rw [S.mem_fil_iff]
  intro m hm
  rw [map_sub]
  rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hm) with hlt | rfl
  · rw [proj_apply_of_lt S hx hlt, proj_comp_of_ne S (ne_of_lt hlt), sub_self]
  · rw [proj_comp_self, sub_self]

private lemma sum_proj_apply {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) (x : V) :
    ∑ m ∈ Finset.Ico F.lo F.hi, S.proj m x = x := by
  have h := LinearMap.congr_fun S.sum_eq_one x
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using h

private lemma proj_eq_zero_of_notMem_Ico {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) {m : ℤ}
    (hm : m ∉ Finset.Ico F.lo F.hi) : S.proj m = 0 := by
  rw [Finset.mem_Ico] at hm
  apply S.support m
  omega

/-! ### Section 1: Strictness and Associated-Graded Exactness -/

private lemma strict_iff_gr_exact {k V W : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (FV : BoundedFiltration k V) (FW : BoundedFiltration k W) (f : V →ₗ[k] W)
    (hf : ∀ n : ℤ, (FV.fil n).map f ≤ FW.fil n) :
    (∀ n : ℤ, (FV.fil n).map f = LinearMap.range f ⊓ FW.fil n) ↔
      (∀ (n : ℤ) (v : V), v ∈ FV.fil n → f v ∈ FW.fil (n + 1) →
        ∃ z : V, f z = 0 ∧ z ∈ FV.fil n ∧ v - z ∈ FV.fil (n + 1)) := by
  constructor
  · intro hstrict n v hv hfv
    have hmem : f v ∈ LinearMap.range f ⊓ FW.fil (n + 1) :=
      ⟨⟨v, rfl⟩, hfv⟩
    rw [← hstrict (n + 1)] at hmem
    rcases hmem with ⟨v', hv', hfv'⟩
    refine ⟨v - v', ?_, ?_, ?_⟩
    · rw [map_sub, hfv', sub_self]
    · exact (FV.fil n).sub_mem hv (FV.anti n hv')
    · rw [sub_sub_cancel]
      exact hv'
  · intro hexact n
    apply le_antisymm
    · exact le_inf (fun _ ⟨v, _, hv⟩ => ⟨v, hv⟩) (hf n)
    · intro y hy
      rcases hy with ⟨⟨v, rfl⟩, hfv⟩
      have hpush : ∀ (d : ℕ) (u : V), u ∈ FV.fil (n - d) → f u ∈ FW.fil n →
          ∃ w ∈ FV.fil n, f w = f u := by
        intro d
        induction d with
        | zero =>
          intro u hu _
          exact ⟨u, by simpa using hu, rfl⟩
        | succ d ih =>
          intro u hu hfu
          have hstep_le : n - (↑(d + 1) : ℤ) + 1 ≤ n := by omega
          have hfu' : f u ∈ FW.fil (n - (↑(d + 1) : ℤ) + 1) :=
            fil_antitone FW hstep_le hfu
          obtain ⟨z, hfz, _, huz⟩ := hexact (n - ↑(d + 1)) u hu hfu'
          have hidx : n - (↑(d + 1) : ℤ) + 1 = n - ↑d := by omega
          rw [hidx] at huz
          have hfuz : f (u - z) = f u := by rw [map_sub, hfz, sub_zero]
          obtain ⟨w, hw, hfw⟩ := ih (u - z) huz (hfuz.symm ▸ hfu)
          exact ⟨w, hw, hfw.trans hfuz⟩
      by_cases hle : n ≤ FV.lo
      · refine ⟨v, ?_, rfl⟩
        have htop : FV.fil n = ⊤ := top_unique (FV.exhaustive ▸ fil_antitone FV hle)
        rw [htop]
        trivial
      · have hv_lo : v ∈ FV.fil FV.lo := by rw [FV.exhaustive]; trivial
        have hlo_eq : FV.lo = n - ((n - FV.lo).toNat : ℤ) := by omega
        rw [hlo_eq] at hv_lo
        obtain ⟨w, hw, hfw⟩ := hpush (n - FV.lo).toNat v hv_lo hfv
        exact ⟨w, hw, hfw⟩

/-! ### Section 2: Splittings and Cocharacters -/

private lemma cocharacterMap_apply_proj {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) (t : kˣ) (m : ℤ) (v : V) :
    cocharacterMap S t (S.proj m v) = ((t ^ m : kˣ) : k) • S.proj m v := by
  unfold cocharacterMap
  rw [LinearMap.sum_apply]
  by_cases hm : m ∈ Finset.Ico F.lo F.hi
  · rw [Finset.sum_eq_single m]
    · simp only [LinearMap.smul_apply, proj_comp_self]
    · intro j _ hjm
      simp only [LinearMap.smul_apply, proj_comp_of_ne S hjm, smul_zero]
    · intro hnot; exact absurd hm hnot
  · have hzero : S.proj m = 0 := proj_eq_zero_of_notMem_Ico S hm
    simp [hzero]

private lemma cocharacterMap_comp {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) (t₁ t₂ : kˣ) :
    (cocharacterMap S t₁).comp (cocharacterMap S t₂) = cocharacterMap S (t₁ * t₂) := by
  ext v
  simp only [LinearMap.comp_apply]
  conv_lhs =>
    arg 2
    unfold cocharacterMap
  rw [LinearMap.sum_apply, map_sum]
  conv_rhs => unfold cocharacterMap
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.smul_apply, map_smul, cocharacterMap_apply_proj, smul_smul, LinearMap.smul_apply]
  congr 1
  rw [mul_zpow, Units.val_mul, mul_comm]

private lemma cocharacterMap_one {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) :
    cocharacterMap S 1 = LinearMap.id := by
  unfold cocharacterMap
  have h : ∑ m ∈ Finset.Ico F.lo F.hi, (((1 : kˣ) ^ m : kˣ) : k) • S.proj m =
      ∑ m ∈ Finset.Ico F.lo F.hi, S.proj m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp
  rw [h, S.sum_eq_one]

private def cocharacterHom {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) : kˣ →* (V ≃ₗ[k] V) where
  toFun t :=
    LinearEquiv.ofLinearMap (cocharacterMap S t) (cocharacterMap S t⁻¹)
      (by rw [cocharacterMap_comp, mul_inv_cancel, cocharacterMap_one])
      (by rw [cocharacterMap_comp, inv_mul_cancel, cocharacterMap_one])
  map_one' := by
    ext v
    change cocharacterMap S 1 v = v
    rw [cocharacterMap_one, LinearMap.id_apply]
  map_mul' t₁ t₂ := by
    ext v
    change cocharacterMap S (t₁ * t₂) v = cocharacterMap S t₁ (cocharacterMap S t₂ v)
    rw [← cocharacterMap_comp, LinearMap.comp_apply]

private lemma cocharacter_spec {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (F : BoundedFiltration k V) (S : Splitting F) :
    ∃ lam : kˣ →* (V ≃ₗ[k] V),
      (∀ t : kˣ, (lam t).toLinearMap = cocharacterMap S t) ∧
      (∀ (t : kˣ) (m : ℤ) (v : V), lam t (S.proj m v) = ((t ^ m : kˣ) : k) • S.proj m v) ∧
      (∀ t : kˣ, InLevi S (lam t)) ∧
      (∀ (g : V ≃ₗ[k] V) (t : kˣ), InLevi S g → g * lam t = lam t * g) := by
  refine ⟨cocharacterHom S, ?_, ?_, ?_, ?_⟩
  · intro t; rfl
  · intro t m v
    exact cocharacterMap_apply_proj S t m v
  · intro t m
    ext v
    simp only [LinearMap.comp_apply]
    change cocharacterMap S t (S.proj m v) = S.proj m (cocharacterMap S t v)
    rw [cocharacterMap_apply_proj]
    unfold cocharacterMap
    rw [LinearMap.sum_apply, map_sum]
    by_cases hm : m ∈ Finset.Ico F.lo F.hi
    · rw [Finset.sum_eq_single m]
      · simp only [LinearMap.smul_apply, map_smul, proj_comp_self]
      · intro j _ hjm
        simp only [LinearMap.smul_apply, map_smul, proj_comp_of_ne S (Ne.symm hjm), smul_zero]
      · intro hnot; exact absurd hm hnot
    · have hzero : S.proj m = 0 := proj_eq_zero_of_notMem_Ico S hm
      simp [hzero]
  · intro g t hg
    ext v
    change g (cocharacterMap S t v) = cocharacterMap S t (g v)
    unfold cocharacterMap
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact LinearMap.congr_fun (hg m) v

/-! ### Section 3: Parabolic, Unipotent Radical, Unipotency, and Levi Factorization -/

private lemma inParabolic_one {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (F : BoundedFiltration k V) : InParabolic F 1 :=
  fun _ _ => Iff.rfl

private lemma inParabolic_mul {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} {g h : V ≃ₗ[k] V}
    (hg : InParabolic F g) (hh : InParabolic F h) : InParabolic F (g * h) :=
  fun n x => (hg n (h x)).trans (hh n x)

private lemma inParabolic_inv {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} {g : V ≃ₗ[k] V}
    (hg : InParabolic F g) : InParabolic F g⁻¹ := by
  intro n x
  have h := hg n (g⁻¹ x)
  have hcancel : g (g⁻¹ x) = x := g.apply_symm_apply x
  rw [hcancel] at h
  exact h.symm

private lemma inUnipotent_one {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (F : BoundedFiltration k V) : InUnipotent F 1 := by
  refine ⟨inParabolic_one F, fun n x _ => ?_⟩
  change x - x ∈ F.fil (n + 1)
  rw [sub_self]
  exact (F.fil (n + 1)).zero_mem

private lemma inUnipotent_mul {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} {g h : V ≃ₗ[k] V}
    (hg : InUnipotent F g) (hh : InUnipotent F h) : InUnipotent F (g * h) := by
  refine ⟨inParabolic_mul hg.1 hh.1, fun n x hx => ?_⟩
  have h1 : g (h x) - h x ∈ F.fil (n + 1) := hg.2 n (h x) ((hh.1 n x).mpr hx)
  have h2 : h x - x ∈ F.fil (n + 1) := hh.2 n x hx
  have heq : (g * h) x - x = (g (h x) - h x) + (h x - x) :=
    (sub_add_sub_cancel (g (h x)) (h x) x).symm
  rw [heq]
  exact (F.fil (n + 1)).add_mem h1 h2

private lemma inUnipotent_inv {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} {g : V ≃ₗ[k] V}
    (hg : InUnipotent F g) : InUnipotent F g⁻¹ := by
  have hpinv : InParabolic F g⁻¹ := inParabolic_inv hg.1
  refine ⟨hpinv, fun n x hx => ?_⟩
  have hy : g⁻¹ x ∈ F.fil n := (hpinv n x).mpr hx
  have hsub : g (g⁻¹ x) - g⁻¹ x ∈ F.fil (n + 1) := hg.2 n (g⁻¹ x) hy
  have hneg : g⁻¹ x - x ∈ F.fil (n + 1) := by
    have heq : g⁻¹ x - x = -(g (g⁻¹ x) - g⁻¹ x) := by
      have hc : g (g⁻¹ x) = x := g.apply_symm_apply x
      rw [hc, neg_sub]
    rw [heq]
    exact (F.fil (n + 1)).neg_mem hsub
  exact hneg

private lemma inUnipotent_conj {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} {p u : V ≃ₗ[k] V}
    (hp : InParabolic F p) (hu : InUnipotent F u) : InUnipotent F (p * u * p⁻¹) := by
  have hpinv : InParabolic F p⁻¹ := inParabolic_inv hp
  refine ⟨inParabolic_mul (inParabolic_mul hp hu.1) hpinv, fun n x hx => ?_⟩
  have hy : p⁻¹ x ∈ F.fil n := (hpinv n x).mpr hx
  have h1 : u (p⁻¹ x) - p⁻¹ x ∈ F.fil (n + 1) := hu.2 n (p⁻¹ x) hy
  have h2 : p (u (p⁻¹ x) - p⁻¹ x) ∈ F.fil (n + 1) := (hp (n + 1) _).mpr h1
  have heq : (p * u * p⁻¹) x - x = p (u (p⁻¹ x) - p⁻¹ x) := by
    have hc : p (p⁻¹ x) = x := p.apply_symm_apply x
    change p (u (p⁻¹ x)) - x = p (u (p⁻¹ x) - p⁻¹ x)
    rw [map_sub, hc]
  rw [heq]
  exact h2

private lemma unipotent_nilpotent_pow {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} {u : V ≃ₗ[k] V} (hu : InUnipotent F u) :
    (u.toLinearMap - LinearMap.id) ^ (F.hi - F.lo).toNat = 0 := by
  let N : Module.End k V := u.toLinearMap - LinearMap.id
  have hstep : ∀ (r : ℕ) (n : ℤ) (x : V), x ∈ F.fil n →
      (N ^ r) x ∈ F.fil (n + r) := by
    intro r
    induction r with
    | zero =>
      intro n x hx
      simpa using hx
    | succ r ih =>
      intro n x hx
      rw [pow_succ']
      change N ((N ^ r) x) ∈ F.fil (n + ↑(r + 1))
      have h1 : (N ^ r) x ∈ F.fil (n + ↑r) := ih n x hx
      have h2 := hu.2 (n + ↑r) ((N ^ r) x) h1
      have hidx : n + (↑(r + 1) : ℤ) = (n + ↑r) + 1 := by omega
      rw [hidx]
      exact h2
  ext x
  have hx : x ∈ F.fil F.lo := by rw [F.exhaustive]; trivial
  have hmem := hstep (F.hi - F.lo).toNat F.lo x hx
  have hidx : F.lo + ((F.hi - F.lo).toNat : ℤ) = F.hi := by
    have := F.lo_le_hi; omega
  rw [hidx, F.separated] at hmem
  simpa using hmem

private lemma inLevi_one {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) : InLevi S 1 := by
  intro m; ext v; rfl

private lemma inLevi_mul {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} {S : Splitting F} {g h : V ≃ₗ[k] V}
    (hg : InLevi S g) (hh : InLevi S h) : InLevi S (g * h) := by
  intro m
  ext v
  simp only [LinearMap.comp_apply]
  have h1 : h (S.proj m v) = S.proj m (h v) := LinearMap.congr_fun (hh m) v
  have h2 : g (S.proj m (h v)) = S.proj m (g (h v)) := LinearMap.congr_fun (hg m) (h v)
  change g (h (S.proj m v)) = S.proj m (g (h v))
  rw [h1, h2]

private lemma inLevi_inv {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} {S : Splitting F} {g : V ≃ₗ[k] V}
    (hg : InLevi S g) : InLevi S g⁻¹ := by
  intro m
  ext v
  simp only [LinearMap.comp_apply]
  change g⁻¹ (S.proj m v) = S.proj m (g⁻¹ v)
  have hc1 : g (g⁻¹ (S.proj m v)) = S.proj m v := g.apply_symm_apply _
  have hc2 : g (g⁻¹ v) = v := g.apply_symm_apply _
  have hcomm : g (S.proj m (g⁻¹ v)) = S.proj m (g (g⁻¹ v)) := LinearMap.congr_fun (hg m) (g⁻¹ v)
  apply g.injective
  rw [hc1, hcomm, hc2]

private lemma inLevi_to_inParabolic {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} {S : Splitting F} {g : V ≃ₗ[k] V}
    (hg : InLevi S g) : InParabolic F g := by
  intro n x
  rw [S.mem_fil_iff, S.mem_fil_iff]
  constructor
  · intro h m hmn
    have hm := h m hmn
    have hcomm : g (S.proj m x) = S.proj m (g x) := LinearMap.congr_fun (hg m) x
    apply g.injective
    rw [map_zero, hcomm]
    exact hm
  · intro h m hmn
    have hcomm : g (S.proj m x) = S.proj m (g x) := LinearMap.congr_fun (hg m) x
    rw [← hcomm, h m hmn, map_zero]

private lemma eq_one_of_inLevi_and_inUnipotent {k V : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] {F : BoundedFiltration k V} {S : Splitting F}
    {g : V ≃ₗ[k] V} (hL : InLevi S g) (hU : InUnipotent F g) : g = 1 := by
  ext x
  change g x = x
  rw [← sub_eq_zero, ← sum_proj_apply S (g x - x)]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hcomm : S.proj m (g x) = g (S.proj m x) := (LinearMap.congr_fun (hL m) x).symm
  have hdiff : g (S.proj m x) - S.proj m x ∈ F.fil (m + 1) :=
    hU.2 m (S.proj m x) (proj_mem_fil S m x)
  have hkill := proj_apply_of_lt S hdiff (lt_add_one m)
  rw [map_sub, ← hcomm, proj_comp_self, proj_comp_self] at hkill
  rw [map_sub]
  exact hkill

/-- The Levi projection `∑ m, π_m ∘ p ∘ π_m` of a parabolic automorphism `p`. -/
private def leviMap {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) (p : V ≃ₗ[k] V) : V →ₗ[k] V :=
  ∑ m ∈ Finset.Ico F.lo F.hi, (S.proj m).comp (p.toLinearMap.comp (S.proj m))

private lemma leviMap_apply_proj {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) (p : V ≃ₗ[k] V) (m : ℤ) (v : V) :
    leviMap S p (S.proj m v) = S.proj m (p (S.proj m v)) := by
  unfold leviMap
  rw [LinearMap.sum_apply]
  by_cases hm : m ∈ Finset.Ico F.lo F.hi
  · rw [Finset.sum_eq_single m]
    · simp only [LinearMap.comp_apply, proj_comp_self]
      rfl
    · intro j _ hjm
      simp only [LinearMap.comp_apply, proj_comp_of_ne S hjm, map_zero]
    · intro hnot; exact absurd hm hnot
  · have hzero : S.proj m = 0 := proj_eq_zero_of_notMem_Ico S hm
    simp [hzero]

private lemma proj_comp_leviMap {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) (p : V ≃ₗ[k] V) (m : ℤ) (v : V) :
    S.proj m (leviMap S p v) = S.proj m (p (S.proj m v)) := by
  unfold leviMap
  rw [LinearMap.sum_apply, map_sum]
  by_cases hm : m ∈ Finset.Ico F.lo F.hi
  · rw [Finset.sum_eq_single m]
    · simp only [LinearMap.comp_apply, proj_comp_self]
      rfl
    · intro j _ hjm
      simp only [LinearMap.comp_apply, proj_comp_of_ne S (Ne.symm hjm)]
    · intro hnot; exact absurd hm hnot
  · have hzero : S.proj m = 0 := proj_eq_zero_of_notMem_Ico S hm
    simp [hzero]

private lemma leviMap_one {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) : leviMap S 1 = LinearMap.id := by
  ext v
  unfold leviMap
  rw [LinearMap.sum_apply, LinearMap.id_apply]
  have h : ∑ m ∈ Finset.Ico F.lo F.hi,
      ((S.proj m).comp ((1 : V ≃ₗ[k] V).toLinearMap.comp (S.proj m))) v =
      ∑ m ∈ Finset.Ico F.lo F.hi, S.proj m v := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [LinearMap.comp_apply]
    exact proj_comp_self S m v
  rw [h, sum_proj_apply]

private lemma leviMap_comp {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) {p q : V ≃ₗ[k] V}
    (hp : InParabolic F p) (hq : InParabolic F q) :
    (leviMap S p).comp (leviMap S q) = leviMap S (p * q) := by
  ext v
  simp only [LinearMap.comp_apply]
  conv_lhs =>
    arg 2
    unfold leviMap
  rw [LinearMap.sum_apply, map_sum]
  conv_rhs => unfold leviMap
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [LinearMap.comp_apply]
  rw [leviMap_apply_proj]
  have hqm : q (S.proj m v) ∈ F.fil m := (hq m _).mpr (proj_mem_fil S m v)
  have hdiff : q (S.proj m v) - S.proj m (q (S.proj m v)) ∈ F.fil (m + 1) :=
    sub_proj_mem_fil_succ S hqm
  have hpdiff : p (q (S.proj m v) - S.proj m (q (S.proj m v))) ∈ F.fil (m + 1) :=
    (hp (m + 1) _).mpr hdiff
  have hkill := proj_apply_of_lt S hpdiff (lt_add_one m)
  rw [map_sub, map_sub, sub_eq_zero] at hkill
  change S.proj m (p (S.proj m (q (S.proj m v)))) = S.proj m (p (q (S.proj m v)))
  exact hkill.symm

private lemma levi_unipotent_factorization {k V : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] (F : BoundedFiltration k V) (S : Splitting F)
    (p : V ≃ₗ[k] V) (hp : InParabolic F p) :
    ∃! lu : (V ≃ₗ[k] V) × (V ≃ₗ[k] V),
      InLevi S lu.1 ∧ InUnipotent F lu.2 ∧ p = lu.1 * lu.2 := by
  have hpinv : InParabolic F p⁻¹ := inParabolic_inv hp
  let l : V ≃ₗ[k] V :=
    LinearEquiv.ofLinearMap (leviMap S p) (leviMap S p⁻¹)
      (by rw [leviMap_comp S hp hpinv, mul_inv_cancel, leviMap_one])
      (by rw [leviMap_comp S hpinv hp, inv_mul_cancel, leviMap_one])
  have hl_levi : InLevi S l := by
    intro m
    ext v
    simp only [LinearMap.comp_apply]
    change leviMap S p (S.proj m v) = S.proj m (leviMap S p v)
    rw [leviMap_apply_proj, proj_comp_leviMap]
  have hl_para : InParabolic F l := inLevi_to_inParabolic hl_levi
  let u : V ≃ₗ[k] V := l⁻¹ * p
  have hu_para : InParabolic F u := inParabolic_mul (inParabolic_inv hl_para) hp
  have hu_uni : InUnipotent F u := by
    refine ⟨hu_para, fun n x hx => ?_⟩
    -- Show `p x - l x ∈ F.fil (n + 1)`, then apply `l⁻¹ ∈ InParabolic F`.
    have hdiff : p x - l x ∈ F.fil (n + 1) := by
      rw [S.mem_fil_iff]
      intro m hm
      rw [map_sub]
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hm) with hlt | hmeq
      · have hpx : p x ∈ F.fil n := (hp n x).mpr hx
        have hlx : l x ∈ F.fil n := (hl_para n x).mpr hx
        rw [proj_apply_of_lt S hpx hlt, proj_apply_of_lt S hlx hlt, sub_self]
      · subst hmeq
        have hsub : x - S.proj m x ∈ F.fil (m + 1) := sub_proj_mem_fil_succ S hx
        have hpsub : p (x - S.proj m x) ∈ F.fil (m + 1) := (hp (m + 1) _).mpr hsub
        have hkill := proj_apply_of_lt S hpsub (lt_add_one m)
        rw [map_sub, map_sub, sub_eq_zero] at hkill
        have hl_proj : S.proj m (l x) = S.proj m (p (S.proj m x)) := proj_comp_leviMap S p m x
        rw [hl_proj, hkill, sub_self]
    have hlinv : l⁻¹ (p x - l x) ∈ F.fil (n + 1) := (inParabolic_inv hl_para (n + 1) _).mpr hdiff
    have heq : u x - x = l⁻¹ (p x - l x) := by
      have hc : l⁻¹ (l x) = x := l.symm_apply_apply x
      change l⁻¹ (p x) - x = l⁻¹ (p x - l x)
      rw [map_sub, hc]
    rw [heq]
    exact hlinv
  refine ⟨(l, u), ⟨hl_levi, hu_uni, by simp [u]⟩, ?_⟩
  rintro ⟨l', u'⟩ ⟨hl', hu', heq⟩
  have hprod : l⁻¹ * l' = u * u'⁻¹ := by
    have : l * u = l' * u' := by simp [u, ← heq]
    calc
      l⁻¹ * l' = l⁻¹ * (l' * u' * u'⁻¹) := by rw [mul_inv_cancel_right]
      _ = (l⁻¹ * (l' * u')) * u'⁻¹ := by rw [← mul_assoc]
      _ = (l⁻¹ * (l * u)) * u'⁻¹ := by rw [this]
      _ = u * u'⁻¹ := by rw [inv_mul_cancel_left]
  have h1 : InLevi S (l⁻¹ * l') := inLevi_mul (inLevi_inv hl_levi) hl'
  have h2 : InUnipotent F (l⁻¹ * l') := by
    rw [hprod]
    exact inUnipotent_mul hu_uni (inUnipotent_inv hu')
  have hll : l⁻¹ * l' = 1 := eq_one_of_inLevi_and_inUnipotent h1 h2
  have hl_eq : l' = l := by
    calc
      l' = l * (l⁻¹ * l') := (mul_inv_cancel_left l l').symm
      _ = l * 1 := by rw [hll]
      _ = l := mul_one l
  have hu_eq : u' = u := by
    have : l * u' = l * u := by rw [← hl_eq, ← heq, hl_eq]; simp [u]
    exact mul_left_cancel this
  exact Prod.ext hl_eq hu_eq

/-! ### Section 4: Unipotent Torsor of Splittings and Cocharacter Conjugacy -/

/-- The canonical unipotent intertwining map `∑ m, π'_m ∘ π_m` between two splittings of `F`. -/
private def intertwineMap {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S S' : Splitting F) : V →ₗ[k] V :=
  ∑ m ∈ Finset.Ico F.lo F.hi, (S'.proj m).comp (S.proj m)

private lemma intertwineMap_apply_proj {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S S' : Splitting F) (m : ℤ) (v : V) :
    intertwineMap S S' (S.proj m v) = S'.proj m (S.proj m v) := by
  unfold intertwineMap
  rw [LinearMap.sum_apply]
  by_cases hm : m ∈ Finset.Ico F.lo F.hi
  · rw [Finset.sum_eq_single m]
    · simp only [LinearMap.comp_apply, proj_comp_self]
    · intro j _ hjm
      simp only [LinearMap.comp_apply, proj_comp_of_ne S hjm, map_zero]
    · intro hnot; exact absurd hm hnot
  · have hzero : S.proj m = 0 := proj_eq_zero_of_notMem_Ico S hm
    simp [hzero]

private lemma proj_comp_intertwineMap {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S S' : Splitting F) (m : ℤ) (v : V) :
    S'.proj m (intertwineMap S S' v) = S'.proj m (S.proj m v) := by
  unfold intertwineMap
  rw [LinearMap.sum_apply, map_sum]
  by_cases hm : m ∈ Finset.Ico F.lo F.hi
  · rw [Finset.sum_eq_single m]
    · simp only [LinearMap.comp_apply, proj_comp_self]
    · intro j _ hjm
      simp only [LinearMap.comp_apply, proj_comp_of_ne S' (Ne.symm hjm)]
    · intro hnot; exact absurd hm hnot
  · have hzero : S'.proj m = 0 := proj_eq_zero_of_notMem_Ico S' hm
    simp [hzero]

private lemma intertwineMap_self {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S : Splitting F) : intertwineMap S S = LinearMap.id := by
  ext v
  unfold intertwineMap
  rw [LinearMap.sum_apply, LinearMap.id_apply]
  have h : ∑ m ∈ Finset.Ico F.lo F.hi, ((S.proj m).comp (S.proj m)) v =
      ∑ m ∈ Finset.Ico F.lo F.hi, S.proj m v :=
    Finset.sum_congr rfl fun m _ => proj_comp_self S m v
  rw [h, sum_proj_apply]

private lemma intertwineMap_comp {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {F : BoundedFiltration k V} (S S' S'' : Splitting F) :
    (intertwineMap S' S'').comp (intertwineMap S S') = intertwineMap S S'' := by
  ext v
  simp only [LinearMap.comp_apply]
  conv_lhs =>
    arg 2
    unfold intertwineMap
  rw [LinearMap.sum_apply, map_sum]
  conv_rhs => unfold intertwineMap
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [LinearMap.comp_apply]
  rw [intertwineMap_apply_proj]
  have hm : S.proj m v ∈ F.fil m := proj_mem_fil S m v
  have hdiff : S.proj m v - S'.proj m (S.proj m v) ∈ F.fil (m + 1) :=
    sub_proj_mem_fil_succ S' hm
  have hkill := proj_apply_of_lt S'' hdiff (lt_add_one m)
  rw [map_sub, sub_eq_zero] at hkill
  exact hkill.symm

private lemma splitting_torsor {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (F : BoundedFiltration k V) (S S' : Splitting F) :
    ∃! u : V ≃ₗ[k] V,
      InUnipotent F u ∧
      (∀ m : ℤ, u.toLinearMap.comp (S.proj m) = (S'.proj m).comp u.toLinearMap) ∧
      (∀ t : kˣ, cocharacterMap S' t =
        u.toLinearMap.comp ((cocharacterMap S t).comp u.symm.toLinearMap)) := by
  let u : V ≃ₗ[k] V :=
    LinearEquiv.ofLinearMap (intertwineMap S S') (intertwineMap S' S)
      (by rw [intertwineMap_comp, intertwineMap_self])
      (by rw [intertwineMap_comp, intertwineMap_self])
  have hu_inter : ∀ m : ℤ, u.toLinearMap.comp (S.proj m) = (S'.proj m).comp u.toLinearMap := by
    intro m
    ext v
    simp only [LinearMap.comp_apply]
    change intertwineMap S S' (S.proj m v) = S'.proj m (intertwineMap S S' v)
    rw [intertwineMap_apply_proj, proj_comp_intertwineMap]
  have hu_para : InParabolic F u := by
    intro n x
    rw [S'.mem_fil_iff, S.mem_fil_iff]
    constructor
    · intro h m hmn
      have hm := h m hmn
      have hcomm : u (S.proj m x) = S'.proj m (u x) := LinearMap.congr_fun (hu_inter m) x
      apply u.injective
      rw [map_zero, hcomm]
      exact hm
    · intro h m hmn
      have hcomm : u (S.proj m x) = S'.proj m (u x) := LinearMap.congr_fun (hu_inter m) x
      rw [← hcomm, h m hmn, map_zero]
  have hu_uni : InUnipotent F u := by
    refine ⟨hu_para, fun n x hx => ?_⟩
    have hdiff : u x - x =
        ∑ m ∈ Finset.Ico F.lo F.hi, (S'.proj m (S.proj m x) - S.proj m x) := by
      change intertwineMap S S' x - x = _
      unfold intertwineMap
      rw [LinearMap.sum_apply]
      conv_lhs =>
        arg 2
        rw [← sum_proj_apply S x]
      rw [← Finset.sum_sub_distrib]
      rfl
    rw [hdiff]
    refine (F.fil (n + 1)).sum_mem fun m _ => ?_
    by_cases hmn : m < n
    · rw [proj_apply_of_lt S hx hmn, map_zero, sub_self]
      exact (F.fil (n + 1)).zero_mem
    · have hle : n + 1 ≤ m + 1 := by omega
      have h1 : S.proj m x - S'.proj m (S.proj m x) ∈ F.fil (m + 1) :=
        sub_proj_mem_fil_succ S' (proj_mem_fil S m x)
      have h2 : S'.proj m (S.proj m x) - S.proj m x ∈ F.fil (m + 1) := by
        rw [← neg_sub]
        exact (F.fil (m + 1)).neg_mem h1
      exact fil_antitone F hle h2
  have hu_cochar : ∀ t : kˣ, cocharacterMap S' t =
      u.toLinearMap.comp ((cocharacterMap S t).comp u.symm.toLinearMap) := by
    intro t
    ext v
    simp only [LinearMap.comp_apply]
    unfold cocharacterMap
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hcomm : u (S.proj m (u.symm v)) = S'.proj m (u (u.symm v)) :=
      LinearMap.congr_fun (hu_inter m) (u.symm v)
    change S'.proj m v = u (S.proj m (u.symm v))
    rw [hcomm, u.apply_symm_apply]
  refine ⟨u, ⟨hu_uni, hu_inter, hu_cochar⟩, ?_⟩
  rintro u' ⟨hu'_uni, hu'_inter, _⟩
  have hlevi : InLevi S (u⁻¹ * u') := by
    intro m
    ext v
    simp only [LinearMap.comp_apply]
    change u⁻¹ (u' (S.proj m v)) = S.proj m (u⁻¹ (u' v))
    apply u.injective
    have hc1 : u (u⁻¹ (u' (S.proj m v))) = u' (S.proj m v) := u.apply_symm_apply _
    have hc2 : u (u⁻¹ (u' v)) = u' v := u.apply_symm_apply _
    have h1 : u' (S.proj m v) = S'.proj m (u' v) := LinearMap.congr_fun (hu'_inter m) v
    have h2 : u (S.proj m (u⁻¹ (u' v))) = S'.proj m (u (u⁻¹ (u' v))) :=
      LinearMap.congr_fun (hu_inter m) (u⁻¹ (u' v))
    rw [hc1, h1, h2, hc2]
  have huni : InUnipotent F (u⁻¹ * u') := inUnipotent_mul (inUnipotent_inv hu_uni) hu'_uni
  have heq1 : u⁻¹ * u' = 1 := eq_one_of_inLevi_and_inUnipotent hlevi huni
  calc
    u' = u * (u⁻¹ * u') := (mul_inv_cancel_left u u').symm
    _ = u * 1 := by rw [heq1]
    _ = u := mul_one u

end OMA.P_mo_294361

open OMA.S_mo_294361 OMA.P_mo_294361

theorem OMA.solution : type_of% @OMA.S_mo_294361.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k V W _ _ _ _ _ FV FW f hf
    exact strict_iff_gr_exact FV FW f hf
  · intro k V _ _ _ F S
    exact cocharacter_spec F S
  · intro k V _ _ _ F S
    exact ⟨inParabolic_one F,
      fun _ _ hg hh => inParabolic_mul hg hh,
      fun _ hg => inParabolic_inv hg,
      inUnipotent_one F,
      fun _ _ hg hh => inUnipotent_mul hg hh,
      fun _ hg => inUnipotent_inv hg,
      fun _ _ hp hu => inUnipotent_conj hp hu,
      fun _ hu => unipotent_nilpotent_pow hu,
      inLevi_one S,
      fun _ _ hg hh => inLevi_mul hg hh,
      fun _ hg => inLevi_inv hg,
      fun _ hg => inLevi_to_inParabolic hg,
      fun p hp => levi_unipotent_factorization F S p hp⟩
  · intro k V _ _ _ F S S'
    exact splitting_torsor F S S'
