import OMAStatements.S_mo_141050

/-!
# Proof of MO 141050: Symmetric product of a nodal curve is seminormal

Every `d`-th symmetric product (`d > 0`) of an affine nodal curve over an arbitrary field `k`
(of any characteristic) is seminormal:
1. Seminormality descends along module retractions and is preserved by equalizers of ring
   homomorphisms into reduced rings (Section 1).
2. Formal power series rings over a field are completely integrally closed, hence seminormal, and
   every finite product of smooth and nodal completed local rings `K[[u_i, v_i]] / (rel_i)` embeds
   as an equalizer of branch projections into a finite product of `MvPowerSeries (Fin d) K`
   (Section 2).
3. For a commutative Noetherian ring `C`, seminormality of `AdicCompletion M C` at every maximal
   ideal `M` implies seminormality of `C`, proved directly via Krull's Intersection Theorem on a
   finitely generated localized quotient module (Section 3).
4. Over `K = AlgebraicClosure k`, `B = K ⊗_k A` is finitely generated, and at every maximal ideal
   `M` of `T_K = B^{⊗_K d}`, Hilbert's Nullstellensatz decomposes `M` as the sum of factor
   maximal ideals `𝔪_j`. Uniformizing smooth and nodal completions yields `K`-algebra isomorphisms
   on all finite-level quotients `T_K / M^N ≃ S / maxS^N`, hence `AdicCompletion M T_K ≃+* S`
   (Section 4).
5. Seminormality of `T_K` passes to the `S_d`-invariant subalgebra `symPowerRing K B d` by the
   equalizer lemma, and then descends to `symPowerRing k A d` along an `S_d`-equivariant
   `symPowerRing k A d`-linear retraction built from any `k`-linear splitting of `k ↪ K`
   (Section 5).
-/

namespace OMA.S_mo_141050_Proof

open OMA.S_mo_141050

/-! ### Section 1: General seminormality lemmas -/

lemma isReduced_of_injective {R S : Type*} [CommRing R] [CommRing S] [IsReduced S]
    (f : R →+* S) (hf : Function.Injective f) : IsReduced R := by
  refine ⟨fun x hx => ?_⟩
  rcases hx with ⟨n, hn⟩
  apply hf
  rw [map_zero]
  have : (f x) ^ n = 0 := by rw [← map_pow, hn, map_zero]
  exact IsReduced.eq_zero (f x) ⟨n, this⟩

lemma eq_of_sq_eq_of_cube_eq {R : Type*} [CommRing R] [IsReduced R]
    {a a' : R} (h2 : a ^ 2 = a' ^ 2) (h3 : a ^ 3 = a' ^ 3) : a = a' := by
  have hdiff : (a - a') ^ 3 = 0 := by
    have h1 : a ^ 2 * a' = a' ^ 3 := by rw [h2]; ring
    have h2' : a * a' ^ 2 = a ^ 3 := by rw [← h2]; ring
    calc (a - a') ^ 3
        = a ^ 3 - 3 * (a ^ 2 * a') + 3 * (a * a' ^ 2) - a' ^ 3 := by ring
      _ = a ^ 3 - 3 * a' ^ 3 + 3 * a ^ 3 - a' ^ 3 := by rw [h1, h2']
      _ = 4 * (a ^ 3 - a' ^ 3) := by ring
      _ = 0 := by rw [h3, sub_self, mul_zero]
  exact sub_eq_zero.mp (IsReduced.eq_zero (a - a') ⟨3, hdiff⟩)

lemma isSeminormal_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hS : IsSeminormal S) : IsSeminormal R := by
  have : IsReduced S := hS.1
  refine ⟨isReduced_of_injective e.toRingHom e.injective, fun b c hbc => ?_⟩
  have hbc' : e b ^ 3 = e c ^ 2 := by rw [← map_pow, ← map_pow, hbc]
  rcases hS.2 (e b) (e c) hbc' with ⟨a, ha2, ha3⟩
  refine ⟨e.symm a, ?_, ?_⟩
  · apply e.injective; rw [map_pow, e.apply_symm_apply, ha2]
  · apply e.injective; rw [map_pow, e.apply_symm_apply, ha3]

lemma isSeminormal_of_retraction {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ρ : S →+ R)
    (hρ_one : ρ 1 = 1)
    (hρ_mul : ∀ r : R, ∀ s : S, ρ (f r * s) = r * ρ s)
    (hS : IsSeminormal S) : IsSeminormal R := by
  have : IsReduced S := hS.1
  have hρ_f : ∀ r : R, ρ (f r) = r := fun r => by
    have := hρ_mul r 1
    simpa [hρ_one] using this
  have hf_inj : Function.Injective f := fun r₁ r₂ h => by
    rw [← hρ_f r₁, ← hρ_f r₂, h]
  have : IsReduced R := isReduced_of_injective f hf_inj
  refine ⟨inferInstance, fun b c hbc => ?_⟩
  have hbcS : (f b) ^ 3 = (f c) ^ 2 := by rw [← map_pow, ← map_pow, hbc]
  rcases hS.2 (f b) (f c) hbcS with ⟨a, ha2, ha3⟩
  let x : R := ρ a
  have hbx : b * x = c := by
    calc b * x = ρ (f b * a) := (hρ_mul b a).symm
      _ = ρ (a ^ 2 * a) := by rw [ha2]
      _ = ρ (a ^ 3) := by ring_nf
      _ = ρ (f c) := by rw [ha3]
      _ = c := hρ_f c
  have hcx : c * x = b ^ 2 := by
    calc c * x = ρ (f c * a) := (hρ_mul c a).symm
      _ = ρ (a ^ 3 * a) := by rw [ha3]
      _ = ρ ((a ^ 2) ^ 2) := by ring_nf
      _ = ρ ((f b) ^ 2) := by rw [ha2]
      _ = ρ (f (b ^ 2)) := by rw [← map_pow]
      _ = b ^ 2 := hρ_f (b ^ 2)
  let r : R := x ^ 2 - b
  have hrb : r * b = 0 := by
    calc r * b = (x ^ 2 - b) * b := rfl
      _ = x * (b * x) - b ^ 2 := by ring
      _ = x * c - b ^ 2 := by rw [hbx]
      _ = c * x - b ^ 2 := by ring
      _ = 0 := by rw [hcx, sub_self]
  have hra : f r * a = 0 := by
    apply IsReduced.eq_zero (f r * a)
    refine ⟨2, ?_⟩
    calc (f r * a) ^ 2 = f (r ^ 2) * a ^ 2 := by rw [map_pow]; ring
      _ = f (r ^ 2) * f b := by rw [ha2]
      _ = f (r * (r * b)) := by rw [← map_mul]; ring_nf
      _ = f 0 := by rw [hrb, mul_zero]
      _ = 0 := map_zero f
  have hrx : r * x = 0 := by
    calc r * x = ρ (f r * a) := (hρ_mul r a).symm
      _ = ρ 0 := by rw [hra]
      _ = 0 := map_zero ρ
  have hr2 : r ^ 2 = 0 := by
    calc r ^ 2 = r * (x ^ 2 - b) := by dsimp [r]; ring
      _ = (r * x) * x - r * b := by ring
      _ = 0 := by rw [hrx, hrb]; ring
  have hr0 : r = 0 := IsReduced.eq_zero r ⟨2, hr2⟩
  have hx2 : x ^ 2 = b := sub_eq_zero.mp hr0
  have hx3 : x ^ 3 = c := by calc x ^ 3 = x ^ 2 * x := by ring
    _ = b * x := by rw [hx2]
    _ = c := hbx
  exact ⟨x, hx2, hx3⟩

lemma isSeminormal_equalizer {R S : Type*} {ι : Type*} [CommRing R] [CommRing S]
    (hS : IsSeminormal S)
    (T : ι → Type*) [∀ i, CommRing (T i)] [∀ i, IsReduced (T i)]
    (φ ψ : ∀ i, S →+* T i)
    (ιR : R →+* S) (hι_inj : Function.Injective ιR)
    (hι_range : ∀ s : S, s ∈ Set.range ιR ↔ ∀ i, φ i s = ψ i s) :
    IsSeminormal R := by
  have : IsReduced S := hS.1
  have : IsReduced R := isReduced_of_injective ιR hι_inj
  refine ⟨inferInstance, fun b c hbc => ?_⟩
  have hbcS : (ιR b) ^ 3 = (ιR c) ^ 2 := by rw [← map_pow, ← map_pow, hbc]
  rcases hS.2 (ιR b) (ιR c) hbcS with ⟨a, ha2, ha3⟩
  have hb_eq : ∀ i, φ i (ιR b) = ψ i (ιR b) := (hι_range (ιR b)).mp ⟨b, rfl⟩
  have hc_eq : ∀ i, φ i (ιR c) = ψ i (ιR c) := (hι_range (ιR c)).mp ⟨c, rfl⟩
  have ha_eq : ∀ i, φ i a = ψ i a := fun i => by
    apply eq_of_sq_eq_of_cube_eq
    · rw [← map_pow, ← map_pow, ha2, hb_eq i]
    · rw [← map_pow, ← map_pow, ha3, hc_eq i]
  rcases (hι_range a).mpr ha_eq with ⟨x, hx⟩
  refine ⟨x, ?_, ?_⟩
  · apply hι_inj; rw [map_pow, hx, ha2]
  · apply hι_inj; rw [map_pow, hx, ha3]

lemma isSeminormal_pi {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    (hR : ∀ i, IsSeminormal (R i)) : IsSeminormal (∀ i, R i) := by
  have : ∀ i, IsReduced (R i) := fun i => (hR i).1
  refine ⟨inferInstance, fun b c hbc => ?_⟩
  have hi : ∀ i, ∃ a : R i, a ^ 2 = b i ∧ a ^ 3 = c i := fun i =>
    (hR i).2 (b i) (c i) (congrFun hbc i)
  choose a ha2 ha3 using hi
  exact ⟨a, funext ha2, funext ha3⟩

/-! ### Section 2A: Complete integral closure & seminormality of MvPowerSeries -/

/-- A domain `R` is completely integrally closed (division form, avoiding fraction fields). -/
def IsCIC (R : Type*) [CommRing R] : Prop :=
  IsDomain R ∧ ∀ f g h : R, g ≠ 0 → h ≠ 0 → (∀ n : ℕ, g ^ n ∣ h * f ^ n) → g ∣ f

lemma isSeminormal_of_isCIC {R : Type*} [CommRing R] (hR : IsCIC R) : IsSeminormal R := by
  have : IsDomain R := hR.1
  refine ⟨inferInstance, fun b c hbc => ?_⟩
  by_cases hb : b = 0
  · subst hb
    have hc : c = 0 := by simpa using hbc.symm
    exact ⟨0, by simp, by simp [hc]⟩
  · have hdvd : b ∣ c := by
      apply hR.2 c b b hb hb
      intro n
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk
        have h1 : c ^ (k + k) = b ^ (3 * k) := by
          calc c ^ (k + k) = (c ^ 2) ^ k := by rw [← pow_mul, two_mul]
            _ = (b ^ 3) ^ k := by rw [← hbc]
            _ = b ^ (3 * k) := by rw [← pow_mul]
        rw [h1]
        refine ⟨b ^ (k + 1), ?_⟩
        rw [← pow_add, ← pow_succ']
        congr 1; omega
      · subst hk
        have h1 : c ^ (2 * k + 1) = c * b ^ (3 * k) := by
          calc c ^ (2 * k + 1) = c * (c ^ 2) ^ k := by rw [pow_succ', ← pow_mul]
            _ = c * (b ^ 3) ^ k := by rw [← hbc]
            _ = c * b ^ (3 * k) := by rw [← pow_mul]
        rw [h1]
        refine ⟨c * b ^ k, ?_⟩
        calc b * (c * b ^ (3 * k)) = c * b ^ (3 * k + 1) := by rw [pow_succ']; ring
          _ = b ^ (2 * k + 1) * (c * b ^ k) := by
            have : b ^ (2 * k + 1) * b ^ k = b ^ (3 * k + 1) := by rw [← pow_add]; congr 1; omega
            rw [← this]; ring
    rcases hdvd with ⟨a, ha⟩
    have ha2 : a ^ 2 = b := by
      have hsq : b ^ 2 * a ^ 2 = b ^ 2 * b := by
        calc b ^ 2 * a ^ 2 = (b * a) ^ 2 := by ring
          _ = c ^ 2 := by rw [← ha]
          _ = b ^ 3 := hbc.symm
          _ = b ^ 2 * b := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hb) hsq
    have ha3 : a ^ 3 = c := by
      calc a ^ 3 = a ^ 2 * a := by ring
        _ = b * a := by rw [ha2]
        _ = c := ha.symm
    exact ⟨a, ha2, ha3⟩

lemma isCIC_field (K : Type*) [Field K] : IsCIC K :=
  ⟨inferInstance, fun f g _ hg _ _ => ⟨f * g⁻¹, by field_simp [hg]⟩⟩

lemma powerSeries_X_pow_dvd_of_mul_const_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {g q : PowerSeries R} (hg0 : PowerSeries.constantCoeff g ≠ 0) {k : ℕ}
    (h : PowerSeries.X ^ k ∣ g * q) : PowerSeries.X ^ k ∣ q := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have h1 : PowerSeries.X ∣ g * q := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) h
    have hc : PowerSeries.constantCoeff (g * q) = 0 := PowerSeries.X_dvd_iff.mp h1
    rw [map_mul] at hc
    have hq0 : PowerSeries.constantCoeff q = 0 :=
      (mul_eq_zero.mp hc).resolve_left hg0
    rcases PowerSeries.X_dvd_iff.mpr hq0 with ⟨q', rfl⟩
    have h' : PowerSeries.X ^ k ∣ g * q' := by
      rcases h with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have hX : (PowerSeries.X : PowerSeries R) ≠ 0 := PowerSeries.X_ne_zero
      apply mul_left_cancel₀ hX
      calc PowerSeries.X * (g * q') = g * (PowerSeries.X * q') := by ring
        _ = PowerSeries.X ^ (k + 1) * u := hu
        _ = PowerSeries.X * (PowerSeries.X ^ k * u) := by rw [pow_succ']; ring
    rcases ih h' with ⟨v, hv⟩
    exact ⟨v, by rw [hv, pow_succ']; ring⟩

lemma powerSeries_dvd_of_X_pow_mul_dvd {R : Type*} [CommRing R] [IsDomain R]
    {g u : PowerSeries R} (hg0 : PowerSeries.constantCoeff g ≠ 0) {k : ℕ}
    (h : g ∣ PowerSeries.X ^ k * u) : g ∣ u := by
  rcases h with ⟨q, hq⟩
  have hXk : PowerSeries.X ^ k ∣ q :=
    powerSeries_X_pow_dvd_of_mul_const_ne_zero hg0 ⟨u, hq.symm⟩
  rcases hXk with ⟨q', rfl⟩
  refine ⟨q', ?_⟩
  have hX : (PowerSeries.X : PowerSeries R) ^ k ≠ 0 := pow_ne_zero k PowerSeries.X_ne_zero
  apply mul_left_cancel₀ hX
  calc PowerSeries.X ^ k * u = g * (PowerSeries.X ^ k * q') := hq
    _ = PowerSeries.X ^ k * (g * q') := by ring

lemma powerSeries_div_X_pow_order {R : Type*} [CommRing R] [IsDomain R]
    {φ : PowerSeries R} (hφ : φ ≠ 0) :
    ∃ ψ : PowerSeries R, φ = PowerSeries.X ^ φ.order.toNat * ψ ∧
      PowerSeries.constantCoeff ψ ≠ 0 := by
  set n := φ.order.toNat with hn_def
  rcases PowerSeries.X_pow_order_dvd (φ := φ) with ⟨ψ, hψ⟩
  rw [← hn_def] at hψ
  refine ⟨ψ, hψ, ?_⟩
  intro h0
  rcases PowerSeries.X_dvd_iff.mpr h0 with ⟨ψ', rfl⟩
  have hc : PowerSeries.coeff n φ = 0 := by
    have hd : PowerSeries.X ^ (n + 1) ∣ φ := ⟨ψ', by rw [hψ, pow_succ]; ring⟩
    rw [PowerSeries.X_pow_dvd_iff] at hd
    exact hd n (Nat.lt_succ_self n)
  exact PowerSeries.coeff_order hφ hc

lemma isCIC_powerSeries {R : Type*} [CommRing R] (hR : IsCIC R) :
    IsCIC (PowerSeries R) := by
  have : IsDomain R := hR.1
  refine ⟨inferInstance, fun f g h hg hh hdvd => ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  set nf := f.order.toNat with hnf_def
  set ng := g.order.toNat with hng_def
  set nh := h.order.toNat with hnh_def
  rcases powerSeries_div_X_pow_order hf with ⟨f₁, hf₁, _⟩
  rcases powerSeries_div_X_pow_order hg with ⟨g₁, hg₁, hg₁0⟩
  rcases powerSeries_div_X_pow_order hh with ⟨h₁, hh₁, hh₁0⟩
  rw [← hnf_def] at hf₁
  rw [← hng_def] at hg₁
  rw [← hnh_def] at hh₁
  have hord : ng ≤ nf := by
    by_contra hlt
    push Not at hlt
    let n := nh + 1
    rcases hdvd n with ⟨q, hq⟩
    have ho1 : (h * f ^ n).order = h.order + n • f.order := by
      rw [PowerSeries.order_mul, PowerSeries.order_pow]
    have ho2 : (g ^ n * q).order = n • g.order + q.order := by
      rw [PowerSeries.order_mul, PowerSeries.order_pow]
    rw [hq] at ho1
    have hfin_f : f.order ≠ ⊤ := fun h0 => hf (PowerSeries.order_eq_top.mp h0)
    have hfin_g : g.order ≠ ⊤ := fun h0 => hg (PowerSeries.order_eq_top.mp h0)
    have hfin_h : h.order ≠ ⊤ := fun h0 => hh (PowerSeries.order_eq_top.mp h0)
    have hle : n • g.order ≤ h.order + n • f.order := by
      rw [← ho1, ho2]; exact le_self_add
    rw [← ENat.natCast_toNat hfin_f, ← ENat.natCast_toNat hfin_g, ← ENat.natCast_toNat hfin_h,
        ← hnf_def, ← hng_def, ← hnh_def] at hle
    simp only [nsmul_eq_mul] at hle
    norm_cast at hle
    have hle' : (nh + 1) * ng ≤ nh + (nh + 1) * nf := hle
    nlinarith
  let f' : PowerSeries R := PowerSeries.X ^ (nf - ng) * f₁
  have hf_eq : f = PowerSeries.X ^ ng * f' := by
    dsimp [f']
    rw [hf₁, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hord]
  have hdvd' : ∀ n : ℕ, g₁ ^ n ∣ h₁ * f' ^ n := fun n => by
    have hstep : g ^ n ∣ h * f ^ n := hdvd n
    rw [hg₁, hh₁, hf_eq, mul_pow, mul_pow] at hstep
    have hmid : g₁ ^ n ∣ PowerSeries.X ^ nh * (h₁ * f' ^ n) := by
      rcases hstep with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hXne : (PowerSeries.X : PowerSeries R) ^ (ng * n) ≠ 0 :=
        pow_ne_zero _ PowerSeries.X_ne_zero
      apply mul_left_cancel₀ hXne
      calc PowerSeries.X ^ (ng * n) * (PowerSeries.X ^ nh * (h₁ * f' ^ n))
          = (PowerSeries.X ^ nh * h₁) * ((PowerSeries.X ^ ng) ^ n * f' ^ n) := by
            rw [← pow_mul]; ring
        _ = ((PowerSeries.X ^ ng) ^ n * g₁ ^ n) * q := hq
        _ = PowerSeries.X ^ (ng * n) * (g₁ ^ n * q) := by rw [← pow_mul]; ring
    have hg1n0 : PowerSeries.constantCoeff (g₁ ^ n) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero n hg₁0
    exact powerSeries_dvd_of_X_pow_mul_dvd hg1n0 hmid
  have hstep_ind : ∀ k : ℕ, ∃ p : PowerSeries R,
      (∀ m ≥ k, PowerSeries.coeff m p = 0) ∧ PowerSeries.X ^ k ∣ f' - p * g₁ := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ k ih =>
      rcases ih with ⟨p, hp_deg, hp_dvd⟩
      rcases hp_dvd with ⟨r, hr⟩
      have hr_dvd : ∀ n : ℕ, g₁ ^ n ∣ h₁ * r ^ n := fun n => by
        have hbin : g₁ ^ n ∣ h₁ * (f' - p * g₁) ^ n := by
          rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
          apply Finset.dvd_sum
          intro j hj
          have hjm : g₁ ^ j ∣ h₁ * f' ^ j := hdvd' j
          have hrem : g₁ ^ (n - j) ∣ (-(p * g₁)) ^ (n - j) := by
            rw [← neg_mul, mul_pow]; exact dvd_mul_left _ _
          have hprod : g₁ ^ j * g₁ ^ (n - j) ∣ (h₁ * f' ^ j) * (-(p * g₁)) ^ (n - j) :=
            mul_dvd_mul hjm hrem
          rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hj)] at hprod
          have heq : h₁ * (f' ^ j * (-(p * g₁)) ^ (n - j) * ↑(n.choose j)) =
              ((h₁ * f' ^ j) * (-(p * g₁)) ^ (n - j)) * ↑(n.choose j) := by ring
          rw [heq]
          exact dvd_mul_of_dvd_left hprod _
        rw [hr, mul_pow] at hbin
        have hbin' : g₁ ^ n ∣ PowerSeries.X ^ (k * n) * (h₁ * r ^ n) := by
          have : h₁ * ((PowerSeries.X ^ k) ^ n * r ^ n) =
              PowerSeries.X ^ (k * n) * (h₁ * r ^ n) := by rw [← pow_mul]; ring
          rwa [← this]
        have hg1n0 : PowerSeries.constantCoeff (g₁ ^ n) ≠ 0 := by
          rw [map_pow]; exact pow_ne_zero n hg₁0
        exact powerSeries_dvd_of_X_pow_mul_dvd hg1n0 hbin'
      have hc_dvd : ∀ n : ℕ,
          (PowerSeries.constantCoeff g₁) ^ n ∣
            PowerSeries.constantCoeff h₁ * (PowerSeries.constantCoeff r) ^ n := fun n => by
        rcases hr_dvd n with ⟨q, hq⟩
        refine ⟨PowerSeries.constantCoeff q, ?_⟩
        have := congrArg PowerSeries.constantCoeff hq
        simpa [map_mul, map_pow] using this
      rcases hR.2 (PowerSeries.constantCoeff r) (PowerSeries.constantCoeff g₁)
        (PowerSeries.constantCoeff h₁) hg₁0 hh₁0 hc_dvd with ⟨uk, huk⟩
      refine ⟨p + PowerSeries.C uk * PowerSeries.X ^ k, ?_, ?_⟩
      · intro m hm
        rw [map_add, hp_deg m (by omega), zero_add, PowerSeries.coeff_C_mul_X_pow]
        simp [show m ≠ k by omega]
      · have hconst0 : PowerSeries.constantCoeff (r - PowerSeries.C uk * g₁) = 0 := by
          simp [map_sub, map_mul, huk, mul_comm]
        rcases PowerSeries.X_dvd_iff.mpr hconst0 with ⟨r', hr'⟩
        refine ⟨r', ?_⟩
        calc f' - (p + PowerSeries.C uk * PowerSeries.X ^ k) * g₁
            = (f' - p * g₁) - PowerSeries.X ^ k * (PowerSeries.C uk * g₁) := by ring
          _ = PowerSeries.X ^ k * (r - PowerSeries.C uk * g₁) := by rw [hr]; ring
          _ = PowerSeries.X ^ k * (PowerSeries.X * r') := by rw [hr']
          _ = PowerSeries.X ^ (k + 1) * r' := by rw [pow_succ]; ring
  choose pk hpk_deg hpk_dvd using hstep_ind
  have hpk_compat : ∀ m n : ℕ, m ≤ n → ∀ j < m,
      PowerSeries.coeff j (pk m) = PowerSeries.coeff j (pk n) := by
    intro m n hmn j hj
    have hd1 : PowerSeries.X ^ m ∣ f' - pk m * g₁ := hpk_dvd m
    have hd2 : PowerSeries.X ^ m ∣ f' - pk n * g₁ :=
      dvd_trans (pow_dvd_pow PowerSeries.X hmn) (hpk_dvd n)
    have hsub : PowerSeries.X ^ m ∣ (pk n - pk m) * g₁ := by
      have : (pk n - pk m) * g₁ = (f' - pk m * g₁) - (f' - pk n * g₁) := by ring
      rw [this]; exact dvd_sub hd1 hd2
    have hdiv : PowerSeries.X ^ m ∣ pk n - pk m := by
      rw [mul_comm] at hsub
      exact powerSeries_X_pow_dvd_of_mul_const_ne_zero hg₁0 hsub
    rw [PowerSeries.X_pow_dvd_iff] at hdiv
    have h0 := hdiv j hj
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  let u : PowerSeries R := PowerSeries.mk (fun k => PowerSeries.coeff k (pk (k + 1)))
  have hfu : f' = g₁ * u := by
    ext k
    have hmod : PowerSeries.coeff k (f' - pk (k + 1) * g₁) = 0 := by
      have := hpk_dvd (k + 1)
      rw [PowerSeries.X_pow_dvd_iff] at this
      exact this k (Nat.lt_succ_self k)
    rw [map_sub, sub_eq_zero] at hmod
    rw [hmod, mul_comm g₁ u, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hx1 : x.1 ≤ k := by
      have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      omega
    congr 1
    rw [PowerSeries.coeff_mk]
    exact (hpk_compat (x.1 + 1) (k + 1) (by omega) x.1 (Nat.lt_succ_self x.1)).symm
  exact ⟨u, by rw [hf_eq, hg₁, hfu]; ring⟩

lemma isCIC_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hS : IsCIC S) : IsCIC R := by
  have : IsDomain S := hS.1
  have hdom : IsDomain R := Function.Injective.isDomain e.toRingHom e.injective
  refine ⟨hdom, fun f g h hg hh hdvd => ?_⟩
  have heg : e g ≠ 0 := fun h0 => hg (e.injective (by simpa using h0))
  have heh : e h ≠ 0 := fun h0 => hh (e.injective (by simpa using h0))
  rcases hS.2 (e f) (e g) (e h) heg heh (fun m => by
    rcases hdvd m with ⟨q, hq⟩
    exact ⟨e q, by simpa [map_mul, map_pow] using congrArg e hq⟩) with ⟨q, hq⟩
  exact ⟨e.symm q, e.injective (by simpa [map_mul] using hq)⟩

noncomputable def mvPowerSeriesFinZeroEquiv (K : Type*) [Field K] :
    MvPowerSeries (Fin 0) K ≃+* K :=
  RingEquiv.ofBijective MvPowerSeries.constantCoeff
    ⟨fun f g h => by
      ext e
      have he : e = 0 := Subsingleton.elim e 0
      subst he
      exact h,
     fun c => ⟨MvPowerSeries.C c, MvPowerSeries.constantCoeff_C c⟩⟩

lemma isCIC_mvPowerSeries_fin (K : Type*) [Field K] :
    ∀ n : ℕ, IsCIC (MvPowerSeries (Fin n) K)
  | 0 => isCIC_of_ringEquiv (mvPowerSeriesFinZeroEquiv K) (isCIC_field K)
  | n + 1 =>
    isCIC_of_ringEquiv (MvPowerSeries.finSuccEquiv K n).toRingEquiv
      (isCIC_powerSeries (isCIC_mvPowerSeries_fin K n))

lemma isSeminormal_mvPowerSeries_fin (K : Type*) [Field K] (n : ℕ) :
    IsSeminormal (MvPowerSeries (Fin n) K) :=
  isSeminormal_of_isCIC (isCIC_mvPowerSeries_fin K n)

/-! ### Section 2B: Seminormality of NodeProductRing -/

noncomputable def relGen (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool) (j : Fin d) :
    MvPowerSeries (Fin d × Fin 2) K :=
  if isNode j then
    MvPowerSeries.X (j, (0 : Fin 2)) * MvPowerSeries.X (j, (1 : Fin 2))
  else
    MvPowerSeries.X (j, (1 : Fin 2))

noncomputable def relExp {d : ℕ} (isNode : Fin d → Bool) (j : Fin d) : (Fin d × Fin 2) →₀ ℕ :=
  if isNode j then
    Finsupp.single (j, (0 : Fin 2)) 1 + Finsupp.single (j, (1 : Fin 2)) 1
  else
    Finsupp.single (j, (1 : Fin 2)) 1

noncomputable def prodIdeal (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool) :
    Ideal (MvPowerSeries (Fin d × Fin 2) K) :=
  Ideal.span (Set.range (relGen K isNode))

abbrev NodeProductRing (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool) :=
  MvPowerSeries (Fin d × Fin 2) K ⧸ prodIdeal K isNode

abbrev Branch {d : ℕ} (isNode : Fin d → Bool) :=
  {ε : Fin d → Bool // ∀ j : Fin d, isNode j = false → ε j = false}

noncomputable def liftExp {d : ℕ} (ε : Fin d → Bool) (e : Fin d →₀ ℕ) : (Fin d × Fin 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p =>
    if (p.2 == (if ε p.1 then (1 : Fin 2) else (0 : Fin 2))) then e p.1 else 0)

lemma liftExp_apply {d : ℕ} (ε : Fin d → Bool) (e : Fin d →₀ ℕ) (j : Fin d) (b : Fin 2) :
    liftExp ε e (j, b) = if b = (if ε j then (1 : Fin 2) else (0 : Fin 2)) then e j else 0 := by
  simp [liftExp]

lemma liftExp_zero {d : ℕ} (ε : Fin d → Bool) : liftExp ε 0 = 0 := by
  ext ⟨j, b⟩; simp [liftExp_apply]

lemma liftExp_add {d : ℕ} (ε : Fin d → Bool) (e₁ e₂ : Fin d →₀ ℕ) :
    liftExp ε (e₁ + e₂) = liftExp ε e₁ + liftExp ε e₂ := by
  ext ⟨j, b⟩
  simp only [Finsupp.add_apply, liftExp_apply]
  split_ifs <;> simp

lemma liftExp_injective {d : ℕ} (ε : Fin d → Bool) : Function.Injective (liftExp ε) := by
  intro e₁ e₂ h
  ext j
  have := DFunLike.congr_fun h (j, if ε j then (1 : Fin 2) else (0 : Fin 2))
  simpa [liftExp_apply] using this

noncomputable def projExp {d : ℕ} (m : (Fin d × Fin 2) →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => m (j, 0) + m (j, 1))

lemma projExp_apply {d : ℕ} (m : (Fin d × Fin 2) →₀ ℕ) (j : Fin d) :
    projExp m j = m (j, 0) + m (j, 1) := by
  simp [projExp]

lemma projExp_liftExp {d : ℕ} (ε : Fin d → Bool) (e : Fin d →₀ ℕ) :
    projExp (liftExp ε e) = e := by
  ext j
  rw [projExp_apply, liftExp_apply, liftExp_apply]
  cases ε j <;> simp

lemma eq_liftExp_of_le_liftExp {d : ℕ} (ε : Fin d → Bool)
    {m : (Fin d × Fin 2) →₀ ℕ} {e : Fin d →₀ ℕ} (hm : m ≤ liftExp ε e) :
    m = liftExp ε (projExp m) := by
  ext ⟨j, b⟩
  have hother : m (j, if ε j then (0 : Fin 2) else (1 : Fin 2)) = 0 := by
    have hle := hm (j, if ε j then (0 : Fin 2) else (1 : Fin 2))
    rw [liftExp_apply] at hle
    cases hε : ε j <;> simp [hε] at hle ⊢ <;> omega
  rw [liftExp_apply, projExp_apply]
  cases hε : ε j <;> fin_cases b <;> simp_all

lemma mvPowerSeries_X_eq_monomial (K : Type*) [Field K] {σ : Type*} [DecidableEq σ] (i : σ) :
    (MvPowerSeries.X i : MvPowerSeries σ K) = MvPowerSeries.monomial (Finsupp.single i 1) 1 := by
  ext e
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_monomial]

/-- Branch restriction ring homomorphism `π_ε : K[[u_j, v_j]] →+* K[[w_j]]`. -/
noncomputable def branchHom (K : Type*) [Field K] {d : ℕ} (ε : Fin d → Bool) :
    MvPowerSeries (Fin d × Fin 2) K →+* MvPowerSeries (Fin d) K where
  toFun f := (fun e => MvPowerSeries.coeff (liftExp ε e) f : MvPowerSeries (Fin d) K)
  map_zero' := by ext e; simp; rfl
  map_one' := by
    ext e
    change MvPowerSeries.coeff (liftExp ε e) 1 = MvPowerSeries.coeff e 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have hiff : liftExp ε e = 0 ↔ e = 0 := by
      constructor
      · intro h; exact liftExp_injective ε (h.trans (liftExp_zero ε).symm)
      · intro h; rw [h, liftExp_zero]
    simp [hiff]
  map_add' f g := by
    ext e
    let bf : MvPowerSeries (Fin d) K := fun e' => MvPowerSeries.coeff (liftExp ε e') f
    let bg : MvPowerSeries (Fin d) K := fun e' => MvPowerSeries.coeff (liftExp ε e') g
    change MvPowerSeries.coeff (liftExp ε e) (f + g) = MvPowerSeries.coeff e (bf + bg)
    rw [map_add, map_add]
    rfl
  map_mul' f g := by
    ext e
    let bf : MvPowerSeries (Fin d) K := fun e' => MvPowerSeries.coeff (liftExp ε e') f
    let bg : MvPowerSeries (Fin d) K := fun e' => MvPowerSeries.coeff (liftExp ε e') g
    change MvPowerSeries.coeff (liftExp ε e) (f * g) = MvPowerSeries.coeff e (bf * bg)
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_bij (fun p _ => (projExp p.1, projExp p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      have h1 : p.1 = liftExp ε (projExp p.1) :=
        eq_liftExp_of_le_liftExp ε (hp ▸ le_self_add)
      have h2 : p.2 = liftExp ε (projExp p.2) :=
        eq_liftExp_of_le_liftExp ε (hp ▸ le_add_self)
      apply liftExp_injective ε
      rw [liftExp_add, ← h1, ← h2, hp]
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
      have h11 := eq_liftExp_of_le_liftExp ε (hp₁ ▸ le_self_add)
      have h12 := eq_liftExp_of_le_liftExp ε (hp₁ ▸ le_add_self)
      have h21 := eq_liftExp_of_le_liftExp ε (hp₂ ▸ le_self_add)
      have h22 := eq_liftExp_of_le_liftExp ε (hp₂ ▸ le_add_self)
      have hfst : projExp p₁.1 = projExp p₂.1 := congrArg Prod.fst heq
      have hsnd : projExp p₁.2 = projExp p₂.2 := congrArg Prod.snd heq
      ext1
      · rw [h11, h21, hfst]
      · rw [h12, h22, hsnd]
    · intro q hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      refine ⟨(liftExp ε q.1, liftExp ε q.2), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal, ← liftExp_add, hq]
      · simp [projExp_liftExp]
    · intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h1 := eq_liftExp_of_le_liftExp ε (hp ▸ le_self_add)
      have h2 := eq_liftExp_of_le_liftExp ε (hp ▸ le_add_self)
      change MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g =
        MvPowerSeries.coeff (liftExp ε (projExp p.1)) f *
        MvPowerSeries.coeff (liftExp ε (projExp p.2)) g
      rw [← h1, ← h2]

lemma branchHom_relGen_eq_zero (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool)
    (ε : Branch isNode) (j : Fin d) :
    branchHom K ε.1 (relGen K isNode j) = 0 := by
  ext e
  change MvPowerSeries.coeff (liftExp ε.1 e) (relGen K isNode j) = 0
  unfold relGen
  by_cases hn : isNode j = true
  · rw [if_pos hn]
    have hmul : (MvPowerSeries.X (j, (0 : Fin 2)) : MvPowerSeries (Fin d × Fin 2) K) *
        MvPowerSeries.X (j, (1 : Fin 2)) =
        MvPowerSeries.monomial (Finsupp.single (j, (0 : Fin 2)) 1 +
          Finsupp.single (j, (1 : Fin 2)) 1) 1 := by
      rw [mvPowerSeries_X_eq_monomial, mvPowerSeries_X_eq_monomial,
          MvPowerSeries.monomial_mul_monomial, mul_one]
    rw [hmul, MvPowerSeries.coeff_monomial]
    split_ifs with h
    · exfalso
      have h0 := DFunLike.congr_fun h (j, (0 : Fin 2))
      have h1 := DFunLike.congr_fun h (j, (1 : Fin 2))
      simp [liftExp_apply] at h0 h1
      cases hε : ε.1 j <;> simp [hε] at h0 h1
    · rfl
  · have hnf : isNode j = false := Bool.eq_false_iff.mpr hn
    rw [if_neg hn, MvPowerSeries.coeff_X]
    split_ifs with h
    · exfalso
      have h1 := DFunLike.congr_fun h (j, (1 : Fin 2))
      have hε : ε.1 j = false := ε.2 j hnf
      simp [liftExp_apply, hε] at h1
    · rfl

/-- Evaluation setting variable `X_j = 0` on `MvPowerSeries (Fin d) K`. -/
noncomputable def evZeroHom (K : Type*) [Field K] {d : ℕ} (j : Fin d) :
    MvPowerSeries (Fin d) K →+* MvPowerSeries (Fin d) K where
  toFun f := (fun e => if e j = 0 then MvPowerSeries.coeff e f else 0 : MvPowerSeries (Fin d) K)
  map_zero' := by ext e; simp; rfl
  map_one' := by
    ext e
    change (if e j = 0 then MvPowerSeries.coeff e 1 else 0) = MvPowerSeries.coeff e 1
    rw [MvPowerSeries.coeff_one]
    by_cases he : e = 0
    · subst he; simp
    · simp [he]
  map_add' f g := by
    ext e
    let ef : MvPowerSeries (Fin d) K := fun e' => if e' j = 0 then MvPowerSeries.coeff e' f else 0
    let eg : MvPowerSeries (Fin d) K := fun e' => if e' j = 0 then MvPowerSeries.coeff e' g else 0
    change (if e j = 0 then MvPowerSeries.coeff e (f + g) else 0) = MvPowerSeries.coeff e (ef + eg)
    rw [map_add, map_add]
    change (if e j = 0 then MvPowerSeries.coeff e f + MvPowerSeries.coeff e g else 0) =
      (if e j = 0 then MvPowerSeries.coeff e f else 0) +
      (if e j = 0 then MvPowerSeries.coeff e g else 0)
    split_ifs <;> simp
  map_mul' f g := by
    ext e
    let ef : MvPowerSeries (Fin d) K := fun e' => if e' j = 0 then MvPowerSeries.coeff e' f else 0
    let eg : MvPowerSeries (Fin d) K := fun e' => if e' j = 0 then MvPowerSeries.coeff e' g else 0
    change (if e j = 0 then MvPowerSeries.coeff e (f * g) else 0) = MvPowerSeries.coeff e (ef * eg)
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    split_ifs with he
    · apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : p.1 j = 0 := by
        have := DFunLike.congr_fun hp j; simp at this; omega
      have hp2 : p.2 j = 0 := by
        have := DFunLike.congr_fun hp j; simp at this; omega
      change MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g =
        (if p.1 j = 0 then MvPowerSeries.coeff p.1 f else 0) *
        (if p.2 j = 0 then MvPowerSeries.coeff p.2 g else 0)
      simp [hp1, hp2]
    · symm
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      change (if p.1 j = 0 then MvPowerSeries.coeff p.1 f else 0) *
        (if p.2 j = 0 then MvPowerSeries.coeff p.2 g else 0) = 0
      by_cases hp1 : p.1 j = 0
      · have hp2 : p.2 j ≠ 0 := by
          intro h2
          have := DFunLike.congr_fun hp j
          simp [hp1, h2] at this
          exact he this.symm
        simp [hp2]
      · simp [hp1]

def ValidExp {d : ℕ} (isNode : Fin d → Bool) (m : (Fin d × Fin 2) →₀ ℕ) : Prop :=
  ∀ j : Fin d, ¬ (relExp isNode j ≤ m)

noncomputable instance instDecidableValidExp {d : ℕ} (isNode : Fin d → Bool)
    (m : (Fin d × Fin 2) →₀ ℕ) : Decidable (ValidExp isNode m) :=
  Classical.propDecidable _

lemma relExp_le_iff {d : ℕ} (isNode : Fin d → Bool) (j : Fin d) (m : (Fin d × Fin 2) →₀ ℕ) :
    relExp isNode j ≤ m ↔
      (isNode j = true ∧ 0 < m (j, 0) ∧ 0 < m (j, 1)) ∨
      (isNode j = false ∧ 0 < m (j, 1)) := by
  unfold relExp
  by_cases hn : isNode j = true
  · rw [if_pos hn]
    constructor
    · intro h
      left
      refine ⟨hn, ?_, ?_⟩
      · have := h (j, 0); simp at this; omega
      · have := h (j, 1); simp at this; omega
    · rintro (⟨_, h0, h1⟩ | ⟨hf, _⟩)
      · intro p
        rcases p with ⟨i, b⟩
        by_cases hi : i = j
        · subst hi
          fin_cases b
          · simp; omega
          · simp; omega
        · simp [hi]
      · simp [hn] at hf
  · have hnf : isNode j = false := Bool.eq_false_iff.mpr hn
    rw [if_neg hn]
    constructor
    · intro h
      right
      refine ⟨hnf, ?_⟩
      have := h (j, 1); simp at this; omega
    · rintro (⟨ht, _⟩ | ⟨_, h1⟩)
      · simp [hnf] at ht
      · intro p
        rcases p with ⟨i, b⟩
        by_cases hi : i = j
        · subst hi
          fin_cases b
          · simp
          · simp; omega
        · simp [hi]

lemma relGen_eq_monomial (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool) (j : Fin d) :
    relGen K isNode j = MvPowerSeries.monomial (relExp isNode j) 1 := by
  unfold relGen relExp
  split_ifs
  · rw [mvPowerSeries_X_eq_monomial, mvPowerSeries_X_eq_monomial,
        MvPowerSeries.monomial_mul_monomial, mul_one]
  · rw [mvPowerSeries_X_eq_monomial]

lemma mem_prodIdeal_of_valid_coeff_zero (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool)
    (f : MvPowerSeries (Fin d × Fin 2) K)
    (hf : ∀ m : (Fin d × Fin 2) →₀ ℕ, ValidExp isNode m → MvPowerSeries.coeff m f = 0) :
    f ∈ prodIdeal K isNode := by
  classical
  let g : Fin d → MvPowerSeries (Fin d × Fin 2) K := fun j =>
    (fun m =>
      if (∀ i : Fin d, i < j → ¬ (relExp isNode i ≤ m + relExp isNode j)) then
        MvPowerSeries.coeff (m + relExp isNode j) f
      else 0 : MvPowerSeries (Fin d × Fin 2) K)
  have hsum : f = ∑ j : Fin d, relGen K isNode j * g j := by
    ext m
    rw [map_sum]
    have hterm : ∀ j : Fin d, MvPowerSeries.coeff m (relGen K isNode j * g j) =
        if relExp isNode j ≤ m ∧ (∀ i : Fin d, i < j → ¬ (relExp isNode i ≤ m)) then
          MvPowerSeries.coeff m f
        else 0 := fun j => by
      rw [relGen_eq_monomial, MvPowerSeries.coeff_monomial_mul]
      split_ifs with h1 h2 h3
      · rw [one_mul]
        change (if ∀ i < j, ¬ (relExp isNode i ≤ m - relExp isNode j + relExp isNode j) then
          MvPowerSeries.coeff (m - relExp isNode j + relExp isNode j) f else 0) = _
        rw [tsub_add_cancel_of_le h1, if_pos h2.2]
      · rw [one_mul]
        change (if ∀ i < j, ¬ (relExp isNode i ≤ m - relExp isNode j + relExp isNode j) then
          MvPowerSeries.coeff (m - relExp isNode j + relExp isNode j) f else 0) = 0
        rw [tsub_add_cancel_of_le h1]
        have hnot : ¬ (∀ i < j, ¬ (relExp isNode i ≤ m)) := fun hh => h2 ⟨h1, hh⟩
        rw [if_neg hnot]
      · exact absurd h3.1 h1
      · rfl
    simp_rw [hterm]
    by_cases hv : ValidExp isNode m
    · rw [hf m hv]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (fun h => hv j h.1)]
    · have hex : ∃ j : Fin d, relExp isNode j ≤ m := by
        unfold ValidExp at hv; push Not at hv; exact hv
      let S : Finset (Fin d) := Finset.univ.filter (fun j => relExp isNode j ≤ m)
      have hS : S.Nonempty := by
        rcases hex with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ := S.min' hS
      have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS
      have hj₀_le : relExp isNode j₀ ≤ m := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_min : ∀ i : Fin d, i < j₀ → ¬ (relExp isNode i ≤ m) := fun i hi hle =>
        not_le_of_gt hi (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩))
      rw [Finset.sum_eq_single j₀]
      · rw [if_pos ⟨hj₀_le, hj₀_min⟩]
      · intro j _ hne
        rw [if_neg]
        intro ⟨hje, hjmin⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hj₀_min j hlt hje
        · exact hjmin j₀ hgt hj₀_le
      · intro h; exact absurd (Finset.mem_univ j₀) h
  rw [hsum]
  exact Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

def canonicalBranch {d : ℕ} (isNode : Fin d → Bool) (m : (Fin d × Fin 2) →₀ ℕ)
    (hm : ValidExp isNode m) : Branch isNode :=
  ⟨fun j => decide (0 < m (j, 1)), fun j hj => by
    rw [decide_eq_false_iff_not]
    intro hpos
    exact hm j ((relExp_le_iff isNode j m).mpr (Or.inr ⟨hj, hpos⟩))⟩

lemma liftExp_canonicalBranch {d : ℕ} (isNode : Fin d → Bool) (m : (Fin d × Fin 2) →₀ ℕ)
    (hm : ValidExp isNode m) :
    liftExp (canonicalBranch isNode m hm).1 (projExp m) = m := by
  ext ⟨j, b⟩
  rw [liftExp_apply, projExp_apply]
  simp only [canonicalBranch]
  by_cases h1 : 0 < m (j, 1)
  · have h0 : m (j, 0) = 0 := by
      by_contra hne
      have h0p : 0 < m (j, 0) := Nat.pos_of_ne_zero hne
      cases hn : isNode j
      · exact hm j ((relExp_le_iff isNode j m).mpr (Or.inr ⟨hn, h1⟩))
      · exact hm j ((relExp_le_iff isNode j m).mpr (Or.inl ⟨hn, h0p, h1⟩))
    fin_cases b <;> simp [h1, h0]
  · have h1z : m (j, 1) = 0 := Nat.eq_zero_of_not_pos h1
    fin_cases b <;> simp [h1z]

lemma validExp_liftExp {d : ℕ} (isNode : Fin d → Bool) (ε : Branch isNode) (e : Fin d →₀ ℕ) :
    ValidExp isNode (liftExp ε.1 e) := by
  intro j hle
  rw [relExp_le_iff] at hle
  rcases hle with ⟨_, h0, h1⟩ | ⟨hf, h1⟩
  · simp [liftExp_apply] at h0 h1
    cases hε : ε.1 j <;> simp [hε] at h0 h1
  · have hε : ε.1 j = false := ε.2 j hf
    simp [liftExp_apply, hε] at h1

lemma isSeminormal_nodeProductRing (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool) :
    IsSeminormal (NodeProductRing K isNode) := by
  let π : ∀ ε : Branch isNode, NodeProductRing K isNode →+* MvPowerSeries (Fin d) K :=
    fun ε => Ideal.Quotient.lift (prodIdeal K isNode) (branchHom K ε.1) (fun f hf => by
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun c a _ ha => by simp [smul_eq_mul, ha]) hf
      rintro _ ⟨j, rfl⟩
      exact branchHom_relGen_eq_zero K isNode ε j)
  let Phi : NodeProductRing K isNode →+* (Branch isNode → MvPowerSeries (Fin d) K) :=
    RingHom.pi π
  have hPhi_inj : Function.Injective Phi := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem]
    apply mem_prodIdeal_of_valid_coeff_zero
    intro m hm
    let ε := canonicalBranch isNode m hm
    have hε : branchHom K ε.1 f = 0 := congrFun hq ε
    have hc : MvPowerSeries.coeff (liftExp ε.1 (projExp m)) f = 0 :=
      congrFun hε (projExp m)
    rwa [liftExp_canonicalBranch] at hc
  let Pair := {t : Fin d × Branch isNode × Branch isNode //
    ∀ i : Fin d, i ≠ t.1 → t.2.1.1 i = t.2.2.1 i}
  let φ : Pair → (Branch isNode → MvPowerSeries (Fin d) K) →+* MvPowerSeries (Fin d) K :=
    fun t => (evZeroHom K t.1.1).comp (Pi.evalRingHom _ t.1.2.1)
  let ψ : Pair → (Branch isNode → MvPowerSeries (Fin d) K) →+* MvPowerSeries (Fin d) K :=
    fun t => (evZeroHom K t.1.1).comp (Pi.evalRingHom _ t.1.2.2)
  have hrange : ∀ F : Branch isNode → MvPowerSeries (Fin d) K,
      F ∈ Set.range Phi ↔ ∀ t : Pair, φ t F = ψ t F := by
    intro F
    constructor
    · rintro ⟨q, rfl⟩ t
      rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
      ext e
      change (if e t.1.1 = 0 then MvPowerSeries.coeff (liftExp t.1.2.1.1 e) f else 0) =
        (if e t.1.1 = 0 then MvPowerSeries.coeff (liftExp t.1.2.2.1 e) f else 0)
      split_ifs with he
      · apply congrArg (fun m => MvPowerSeries.coeff m f)
        ext ⟨i, b⟩
        by_cases hi : i = t.1.1
        · subst hi; simp [liftExp_apply, he]
        · simp [liftExp_apply, t.2 i hi]
      · rfl
    · intro hF
      have hflip : ∀ (s : Finset (Fin d)) (ε₁ ε₂ : Branch isNode) (e : Fin d →₀ ℕ),
          (∀ j : Fin d, ε₁.1 j ≠ ε₂.1 j → j ∈ s ∧ e j = 0) →
          MvPowerSeries.coeff e (F ε₁) = MvPowerSeries.coeff e (F ε₂) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro ε₁ ε₂ e h
          have heq : ε₁ = ε₂ := Subtype.ext (funext fun j => by
            by_contra hne; exact Finset.notMem_empty j (h j hne).1)
          rw [heq]
        | @insert j s hjs ih =>
          intro ε₁ ε₂ e h
          by_cases hjj : ε₁.1 j = ε₂.1 j
          · apply ih ε₁ ε₂ e
            intro i hi
            have ⟨hmem, he0⟩ := h i hi
            refine ⟨(Finset.mem_insert.mp hmem).resolve_left (fun hij => hi (hij ▸ hjj)), he0⟩
          · have hej : e j = 0 := (h j hjj).2
            let εmid : Branch isNode :=
              ⟨Function.update ε₁.1 j (ε₂.1 j), fun i hi => by
                by_cases hij : i = j
                · subst hij; simp [ε₂.2 i hi]
                · simp [hij, ε₁.2 i hi]⟩
            have hstep1 : MvPowerSeries.coeff e (F ε₁) = MvPowerSeries.coeff e (F εmid) := by
              let t : Pair := ⟨(j, ε₁, εmid), fun i hi => by simp [εmid, hi]⟩
              have ht := congrFun (hF t) e
              change (if e j = 0 then MvPowerSeries.coeff e (F ε₁) else 0) =
                (if e j = 0 then MvPowerSeries.coeff e (F εmid) else 0) at ht
              simpa [hej] using ht
            have hstep2 : MvPowerSeries.coeff e (F εmid) = MvPowerSeries.coeff e (F ε₂) := by
              apply ih εmid ε₂ e
              intro i hi
              by_cases hij : i = j
              · subst hij; simp [εmid] at hi
              · have hi' : ε₁.1 i ≠ ε₂.1 i := by simpa [εmid, hij] using hi
                have ⟨hmem, he0⟩ := h i hi'
                exact ⟨(Finset.mem_insert.mp hmem).resolve_left hij, he0⟩
            exact hstep1.trans hstep2
      let f : MvPowerSeries (Fin d × Fin 2) K := fun m =>
        if hm : ValidExp isNode m then
          MvPowerSeries.coeff (projExp m) (F (canonicalBranch isNode m hm))
        else 0
      refine ⟨Ideal.Quotient.mk _ f, funext fun ε => ?_⟩
      ext e
      change MvPowerSeries.coeff (liftExp ε.1 e) f = MvPowerSeries.coeff e (F ε)
      have hv : ValidExp isNode (liftExp ε.1 e) := validExp_liftExp isNode ε e
      change (if hm : ValidExp isNode (liftExp ε.1 e) then
        MvPowerSeries.coeff (projExp (liftExp ε.1 e))
          (F (canonicalBranch isNode (liftExp ε.1 e) hm)) else 0) = _
      rw [dif_pos hv, projExp_liftExp]
      apply hflip Finset.univ
      intro j hne
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hej
      have hpos : 0 < e j := Nat.pos_of_ne_zero hej
      apply hne
      simp only [canonicalBranch, liftExp_apply]
      cases ε.1 j
      · simp
      · simp [hpos]
  have hS_sn : IsSeminormal (Branch isNode → MvPowerSeries (Fin d) K) :=
    isSeminormal_pi fun _ => isSeminormal_mvPowerSeries_fin K d
  have hT_red : ∀ _ : Pair, IsReduced (MvPowerSeries (Fin d) K) :=
    fun _ => (isSeminormal_mvPowerSeries_fin K d).1
  exact isSeminormal_equalizer hS_sn (fun _ => MvPowerSeries (Fin d) K) φ ψ Phi hPhi_inj hrange

/-! ### Section 3: Noetherian Completion-Descent of Seminormality -/

lemma ideal_pow_mono {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (k : ℕ) :
    I ^ k ≤ J ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

lemma algebraMap_mem_maximalIdeal_atPrime {C : Type*} [CommRing C]
    (M : Ideal C) [M.IsPrime] {a : C} (ha : a ∈ M) :
    algebraMap C (Localization.AtPrime M) a ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime M) := by
  rw [IsLocalRing.mem_maximalIdeal]
  intro hu
  rcases hu with ⟨u, hu⟩
  rcases IsLocalization.mk'_surjective M.primeCompl
    ((u⁻¹ : (Localization.AtPrime M)ˣ) : Localization.AtPrime M) with ⟨⟨b, s⟩, hbs⟩
  have hprod : algebraMap C (Localization.AtPrime M) a *
      IsLocalization.mk' (Localization.AtPrime M) b s = 1 := by
    dsimp only at hbs
    rw [← hu, hbs]; exact Units.mul_inv u
  have hmk : IsLocalization.mk' (Localization.AtPrime M) (a * b) s =
      IsLocalization.mk' (Localization.AtPrime M) 1 (1 : M.primeCompl) := by
    rw [← IsLocalization.mk'_one (M := M.primeCompl) (Localization.AtPrime M) a,
        ← IsLocalization.mk'_mul, one_mul] at hprod
    simpa [IsLocalization.mk'_one] using hprod
  rw [IsLocalization.mk'_eq_iff_eq (M := M.primeCompl)] at hmk
  rcases (IsLocalization.eq_iff_exists M.primeCompl (Localization.AtPrime M)).mp hmk with ⟨t, ht⟩
  have hts : (t : C) * (s : C) = (t : C) * (a * b) := by
    simpa [one_mul, mul_one] using ht.symm
  have hmem : (t : C) * (s : C) ∈ M := by
    rw [hts]
    exact M.mul_mem_left (t : C) (M.mul_mem_right b ha)
  exact (M.primeCompl.mul_mem t.2 s.2) hmem

lemma eq_zero_of_mem_maximal_pow_smul {C : Type*} [CommRing C] [IsNoetherianRing C]
    {Q : Type*} [AddCommGroup Q] [Module C Q] [Module.Finite C Q]
    (q : Q)
    (hq : ∀ (M : Ideal C), M.IsMaximal → ∀ k : ℕ, q ∈ (M ^ k) • (⊤ : Submodule C Q)) :
    q = 0 := by
  let ann : Ideal C := (Submodule.span C ({q} : Set Q)).annihilator
  have hann : ann = ⊤ := by
    by_contra hne
    rcases Ideal.exists_le_maximal ann hne with ⟨M, hM, hle⟩
    have : M.IsMaximal := hM
    let L := Localization.AtPrime M
    let QL := LocalizedModule M.primeCompl Q
    let mL : Ideal L := IsLocalRing.maximalIdeal L
    have hmem : ∀ k : ℕ, LocalizedModule.mk q 1 ∈ (mL ^ k) • (⊤ : Submodule L QL) := by
      intro k
      have hk := hq M hM k
      have hmap : ∀ x : Q, x ∈ (M ^ k) • (⊤ : Submodule C Q) →
          LocalizedModule.mk x (1 : M.primeCompl) ∈ (mL ^ k) • (⊤ : Submodule L QL) := by
        intro x hx
        refine Submodule.smul_induction_on hx ?_ ?_
        · intro r hr y _
          have hrm : algebraMap C L r ∈ mL ^ k := by
            have hsub : Ideal.map (algebraMap C L) (M ^ k) ≤ mL ^ k := by
              rw [Ideal.map_pow]
              exact ideal_pow_mono (by
                rw [Ideal.map_le_iff_le_comap]
                intro a ha
                exact algebraMap_mem_maximalIdeal_atPrime M ha) k
            exact hsub (Ideal.mem_map_of_mem _ hr)
          have hsm : LocalizedModule.mk (r • y) (1 : M.primeCompl) =
              (algebraMap C L r) • LocalizedModule.mk y (1 : M.primeCompl) := by
            rw [algebraMap_smul L r (LocalizedModule.mk y (1 : M.primeCompl))]
            rw [← LocalizedModule.mkLinearMap_apply, map_smul]
            rfl
          rw [hsm]
          exact Submodule.smul_mem_smul hrm Submodule.mem_top
        · intro x₁ x₂ hx₁ hx₂
          have : LocalizedModule.mk (x₁ + x₂) (1 : M.primeCompl) =
              LocalizedModule.mk x₁ 1 + LocalizedModule.mk x₂ 1 := by
            rw [← LocalizedModule.mkLinearMap_apply, map_add]; rfl
          rw [this]
          exact add_mem hx₁ hx₂
      exact hmap q hk
    have hinf : LocalizedModule.mk q (1 : M.primeCompl) ∈
        ⨅ k : ℕ, (mL ^ k) • (⊤ : Submodule L QL) :=
      (Submodule.mem_iInf _).mpr hmem
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing mL (IsLocalRing.maximalIdeal.isMaximal L).ne_top]
      at hinf
    have h0 : LocalizedModule.mk q (1 : M.primeCompl) = 0 := (Submodule.mem_bot L).mp hinf
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
    rcases h0 with ⟨s, hs⟩
    have hsq : (s : C) • q = 0 := by simpa [Submonoid.smul_def] using hs
    have hs_ann : (s : C) ∈ ann := by
      rw [Submodule.mem_annihilator]
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      rw [smul_comm, hsq, smul_zero]
    exact s.2 (hle hs_ann)
  have h1 : (1 : C) ∈ ann := hann.symm ▸ Submodule.mem_top
  rw [Submodule.mem_annihilator] at h1
  simpa using h1 q (Submodule.subset_span (Set.mem_singleton q))

noncomputable def adicOfRingHom {C : Type*} [CommRing C] (M : Ideal C) :
    C →+* AdicCompletion M C where
  toFun := AdicCompletion.of M C
  map_one' := by
    apply AdicCompletion.ext; intro j
    rw [AdicCompletion.val_one, ← AdicCompletion.eval_apply, AdicCompletion.eval_of]; rfl
  map_mul' x y := by
    apply AdicCompletion.ext; intro j
    rw [AdicCompletion.val_mul, ← AdicCompletion.eval_apply, ← AdicCompletion.eval_apply,
        ← AdicCompletion.eval_apply, AdicCompletion.eval_of, AdicCompletion.eval_of,
        AdicCompletion.eval_of]; rfl
  map_zero' := map_zero _
  map_add' := map_add _

lemma isSeminormal_of_adicCompletion_maximal {C : Type*} [CommRing C] [IsNoetherianRing C]
    (hcomp : ∀ M : Ideal C, M.IsMaximal → IsSeminormal (AdicCompletion M C)) :
    IsSeminormal C := by
  have hred : IsReduced C := by
    refine ⟨fun x ⟨n, hn⟩ => ?_⟩
    apply eq_zero_of_mem_maximal_pow_smul (C := C) (Q := C) x
    intro M hM k
    have : IsReduced (AdicCompletion M C) := (hcomp M hM).1
    have hxhatn : (adicOfRingHom M x) ^ n = 0 := by
      rw [← map_pow, hn, map_zero]
    have hxhat0 : adicOfRingHom M x = 0 := IsReduced.eq_zero _ ⟨n, hxhatn⟩
    have hev : AdicCompletion.eval M C k (AdicCompletion.of M C x) = 0 := by
      change AdicCompletion.eval M C k (adicOfRingHom M x) = 0
      rw [hxhat0, map_zero]
    rw [AdicCompletion.eval_of] at hev
    exact (Submodule.Quotient.mk_eq_zero _).mp hev
  refine ⟨hred, fun b c hbc => ?_⟩
  have hfg : (Submodule.span C ({b} : Set C)).annihilator.FG := IsNoetherian.noetherian _
  rcases hfg with ⟨S, hS⟩
  let m := Fintype.card S
  let eS : Fin m ≃ S := (Fintype.equivFin S).symm
  let rGen : Fin m → C := fun i => (eS i : C)
  have hrGen_mul : ∀ i : Fin m, rGen i * b = 0 := fun i => by
    have hmem : rGen i ∈ (Submodule.span C ({b} : Set C)).annihilator := by
      rw [← hS]; exact Ideal.subset_span (eS i).2
    rw [Submodule.mem_annihilator] at hmem
    simpa [smul_eq_mul] using hmem b (Submodule.subset_span (Set.mem_singleton b))
  let Mod := C × C × (Fin m → C)
  let Φ : C →ₗ[C] Mod :=
    LinearMap.prod (LinearMap.mulLeft C b)
      (LinearMap.prod (LinearMap.mulLeft C c)
        (LinearMap.pi fun i => LinearMap.mulLeft C (rGen i)))
  let N : Submodule C Mod := LinearMap.range Φ
  let Q := Mod ⧸ N
  let v : Mod := (c, b ^ 2, 0)
  have hv_zero : N.mkQ v = 0 := by
    apply eq_zero_of_mem_maximal_pow_smul (C := C) (Q := Q) (N.mkQ v)
    intro M hM k
    have hSN := hcomp M hM
    have : IsReduced (AdicCompletion M C) := hSN.1
    let ofR := adicOfRingHom M
    have hbc_hat : (ofR b) ^ 3 = (ofR c) ^ 2 := by rw [← map_pow, ← map_pow, hbc]
    rcases hSN.2 (ofR b) (ofR c) hbc_hat with ⟨ahat, ha2, ha3⟩
    have hba : ofR b * ahat = ofR c := by rw [← ha2, ← ha3]; ring
    have hca : ofR c * ahat = ofR (b ^ 2) := by rw [← ha3, map_pow, ← ha2]; ring
    have hra : ∀ i : Fin m, ofR (rGen i) * ahat = 0 := fun i => by
      apply IsReduced.eq_zero (ofR (rGen i) * ahat)
      refine ⟨2, ?_⟩
      calc (ofR (rGen i) * ahat) ^ 2 = ofR (rGen i ^ 2) * ahat ^ 2 := by rw [map_pow]; ring
        _ = ofR (rGen i ^ 2) * ofR b := by rw [ha2]
        _ = ofR (rGen i * (rGen i * b)) := by rw [← map_mul]; ring_nf
        _ = ofR 0 := by rw [hrGen_mul i, mul_zero]
        _ = 0 := map_zero ofR
    rcases Submodule.Quotient.mk_surjective (M ^ k • (⊤ : Submodule C C))
      (AdicCompletion.eval M C k ahat) with ⟨ak, hak⟩
    have hak' : AdicCompletion.eval M C k ahat =
        AdicCompletion.eval M C k (ofR ak) := by
      rw [← hak]; exact (AdicCompletion.eval_of M C k ak).symm
    have hev_eq : ∀ z : C, AdicCompletion.eval M C k (ofR z * ahat) =
        AdicCompletion.eval M C k (ofR (z * ak)) := fun z => by
      rw [AdicCompletion.eval_apply, AdicCompletion.val_mul]
      have h1 : ahat.val k = (ofR ak).val k := by
        rw [← AdicCompletion.eval_apply, ← AdicCompletion.eval_apply, hak']
      rw [h1, ← AdicCompletion.val_mul, ← AdicCompletion.eval_apply, ← map_mul]
    have hmem_Mk : ∀ z w : C, ofR z * ahat = ofR w → w - z * ak ∈ M ^ k := fun z w hzw => by
      have h1 : AdicCompletion.eval M C k (ofR (w - z * ak)) = 0 := by
        rw [map_sub, map_sub, ← hzw, hev_eq z, sub_self]
      change AdicCompletion.eval M C k (AdicCompletion.of M C (w - z * ak)) = 0 at h1
      rw [AdicCompletion.eval_of] at h1
      have h3 := (Submodule.Quotient.mk_eq_zero _).mp h1
      rwa [smul_eq_mul, Ideal.mul_top] at h3
    have h1 : c - b * ak ∈ M ^ k := hmem_Mk b c hba
    have h2 : b ^ 2 - c * ak ∈ M ^ k := hmem_Mk c (b ^ 2) hca
    have h3 : ∀ i : Fin m, 0 - rGen i * ak ∈ M ^ k := fun i =>
      hmem_Mk (rGen i) 0 (by simpa using hra i)
    have hvΦ : v - Φ ak ∈ (M ^ k) • (⊤ : Submodule C Mod) := by
      have hdecomp : v - Φ ak =
          (c - b * ak) • ((1 : C), (0 : C), (0 : Fin m → C)) +
          (b ^ 2 - c * ak) • ((0 : C), (1 : C), (0 : Fin m → C)) +
          ∑ i : Fin m, (0 - rGen i * ak) •
            ((0 : C), (0 : C), Pi.single i (1 : C)) := by
        refine Prod.ext ?_ (Prod.ext ?_ (funext fun j => ?_))
        · simp [v, Φ, smul_eq_mul, Prod.fst_sum]; rfl
        · simp [v, Φ, smul_eq_mul, Prod.snd_sum, Prod.fst_sum]; rfl
        · simp [v, Φ, smul_eq_mul, Prod.snd_sum, Pi.single_apply]
          change 0 - rGen j * ak = -(rGen j * ak)
          ring
      rw [hdecomp]
      refine add_mem (add_mem (Submodule.smul_mem_smul h1 Submodule.mem_top)
        (Submodule.smul_mem_smul h2 Submodule.mem_top)) ?_
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h3 i) Submodule.mem_top
    have hqeq : N.mkQ v = N.mkQ (v - Φ ak) := by
      rw [map_sub]
      have hzero : N.mkQ (Φ ak) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr ⟨ak, rfl⟩
      rw [hzero, sub_zero]
    rw [hqeq]
    refine Submodule.smul_induction_on hvΦ ?_ ?_
    · intro r hr y _
      rw [map_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro x₁ x₂ hx₁ hx₂
      rw [map_add]
      exact add_mem hx₁ hx₂
  have hvN : v ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hv_zero
  rcases hvN with ⟨x, hx⟩
  have hbx : b * x = c := congrArg Prod.fst hx
  have hcx : c * x = b ^ 2 := congrArg (fun p => p.2.1) hx
  have hrx_gen : ∀ i : Fin m, rGen i * x = 0 := fun i =>
    congrFun (congrArg (fun p => p.2.2) hx) i
  have hrx_all : ∀ r : C, r * b = 0 → r * x = 0 := fun r hrb => by
    have hr_ann : r ∈ Ideal.span (S : Set C) := by
      rw [hS, Submodule.mem_annihilator]
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨t, rfl⟩
      simp only [smul_eq_mul]
      calc r * (t * b) = t * (r * b) := by ring
        _ = 0 := by rw [hrb, mul_zero]
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv => by rw [add_mul, hu, hv, add_zero])
      (fun t u _ hu => by rw [smul_eq_mul, mul_assoc, hu, mul_zero]) hr_ann
    intro s hs
    let i := eS.symm ⟨s, hs⟩
    have hi : rGen i = s := by simp [rGen, i]
    rw [← hi]; exact hrx_gen i
  let r : C := x ^ 2 - b
  have hrb : r * b = 0 := by
    calc r * b = x * (b * x) - b ^ 2 := by dsimp [r]; ring
      _ = c * x - b ^ 2 := by rw [hbx]; ring
      _ = 0 := by rw [hcx, sub_self]
  have hrx : r * x = 0 := hrx_all r hrb
  have hr2 : r ^ 2 = 0 := by
    calc r ^ 2 = (r * x) * x - r * b := by dsimp [r]; ring
      _ = 0 := by rw [hrx, hrb]; ring
  have hx2 : x ^ 2 = b := sub_eq_zero.mp (IsReduced.eq_zero r ⟨2, hr2⟩)
  have hx3 : x ^ 3 = c := by calc x ^ 3 = x ^ 2 * x := by ring
    _ = b * x := by rw [hx2]
    _ = c := hbx
  exact ⟨x, hx2, hx3⟩

/-- Generic algebra hom from a `PiTensorProduct` induced by a family of algebra homs. -/
noncomputable def piTensorAlgHom {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    {A : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)]
    {S : Type*} [CommSemiring S] [Algebra R S]
    (f : ∀ i, A i →ₐ[R] S) :
    PiTensorProduct R A →ₐ[R] S :=
  let ml : MultilinearMap R A S :=
    { toFun := fun v => ∏ i : ι, f i (v i)
      map_update_add' := fun v i x y => by
        classical
        have h1 : ∀ w : ∀ j, A j,
            ∏ j : ι, f j (w j) = f i (w i) * ∏ j ∈ Finset.univ.erase i, f j (w j) :=
          fun w => (Finset.mul_prod_erase Finset.univ (fun j => f j (w j)) (Finset.mem_univ i)).symm
        rw [h1, h1, h1]
        simp only [Function.update_self, map_add, add_mul]
        have hrest : ∀ z : A i,
            ∏ j ∈ Finset.univ.erase i, f j (Function.update v i z j) =
            ∏ j ∈ Finset.univ.erase i, f j (v j) := fun z =>
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest, hrest, hrest]
      map_update_smul' := fun v i r x => by
        classical
        have h1 : ∀ w : ∀ j, A j,
            ∏ j : ι, f j (w j) = f i (w i) * ∏ j ∈ Finset.univ.erase i, f j (w j) :=
          fun w => (Finset.mul_prod_erase Finset.univ (fun j => f j (w j)) (Finset.mem_univ i)).symm
        rw [h1, h1]
        simp only [Function.update_self, map_smul, smul_mul_assoc]
        congr 1; congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
            Function.update_of_ne (Finset.ne_of_mem_erase hj)] }
  let lm : PiTensorProduct R A →ₗ[R] S := PiTensorProduct.lift ml
  { toFun := lm
    map_zero' := map_zero lm
    map_add' := map_add lm
    map_one' := by
      change lm (PiTensorProduct.tprod R (1 : ∀ i, A i)) = 1
      simp [lm, ml]
    map_mul' := fun x y => by
      refine PiTensorProduct.induction_on x (fun r₁ v => ?_) (fun x₁ x₂ hx₁ hx₂ => ?_)
      · refine PiTensorProduct.induction_on y (fun r₂ w => ?_) (fun y₁ y₂ hy₁ hy₂ => ?_)
        · rw [smul_mul_assoc, map_smul, mul_smul_comm, map_smul, PiTensorProduct.tprod_mul_tprod]
          rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm]
          congr 1; congr 1
          simp only [lm, PiTensorProduct.lift.tprod, ml, MultilinearMap.coe_mk, Pi.mul_apply,
            map_mul, Finset.prod_mul_distrib]
        · rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add]
      · rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul]
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one]
      congr 1
      change lm (PiTensorProduct.tprod R (1 : ∀ i, A i)) = 1
      simp [lm, ml] }

lemma piTensorAlgHom_tprod {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)]
    {S : Type*} [CommSemiring S] [Algebra R S]
    (f : ∀ i, A i →ₐ[R] S) (v : ∀ i, A i) :
    piTensorAlgHom f (PiTensorProduct.tprod R v) = ∏ i : ι, f i (v i) := by
  simp [piTensorAlgHom]

/-- Factor inclusion `ι_j : A →ₐ[R] PiTensorProduct R (fun _ : Fin d => A)`. -/
noncomputable def factorAlgHom (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
    {d : ℕ} (j : Fin d) :
    A →ₐ[R] PiTensorProduct R (fun _ : Fin d => A) where
  toFun a := PiTensorProduct.tprod R (Function.update (1 : Fin d → A) j a)
  map_one' := by
    have : Function.update (1 : Fin d → A) j 1 = 1 := by
      ext i; by_cases h : i = j <;> simp [h]
    rw [this]; rfl
  map_mul' a b := by
    rw [PiTensorProduct.tprod_mul_tprod]
    congr 1
    ext i
    by_cases h : i = j <;> simp [h]
  map_zero' := by
    simp [(PiTensorProduct.tprod R (s := fun _ : Fin d => A)).map_update_zero 1 j]
  map_add' a b :=
    (PiTensorProduct.tprod R (s := fun _ : Fin d => A)).map_update_add 1 j a b
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hsm : Function.update (1 : Fin d → A) j (r • (1 : A)) =
        Function.update (1 : Fin d → A) j (r • ((1 : Fin d → A) j)) := rfl
    rw [hsm, (PiTensorProduct.tprod R (s := fun _ : Fin d => A)).map_update_smul]
    have : Function.update (1 : Fin d → A) j ((1 : Fin d → A) j) = 1 := by
      ext i; by_cases h : i = j <;> simp [h]
    rw [this]; rfl

lemma tprod_eq_prod_factorAlgHom (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
    {d : ℕ} (v : Fin d → A) :
    PiTensorProduct.tprod R v = ∏ j : Fin d, factorAlgHom R A j (v j) := by
  have hprod : ∀ (s : Finset (Fin d)),
      ∏ j ∈ s, PiTensorProduct.tprod R (Function.update (1 : Fin d → A) j (v j)) =
      PiTensorProduct.tprod R (fun i => if i ∈ s then v i else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
      rfl
    | @insert j s hjs ih =>
      rw [Finset.prod_insert hjs, ih, PiTensorProduct.tprod_mul_tprod]
      congr 1
      ext i
      by_cases hij : i = j
      · subst hij; simp [hjs]
      · simp [hij]
  simpa [factorAlgHom] using (hprod Finset.univ).symm

lemma finiteType_piTensorProduct (K B : Type*) [Field K] [CommRing B] [Algebra K B]
    [hft : Algebra.FiniteType K B] (d : ℕ) :
    Algebra.FiniteType K (PiTensorProduct K (fun _ : Fin d => B)) := by
  classical
  rcases hft.out with ⟨S, hS⟩
  refine ⟨⟨Finset.univ.biUnion fun j : Fin d => S.image (factorAlgHom K B j), ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  refine PiTensorProduct.induction_on x (fun r v => ?_) (fun a b ha hb => add_mem ha hb)
  refine Subalgebra.smul_mem _ ?_ r
  rw [tprod_eq_prod_factorAlgHom]
  refine Subalgebra.prod_mem _ fun j _ => ?_
  have hv : v j ∈ Algebra.adjoin K (S : Set B) := hS.symm ▸ Algebra.mem_top
  have hmap : factorAlgHom K B j (v j) ∈
      Algebra.adjoin K ((S.image (factorAlgHom K B j) : Finset _) : Set _) := by
    rw [Finset.coe_image, ← AlgHom.map_adjoin]
    exact ⟨v j, hv, rfl⟩
  refine Algebra.adjoin_mono ?_ hmap
  intro z hz
  simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ]
  exact ⟨j, trivial, hz⟩

/-- Nullstellensatz: every maximal ideal of a finitely generated algebra over an algebraically
closed field is the kernel of a `K`-algebra homomorphism into `K`. -/
lemma exists_algHom_ker_eq {K C : Type*} [Field K] [IsAlgClosed K]
    [CommRing C] [Algebra K C] [hft : Algebra.FiniteType K C]
    (M : Ideal C) [hM : M.IsMaximal] :
    ∃ χ : C →ₐ[K] K, RingHom.ker χ.toRingHom = M := by
  classical
  rcases hft.out with ⟨S, hS⟩
  let π : MvPolynomial S K →ₐ[K] C := MvPolynomial.aeval (Subtype.val : S → C)
  have hπ_surj : Function.Surjective π := by
    intro c
    have hc : c ∈ Algebra.adjoin K (S : Set C) := hS.symm ▸ Algebra.mem_top
    have hrange : AlgHom.range π = Algebra.adjoin K (S : Set C) := by
      rw [MvPolynomial.aeval_range, Subtype.range_coe]
    rw [← hrange] at hc
    exact hc
  let I : Ideal (MvPolynomial S K) := M.comap π.toRingHom
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial S K) ∈ I := htop.symm ▸ Submodule.mem_top
    have : (1 : C) ∈ M := by simpa [I] using h1
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M this isUnit_one)
  have hrad_ne : I.radical ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial S K) ∈ I.radical := htop.symm ▸ Submodule.mem_top
    rcases h1 with ⟨n, hn⟩
    rw [one_pow] at hn
    exact hI_ne (Ideal.eq_top_of_isUnit_mem I hn isUnit_one)
  have hzl_ne : (MvPolynomial.zeroLocus K I).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hvan := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := K) (K := K) I
    rw [hemp] at hvan
    have h1 : (1 : MvPolynomial S K) ∈ I.radical := by
      rw [← hvan]
      intro p hp
      exact False.elim hp
    exact hrad_ne (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  rcases hzl_ne with ⟨p, hp⟩
  let ev : MvPolynomial S K →ₐ[K] K := MvPolynomial.aeval p
  have hker_le : RingHom.ker π.toRingHom ≤ RingHom.ker ev.toRingHom := by
    intro f hf
    have hfI : f ∈ I := by
      change π f ∈ M
      have h0 : π f = 0 := hf
      rw [h0]
      exact M.zero_mem
    exact hp f hfI
  let eQ : (MvPolynomial S K ⧸ RingHom.ker π.toRingHom) ≃ₐ[K] C :=
    Ideal.quotientKerAlgEquivOfSurjective hπ_surj
  let evQ : (MvPolynomial S K ⧸ RingHom.ker π.toRingHom) →ₐ[K] K :=
    Ideal.Quotient.liftₐ (RingHom.ker π.toRingHom) ev (fun f hf => hker_le hf)
  let χ : C →ₐ[K] K := evQ.comp eQ.symm.toAlgHom
  refine ⟨χ, ?_⟩
  have hle : M ≤ RingHom.ker χ.toRingHom := by
    intro c hc
    rcases hπ_surj c with ⟨f, rfl⟩
    have hfI : f ∈ I := hc
    have h1 : eQ.symm (π f) = Ideal.Quotient.mk _ f := by
      apply eQ.injective
      rw [eQ.apply_symm_apply]
      rfl
    change evQ (eQ.symm (π f)) = 0
    rw [h1]
    exact hp f hfI
  have hne : RingHom.ker χ.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : C) ∈ RingHom.ker χ.toRingHom := htop.symm ▸ Submodule.mem_top
    have : (1 : K) = 0 := by simp at h1
    exact one_ne_zero this
  exact ((hM.eq_of_le hne hle)).symm

/-- Maximal ideal of `T = B^{\otimes_K d}` splits as `⨆ j, map ι_j 𝔪_j`. -/
lemma maximal_eq_iSup_map {K B : Type*} [Field K] [CommRing B] [Algebra K B] {d : ℕ}
    (χ : PiTensorProduct K (fun _ : Fin d => B) →ₐ[K] K) :
    RingHom.ker χ.toRingHom =
      ⨆ j : Fin d, Ideal.map (factorAlgHom K B j).toRingHom
        (RingHom.ker (χ.comp (factorAlgHom K B j)).toRingHom) := by
  classical
  let T := PiTensorProduct K (fun _ : Fin d => B)
  let ι := fun j : Fin d => factorAlgHom K B j
  let χj := fun j : Fin d => χ.comp (ι j)
  let J : Ideal T := ⨆ j : Fin d, Ideal.map (ι j).toRingHom (RingHom.ker (χj j).toRingHom)
  apply le_antisymm
  · have hsub : ∀ t : T, t - algebraMap K T (χ t) ∈ J := by
      intro t
      refine PiTensorProduct.induction_on t (fun r v => ?_) (fun a b ha hb => ?_)
      · rw [map_smul, Algebra.smul_def, Algebra.smul_def, map_mul]
        change algebraMap K T r * PiTensorProduct.tprod K v -
            algebraMap K T r * algebraMap K T (χ (PiTensorProduct.tprod K v)) ∈ J
        rw [← mul_sub]
        refine J.mul_mem_left _ ?_
        have hprod : ∀ s : Finset (Fin d),
            (∏ j ∈ s, ι j (v j)) - algebraMap K T (∏ j ∈ s, χj j (v j)) ∈ J := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert j s hjs ih =>
            rw [Finset.prod_insert hjs, Finset.prod_insert hjs, map_mul]
            have hdecomp :
                ι j (v j) * (∏ i ∈ s, ι i (v i)) -
                  algebraMap K T (χj j (v j)) * algebraMap K T (∏ i ∈ s, χj i (v i)) =
                ι j (v j - algebraMap K B (χj j (v j))) * (∏ i ∈ s, ι i (v i)) +
                algebraMap K T (χj j (v j)) *
                  ((∏ i ∈ s, ι i (v i)) - algebraMap K T (∏ i ∈ s, χj i (v i))) := by
              rw [map_sub, AlgHom.commutes]; ring
            rw [hdecomp]
            refine J.add_mem ?_ (J.mul_mem_left _ ih)
            have hmem : v j - algebraMap K B (χj j (v j)) ∈ RingHom.ker (χj j).toRingHom := by
              simp [RingHom.mem_ker]
            have hmap : ι j (v j - algebraMap K B (χj j (v j))) ∈ J :=
              le_iSup (fun j : Fin d =>
                Ideal.map (ι j).toRingHom (RingHom.ker (χj j).toRingHom)) j
                (Ideal.mem_map_of_mem _ hmem)
            exact J.mul_mem_right _ hmap
        have hall := hprod Finset.univ
        have hχv : χ (PiTensorProduct.tprod K v) = ∏ j : Fin d, χj j (v j) := by
          rw [tprod_eq_prod_factorAlgHom, map_prod]; rfl
        rw [hχv, tprod_eq_prod_factorAlgHom]
        exact hall
      · rw [map_add, map_add]
        have : a + b - (algebraMap K T (χ a) + algebraMap K T (χ b)) =
            (a - algebraMap K T (χ a)) + (b - algebraMap K T (χ b)) := by ring
        rw [this]; exact J.add_mem ha hb
    intro t ht
    have := hsub t
    have h0 : χ t = 0 := ht
    rw [h0, map_zero, sub_zero] at this
    exact this
  · refine iSup_le fun j => ?_
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    exact hb

/-! ### Reusable power-series ideal membership lemma -/

lemma mvPowerSeries_X_eq_monomial' (K : Type*) [Field K] {σ : Type*} [DecidableEq σ] (i : σ) :
    (MvPowerSeries.X i : MvPowerSeries σ K) = MvPowerSeries.monomial (Finsupp.single i 1) 1 := by
  ext e
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_monomial]

lemma mem_span_monomials_of_support_covered {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]
    {E : Finset (σ →₀ ℕ)} (f : MvPowerSeries σ K)
    (hf : ∀ m : σ →₀ ℕ, MvPowerSeries.coeff m f ≠ 0 → ∃ e ∈ E, e ≤ m) :
    f ∈ Ideal.span ((fun e => MvPowerSeries.monomial e (1 : K)) '' (E : Set (σ →₀ ℕ))) := by
  classical
  let n := Fintype.card E
  let eE : Fin n ≃ E := (Fintype.equivFin E).symm
  let expAt : Fin n → (σ →₀ ℕ) := fun i => (eE i : σ →₀ ℕ)
  let g : Fin n → MvPowerSeries σ K := fun j =>
    (fun m =>
      if (∀ i : Fin n, i < j → ¬ (expAt i ≤ m + expAt j)) then
        MvPowerSeries.coeff (m + expAt j) f
      else 0 : MvPowerSeries σ K)
  have hsum : f = ∑ j : Fin n, MvPowerSeries.monomial (expAt j) (1 : K) * g j := by
    ext m
    rw [map_sum]
    have hterm : ∀ j : Fin n,
        MvPowerSeries.coeff m (MvPowerSeries.monomial (expAt j) (1 : K) * g j) =
        if expAt j ≤ m ∧ (∀ i : Fin n, i < j → ¬ (expAt i ≤ m)) then
          MvPowerSeries.coeff m f
        else 0 := fun j => by
      rw [MvPowerSeries.coeff_monomial_mul]
      split_ifs with h1 h2 h3
      · rw [one_mul]
        change (if ∀ i < j, ¬ (expAt i ≤ m - expAt j + expAt j) then
          MvPowerSeries.coeff (m - expAt j + expAt j) f else 0) = _
        rw [tsub_add_cancel_of_le h1, if_pos h2.2]
      · rw [one_mul]
        change (if ∀ i < j, ¬ (expAt i ≤ m - expAt j + expAt j) then
          MvPowerSeries.coeff (m - expAt j + expAt j) f else 0) = 0
        rw [tsub_add_cancel_of_le h1]
        have hnot : ¬ (∀ i < j, ¬ (expAt i ≤ m)) := fun hh => h2 ⟨h1, hh⟩
        rw [if_neg hnot]
      · exact absurd h3.1 h1
      · rfl
    simp_rw [hterm]
    by_cases h0 : MvPowerSeries.coeff m f = 0
    · rw [h0]; symm; apply Finset.sum_eq_zero; intro j _; split_ifs <;> simp
    · rcases hf m h0 with ⟨e, heE, hem⟩
      let S : Finset (Fin n) := Finset.univ.filter (fun j => expAt j ≤ m)
      have hS : S.Nonempty :=
        ⟨eE.symm ⟨e, heE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [expAt] using hem⟩⟩
      let j₀ := S.min' hS
      have hj₀_le : expAt j₀ ≤ m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hj₀_min : ∀ i : Fin n, i < j₀ → ¬ (expAt i ≤ m) := fun i hi hle =>
        not_le_of_gt hi (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩))
      rw [Finset.sum_eq_single j₀]
      · rw [if_pos ⟨hj₀_le, hj₀_min⟩]
      · intro j _ hne
        rw [if_neg]
        intro ⟨hje, hjmin⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hj₀_min j hlt hje
        · exact hjmin j₀ hgt hj₀_le
      · intro h; exact absurd (Finset.mem_univ j₀) h
  rw [hsum]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
  exact ⟨expAt j, (eE j).2, rfl⟩

lemma monomial_eq_prod_X_pow {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ →₀ ℕ) :
    (MvPowerSeries.monomial e (1 : K)) =
      ∏ p : σ, (MvPowerSeries.X p : MvPowerSeries σ K) ^ (e p) := by
  have hpow : ∀ (p : σ) (k : ℕ),
      (MvPowerSeries.X p : MvPowerSeries σ K) ^ k =
        MvPowerSeries.monomial (Finsupp.single p k) 1 := by
    intro p k
    induction k with
    | zero => simp [MvPowerSeries.monomial_zero_eq_C]
    | succ k ih =>
      rw [pow_succ, ih, mvPowerSeries_X_eq_monomial', MvPowerSeries.monomial_mul_monomial,
          mul_one, Finsupp.single_add]
  have hprod : ∀ (s : Finset σ),
      ∏ p ∈ s, MvPowerSeries.monomial (Finsupp.single p (e p)) (1 : K) =
        MvPowerSeries.monomial (∑ p ∈ s, Finsupp.single p (e p)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MvPowerSeries.monomial_zero_eq_C]
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps, ih, MvPowerSeries.monomial_mul_monomial, mul_one,
          Finset.sum_insert hps]
  simp_rw [hpow]
  rw [hprod Finset.univ]
  congr 1
  ext p
  simp

/-- Total degree of a finitely supported exponent on a finite type. -/
def totalDeg {σ : Type*} [Fintype σ] (e : σ →₀ ℕ) : ℕ := ∑ p : σ, e p

lemma totalDeg_add {σ : Type*} [Fintype σ] (e₁ e₂ : σ →₀ ℕ) :
    totalDeg (e₁ + e₂) = totalDeg e₁ + totalDeg e₂ := by
  simp [totalDeg, Finset.sum_add_distrib]

lemma exists_le_of_totalDeg_ge {σ : Type*} [Fintype σ] [DecidableEq σ] :
    ∀ (N : ℕ) (m : σ →₀ ℕ), N ≤ totalDeg m → ∃ e : σ →₀ ℕ, totalDeg e = N ∧ e ≤ m := by
  intro N
  induction N with
  | zero =>
    intro m _
    exact ⟨0, by simp [totalDeg], bot_le⟩
  | succ N ih =>
    intro m hm
    have hpos : 0 < ∑ p : σ, m p := by dsimp [totalDeg] at hm; omega
    have hex : ∃ p : σ, 0 < m p := by
      by_contra hall
      push Not at hall
      have h0 : ∑ p : σ, m p = 0 :=
        Finset.sum_eq_zero fun p _ => Nat.eq_zero_of_le_zero (hall p)
      omega
    rcases hex with ⟨p₀, hp₀⟩
    let m' : σ →₀ ℕ := m - Finsupp.single p₀ 1
    have hm'_le : m' ≤ m := tsub_le_self
    have hm'_add : m' + Finsupp.single p₀ 1 = m := by
      ext p
      by_cases hp : p = p₀
      · subst hp; simp [m']; omega
      · simp [m', hp]
    have hdeg' : totalDeg m' + 1 = totalDeg m := by
      have := totalDeg_add m' (Finsupp.single p₀ 1)
      rw [hm'_add] at this
      have hs : totalDeg (Finsupp.single p₀ 1) = 1 := by
        simp [totalDeg, Finsupp.single_apply]
      rw [hs] at this; exact this.symm
    rcases ih m' (by omega) with ⟨e', he'_deg, he'_le⟩
    refine ⟨e' + Finsupp.single p₀ 1, ?_, ?_⟩
    · rw [totalDeg_add, he'_deg]; simp [totalDeg, Finsupp.single_apply]
    · rw [← hm'_add]; exact add_le_add he'_le le_rfl

lemma coeff_eq_zero_of_mem_ker_constCoeff_pow {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {N : ℕ} {f : MvPowerSeries σ K}
    (hf : f ∈ (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := K))) ^ N)
    {m : σ →₀ ℕ} (hm : totalDeg m < N) :
    MvPowerSeries.coeff m f = 0 := by
  induction N generalizing f m with
  | zero => omega
  | succ N ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      rw [MvPowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hdeg : totalDeg x.1 + totalDeg x.2 = totalDeg m := by
        rw [← totalDeg_add, hx]
      by_cases hx2 : x.2 = 0
      · have hcb : MvPowerSeries.coeff x.2 b = 0 := by
          rw [hx2]; exact hb
        simp [hcb]
      · have hpos : 0 < totalDeg x.2 := by
          by_contra h0
          have hz : ∀ p, x.2 p = 0 := fun p => by
            have := Finset.single_le_sum (f := fun p => x.2 p) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ p)
            dsimp [totalDeg] at h0; omega
          exact hx2 (Finsupp.ext hz)
        have hlt : totalDeg x.1 < N := by omega
        rw [ih ha hlt, zero_mul]
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]

lemma mem_ker_constCoeff_pow_of_coeff_zero {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    [DecidableEq σ] (N : ℕ) (f : MvPowerSeries σ K)
    (hf : ∀ m : σ →₀ ℕ, totalDeg m < N → MvPowerSeries.coeff m f = 0) :
    f ∈ (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := K))) ^ N := by
  classical
  let box : Finset (σ →₀ ℕ) :=
    (Fintype.piFinset (fun _ : σ => Finset.range (N + 1))).image Finsupp.equivFunOnFinite.symm
  let E : Finset (σ →₀ ℕ) := box.filter (fun e => totalDeg e = N)
  have hcov : ∀ m : σ →₀ ℕ, MvPowerSeries.coeff m f ≠ 0 → ∃ e ∈ E, e ≤ m := by
    intro m hm
    have hge : N ≤ totalDeg m := by
      by_contra hlt; push Not at hlt; exact hm (hf m hlt)
    rcases exists_le_of_totalDeg_ge N m hge with ⟨e, he_deg, he_le⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨?_, he_deg⟩, he_le⟩
    rw [Finset.mem_image]
    refine ⟨fun p => e p, Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr ?_, ?_⟩
    · have : e p ≤ ∑ q : σ, e q :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      dsimp [totalDeg] at he_deg; omega
    · ext p; simp
  have hmem := mem_span_monomials_of_support_covered (E := E) f hcov
  refine (Ideal.span_le.mpr ?_) hmem
  intro g hg
  rcases hg with ⟨e, heE, rfl⟩
  have he_deg : totalDeg e = N := (Finset.mem_filter.mp heE).2
  dsimp only
  rw [monomial_eq_prod_X_pow]
  have hX : ∀ p : σ, (MvPowerSeries.X p : MvPowerSeries σ K) ∈
      RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := K)) := fun p => by
    simp [RingHom.mem_ker, MvPowerSeries.constantCoeff_X]
  have hprod_pow : ∀ (s : Finset σ),
      ∏ p ∈ s, (MvPowerSeries.X p : MvPowerSeries σ K) ^ (e p) ∈
        (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := K))) ^ (∑ p ∈ s, e p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps, Finset.sum_insert hps, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hX p) (e p)) ih
  have := hprod_pow Finset.univ
  rwa [show ∑ p ∈ Finset.univ, e p = N from he_deg] at this

/-! ### Lemma 4.4: AdicCompletion of a Noetherian ring at a maximal ideal -/

lemma ideal_pow_le_of_le {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (h : m ≤ n) :
    I ^ n ≤ I ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hmul : I ^ (m + k) = I ^ m * I ^ k := pow_add I m k
  rw [hmul]
  exact Ideal.mul_le_left (I := I ^ m) (J := I ^ k)

noncomputable def adicOfRingHom' {C : Type*} [CommRing C] (M : Ideal C) :
    C →+* AdicCompletion M C where
  toFun := AdicCompletion.of M C
  map_one' := by
    apply AdicCompletion.ext; intro j
    rw [AdicCompletion.val_one, ← AdicCompletion.eval_apply, AdicCompletion.eval_of]; rfl
  map_mul' x y := by
    apply AdicCompletion.ext; intro j
    rw [AdicCompletion.val_mul, ← AdicCompletion.eval_apply, ← AdicCompletion.eval_apply,
        ← AdicCompletion.eval_apply, AdicCompletion.eval_of, AdicCompletion.eval_of,
        AdicCompletion.eval_of]; rfl
  map_zero' := map_zero _
  map_add' := map_add _

noncomputable def adicOfAlgHom {K C : Type*} [Field K] [CommRing C] [Algebra K C] (M : Ideal C) :
    C →ₐ[K] AdicCompletion M C where
  toRingHom := adicOfRingHom' M
  commutes' r := by
    apply AdicCompletion.ext; intro j
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (AdicCompletion.of M C (r • (1 : C))).val j = (r • (1 : AdicCompletion M C)).val j
    rw [AdicCompletion.val_smul, ← AdicCompletion.eval_apply, AdicCompletion.eval_of]
    change (M ^ j • (⊤ : Submodule C C)).mkQ (r • (1 : C)) =
      r • ((1 : AdicCompletion M C).val j)
    rw [AdicCompletion.val_one]
    have hsm : (M ^ j • (⊤ : Submodule C C)).mkQ (r • (1 : C)) =
        r • (M ^ j • (⊤ : Submodule C C)).mkQ (1 : C) := by
      rw [← algebraMap_smul C r (1 : C),
          ← algebraMap_smul C r ((M ^ j • (⊤ : Submodule C C)).mkQ 1)]
      exact (M ^ j • (⊤ : Submodule C C)).mkQ.map_smul (algebraMap K C r) (1 : C)
    exact hsm

lemma smul_top_eq_ideal {R : Type*} [CommRing R] (I : Ideal R) :
    I • (⊤ : Submodule R R) = I := by
  rw [smul_eq_mul, Ideal.mul_top]

noncomputable def adicEvalRingHom {C : Type*} [CommRing C] (M : Ideal C) (N : ℕ) :
    AdicCompletion M C →+* C ⧸ (M ^ N) where
  toFun x := Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ N)) (AdicCompletion.eval M C N x)
  map_zero' := by simp
  map_one' := by
    rw [AdicCompletion.eval_apply, AdicCompletion.val_one]
    exact map_one _
  map_add' x y := by rw [map_add, map_add]
  map_mul' x y := by
    rw [AdicCompletion.eval_apply, AdicCompletion.val_mul, ← AdicCompletion.eval_apply,
        ← AdicCompletion.eval_apply, map_mul]

lemma adicEvalRingHom_of {C : Type*} [CommRing C] (M : Ideal C) (N : ℕ) (r : C) :
    adicEvalRingHom M N (adicOfRingHom' M r) = Ideal.Quotient.mk (M ^ N) r := by
  change Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ N))
    (AdicCompletion.eval M C N (AdicCompletion.of M C r)) = _
  rw [AdicCompletion.eval_of]
  rfl

lemma adicEvalRingHom_surjective {C : Type*} [CommRing C] (M : Ideal C) (N : ℕ) :
    Function.Surjective (adicEvalRingHom M N) := fun q => by
  rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
  exact ⟨adicOfRingHom' M r, adicEvalRingHom_of M N r⟩

lemma adicEvalRingHom_factor {C : Type*} [CommRing C] (M : Ideal C) {m n : ℕ} (hmn : m ≤ n)
    (x : AdicCompletion M C) :
    Ideal.Quotient.factor (ideal_pow_le_of_le M hmn) (adicEvalRingHom M n x) =
      adicEvalRingHom M m x := by
  have htr : AdicCompletion.transitionMap M C hmn (x.val n) = x.val m := x.2 hmn
  rcases Submodule.Quotient.mk_surjective (M ^ n • (⊤ : Submodule C C)) (x.val n) with ⟨r, hr⟩
  have hxn : adicEvalRingHom M n x = Ideal.Quotient.mk (M ^ n) r := by
    change Ideal.quotEquivOfEq _ (x.val n) = _
    rw [← hr]; rfl
  have hxm : x.val m = (M ^ m • (⊤ : Submodule C C)).mkQ r := by
    rw [← htr, ← hr]; rfl
  have hxm' : adicEvalRingHom M m x = Ideal.Quotient.mk (M ^ m) r := by
    change Ideal.quotEquivOfEq _ (x.val m) = _
    rw [hxm]; rfl
  rw [hxn, hxm']
  rfl

lemma adicCompletion_isUnit_of_eval_one_ne_zero {C : Type*} [CommRing C]
    (M : Ideal C) [hM : M.IsMaximal] {x : AdicCompletion M C}
    (hx : adicEvalRingHom M 1 x ≠ 0) : IsUnit x := by
  let : Field (C ⧸ M) := Ideal.Quotient.field M
  let e1 : C ⧸ (M ^ 1) ≃+* C ⧸ M := Ideal.quotEquivOfEq (pow_one M)
  have hx1 : e1 (adicEvalRingHom M 1 x) ≠ 0 := fun h0 => hx (e1.injective (by simpa using h0))
  rcases Ideal.Quotient.mk_surjective ((e1 (adicEvalRingHom M 1 x))⁻¹) with ⟨u, hu⟩
  let y : AdicCompletion M C := 1 - adicOfRingHom' M u * x
  have hy1 : adicEvalRingHom M 1 y = 0 := by
    apply e1.injective
    rw [map_zero, map_sub, map_one, map_mul, adicEvalRingHom_of, map_sub, map_one, map_mul]
    have hu' : e1 (Ideal.Quotient.mk (M ^ 1) u) = Ideal.Quotient.mk M u := rfl
    rw [hu', hu, inv_mul_cancel₀ hx1, sub_self]
  have hy_nilp : ∀ N k : ℕ, N ≤ k → (adicEvalRingHom M N y) ^ k = 0 := by
    intro N k hNk
    by_cases hN : N = 0
    · subst hN
      have : M ^ 0 = ⊤ := (pow_zero M).trans Ideal.one_eq_top
      rcases Ideal.Quotient.mk_surjective ((adicEvalRingHom M 0 y) ^ k) with ⟨r, hr⟩
      rw [← hr, Ideal.Quotient.eq_zero_iff_mem, this]
      exact Submodule.mem_top
    · have h1N : 1 ≤ N := Nat.pos_of_ne_zero hN
      rcases Ideal.Quotient.mk_surjective (adicEvalRingHom M N y) with ⟨yN, hyN⟩
      have hyN_mem : yN ∈ M := by
        have hfac := adicEvalRingHom_factor M h1N y
        rw [hy1, ← hyN] at hfac
        have hmem1 : yN ∈ M ^ 1 := Ideal.Quotient.eq_zero_iff_mem.mp hfac
        rwa [pow_one] at hmem1
      rw [← hyN, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact (ideal_pow_le_of_le M hNk) (Ideal.pow_mem_pow hyN_mem k)
  let sVal : ∀ N : ℕ, C ⧸ (M ^ N • (⊤ : Submodule C C)) := fun N =>
    (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ N))).symm
      (∑ k ∈ Finset.range N, (adicEvalRingHom M N y) ^ k)
  have hs_compat : ∀ {m n : ℕ} (hmn : m ≤ n),
      AdicCompletion.transitionMap M C hmn (sVal n) = sVal m := by
    intro m n hmn
    apply (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ m))).injective
    have hcomm : ∀ z : C ⧸ (M ^ n • (⊤ : Submodule C C)),
        Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ m)) (AdicCompletion.transitionMap M C hmn z) =
        Ideal.Quotient.factor (ideal_pow_le_of_le M hmn)
          (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ n)) z) := fun z => by
      rcases Submodule.Quotient.mk_surjective (M ^ n • (⊤ : Submodule C C)) z with ⟨r, rfl⟩
      rfl
    rw [hcomm (sVal n)]
    simp only [sVal, RingEquiv.apply_symm_apply, map_sum, map_pow, adicEvalRingHom_factor M hmn]
    rw [← Finset.sum_range_add_sum_Ico _ hmn]
    have hzero : ∑ k ∈ Finset.Ico m n, (adicEvalRingHom M m y) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk => hy_nilp m k (Finset.mem_Ico.mp hk).1
    rw [hzero, add_zero]
  let s : AdicCompletion M C := ⟨sVal, fun hmn => hs_compat hmn⟩
  have hmul : (1 - y) * s = 1 := by
    apply AdicCompletion.ext; intro N
    apply (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ N))).injective
    have hL : Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ N)) (((1 - y) * s).val N) =
        (1 - adicEvalRingHom M N y) * (∑ k ∈ Finset.range N, (adicEvalRingHom M N y) ^ k) := by
      rw [← AdicCompletion.eval_apply]
      change adicEvalRingHom M N ((1 - y) * s) = _
      rw [map_mul, map_sub, map_one]
      congr 1
      exact RingEquiv.apply_symm_apply _ _
    have hR :
        Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ N)) ((1 : AdicCompletion M C).val N) = 1 := by
      rw [AdicCompletion.val_one]; exact map_one _
    rw [hL, hR]
    have hgeom : ∀ (z : C ⧸ (M ^ N)) (k : ℕ),
        (1 - z) * (∑ j ∈ Finset.range k, z ^ j) = 1 - z ^ k := by
      intro z k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    rw [hgeom, hy_nilp N N le_rfl, sub_zero]
  have h1y : 1 - y = adicOfRingHom' M u * x := by dsimp [y]; ring
  rw [h1y] at hmul
  exact ⟨⟨x, adicOfRingHom' M u * s, by rw [← hmul]; ring, by rw [← hmul]; ring⟩, rfl⟩

lemma isLocalRing_adicCompletion {C : Type*} [CommRing C] (M : Ideal C) [hM : M.IsMaximal] :
    IsLocalRing (AdicCompletion M C) := by
  have : Nontrivial (C ⧸ M ^ 1) := by
    let : Field (C ⧸ M) := Ideal.Quotient.field M
    exact (Ideal.quotEquivOfEq (pow_one M)).symm.injective.nontrivial
  have : Nontrivial (AdicCompletion M C) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have := congrArg (adicEvalRingHom M 1) h
    rw [map_one, map_zero] at this
    exact one_ne_zero this
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb => ?_
  have ha0 : adicEvalRingHom M 1 a = 0 := by
    by_contra hne; exact ha (adicCompletion_isUnit_of_eval_one_ne_zero M hne)
  have hb0 : adicEvalRingHom M 1 b = 0 := by
    by_contra hne; exact hb (adicCompletion_isUnit_of_eval_one_ne_zero M hne)
  intro hu
  rcases hu with ⟨u, hu⟩
  have h1 : adicEvalRingHom M 1 ((a + b) * (u⁻¹ : (AdicCompletion M C)ˣ)) = 1 := by
    rw [← hu]; exact (congrArg (adicEvalRingHom M 1) (Units.mul_inv u)).trans (map_one _)
  rw [map_mul, map_add, ha0, hb0, add_zero, zero_mul] at h1
  exact zero_ne_one h1

lemma maximalIdeal_adicCompletion {C : Type*} [CommRing C] (M : Ideal C) [hM : M.IsMaximal] :
    @IsLocalRing.maximalIdeal (AdicCompletion M C) _ (isLocalRing_adicCompletion M) =
      RingHom.ker (adicEvalRingHom M 1) := by
  have := isLocalRing_adicCompletion M
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingHom.mem_ker]
  constructor
  · intro hnu
    by_contra hne
    exact hnu (adicCompletion_isUnit_of_eval_one_ne_zero M hne)
  · intro hx0 hu
    let : Field (C ⧸ M) := Ideal.Quotient.field M
    have : Nontrivial (C ⧸ M ^ 1) := (Ideal.quotEquivOfEq (pow_one M)).symm.injective.nontrivial
    rcases hu with ⟨u, hu⟩
    have h1 : adicEvalRingHom M 1 (x * (u⁻¹ : (AdicCompletion M C)ˣ)) = 1 := by
      rw [← hu]; exact (congrArg (adicEvalRingHom M 1) (Units.mul_inv u)).trans (map_one _)
    rw [map_mul, hx0, zero_mul] at h1
    exact zero_ne_one h1

lemma mem_span_mul_ideal {R : Type*} [CommRing R] {s : ℕ} (g : Fin s → R) (J : Ideal R)
    {z : R} (hz : z ∈ Ideal.span (Set.range g) * J) :
    ∃ y : Fin s → R, (∀ l, y l ∈ J) ∧ z = ∑ l : Fin s, g l * y l := by
  classical
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨l, rfl⟩
      refine ⟨Pi.single l b, fun i => ?_, ?_⟩
      · by_cases h : i = l <;> simp [h, hb, J.zero_mem]
      · simp [Pi.single_apply]
    · exact ⟨0, fun _ => J.zero_mem, by simp⟩
    · intro a₁ a₂ _ _ ⟨y₁, hy₁, heq₁⟩ ⟨y₂, hy₂, heq₂⟩
      refine ⟨y₁ + y₂, fun l => J.add_mem (hy₁ l) (hy₂ l), ?_⟩
      rw [add_mul, heq₁, heq₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by simp [mul_add]
    · intro c a₁ _ ⟨y₁, hy₁, heq₁⟩
      refine ⟨fun l => c * y₁ l, fun l => J.mul_mem_left c (hy₁ l), ?_⟩
      rw [smul_eq_mul, mul_assoc, heq₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
  · intro z₁ z₂ ⟨y₁, hy₁, heq₁⟩ ⟨y₂, hy₂, heq₂⟩
    refine ⟨y₁ + y₂, fun l => J.add_mem (hy₁ l) (hy₂ l), ?_⟩
    rw [heq₁, heq₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by simp [mul_add]

lemma ker_adicEvalRingHom_eq_pow {C : Type*} [CommRing C] [IsNoetherianRing C]
    (M : Ideal C) [M.IsMaximal] (N : ℕ) :
    RingHom.ker (adicEvalRingHom M N) = (RingHom.ker (adicEvalRingHom M 1)) ^ N := by
  classical
  apply le_antisymm
  · -- ker(eval N) ≤ (ker(eval 1))^N
    intro xhat hxhat
    have hfg : (M ^ N).FG := IsNoetherian.noetherian (M ^ N)
    rcases hfg with ⟨S, hS⟩
    let s := Fintype.card S
    let eS : Fin s ≃ S := (Fintype.equivFin S).symm
    let mGen : Fin s → C := fun l => (eS l : C)
    have hspan : Ideal.span (Set.range mGen) = M ^ N := by
      rw [← hS]; congr 1; ext a
      simp only [Set.mem_range, Finset.mem_coe, mGen]
      exact ⟨fun ⟨l, hl⟩ => hl ▸ (eS l).2, fun ha => ⟨eS.symm ⟨a, ha⟩, by simp⟩⟩
    have hmGen_mem : ∀ l : Fin s, adicOfRingHom' M (mGen l) ∈
        (RingHom.ker (adicEvalRingHom M 1)) ^ N := fun l => by
      have hm : mGen l ∈ M ^ N := by rw [← hspan]; exact Ideal.subset_span ⟨l, rfl⟩
      have hmap_le : Ideal.map (adicOfRingHom' M) (M ^ N) ≤
          (RingHom.ker (adicEvalRingHom M 1)) ^ N := by
        rw [Ideal.map_pow]
        have h1 : Ideal.map (adicOfRingHom' M) M ≤ RingHom.ker (adicEvalRingHom M 1) := by
          rw [Ideal.map_le_iff_le_comap]
          intro a ha
          change adicEvalRingHom M 1 (adicOfRingHom' M a) = 0
          rw [adicEvalRingHom_of, Ideal.Quotient.eq_zero_iff_mem, pow_one]
          exact ha
        clear * - h1
        induction N with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h1
      exact hmap_le (Ideal.mem_map_of_mem _ hm)
    -- Pick representatives xt t of adicEvalRingHom M t xhat, with xt N = 0
    have hrep : ∀ t : ℕ, ∃ a : C, Ideal.Quotient.mk (M ^ t) a = adicEvalRingHom M t xhat :=
      fun t => Ideal.Quotient.mk_surjective (adicEvalRingHom M t xhat)
    choose xt0 hxt0 using hrep
    let xt : ℕ → C := fun t => if t = N then 0 else xt0 t
    have hxt : ∀ t : ℕ, Ideal.Quotient.mk (M ^ t) (xt t) = adicEvalRingHom M t xhat := fun t => by
      dsimp [xt]
      split_ifs with h
      · subst h; rw [map_zero]; exact (RingHom.mem_ker.mp hxhat).symm
      · exact hxt0 t
    have hxtN : xt N = 0 := by simp [xt]
    have hdiff : ∀ k : ℕ, xt (N + k + 1) - xt (N + k) ∈ M ^ N * M ^ k := fun k => by
      rw [← pow_add]
      have hfac := adicEvalRingHom_factor M (Nat.le_succ (N + k)) xhat
      rw [← hxt (N + k + 1), ← hxt (N + k)] at hfac
      have hsub : Ideal.Quotient.mk (M ^ (N + k)) (xt (N + k + 1) - xt (N + k)) = 0 := by
        rw [map_sub, sub_eq_zero]; exact hfac
      exact Ideal.Quotient.eq_zero_iff_mem.mp hsub
    have hdecomp : ∀ k : ℕ, ∃ y : Fin s → C, (∀ l, y l ∈ M ^ k) ∧
        xt (N + k + 1) - xt (N + k) = ∑ l : Fin s, mGen l * y l := fun k =>
      mem_span_mul_ideal mGen (M ^ k) (hspan.symm ▸ hdiff k)
    choose y hy_mem hy_eq using hdecomp
    let yhat : Fin s → AdicCompletion M C := fun l =>
      ⟨fun k => (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ k))).symm
        (Ideal.Quotient.mk (M ^ k) (∑ j ∈ Finset.range k, y j l)),
       fun {k₁ k₂} hk => by
        apply (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ k₁))).injective
        have hcomm : ∀ z : C ⧸ (M ^ k₂ • (⊤ : Submodule C C)),
            Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ k₁))
              (AdicCompletion.transitionMap M C hk z) =
            Ideal.Quotient.factor (ideal_pow_le_of_le M hk)
              (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ k₂)) z) := fun z => by
          rcases Submodule.Quotient.mk_surjective (M ^ k₂ • (⊤ : Submodule C C)) z with ⟨r, rfl⟩
          rfl
        rw [hcomm]
        simp only [RingEquiv.apply_symm_apply]
        change Ideal.Quotient.mk (M ^ k₁) (∑ j ∈ Finset.range k₂, y j l) =
          Ideal.Quotient.mk (M ^ k₁) (∑ j ∈ Finset.range k₁, y j l)
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
            ← Finset.sum_range_add_sum_Ico _ hk, add_sub_cancel_left]
        refine Ideal.sum_mem _ fun j hj =>
          (ideal_pow_le_of_le M (Finset.mem_Ico.mp hj).1) (hy_mem j l)⟩
    have hxhat_eq : xhat = ∑ l : Fin s, adicOfRingHom' M (mGen l) * yhat l := by
      apply AdicCompletion.ext; intro t
      apply (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ t))).injective
      change adicEvalRingHom M t xhat =
        adicEvalRingHom M t (∑ l : Fin s, adicOfRingHom' M (mGen l) * yhat l)
      rw [← adicEvalRingHom_factor M (Nat.le_add_left t N) xhat,
          ← adicEvalRingHom_factor M (Nat.le_add_left t N)]
      congr 1
      rw [map_sum, ← hxt (N + t)]
      have heval_y : ∀ l : Fin s, adicEvalRingHom M (N + t) (yhat l) =
          Ideal.Quotient.mk (M ^ (N + t)) (∑ j ∈ Finset.range (N + t), y j l) := fun l => by
        change Ideal.quotEquivOfEq _ ((yhat l).val (N + t)) = _
        simp [yhat]
      simp_rw [map_mul, adicEvalRingHom_of, heval_y, ← map_mul, ← map_sum]
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have hswap : ∑ l : Fin s, mGen l * ∑ j ∈ Finset.range (N + t), y j l =
          ∑ j ∈ Finset.range (N + t), ∑ l : Fin s, mGen l * y j l := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hswap, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_left t N)]
      have htele : ∑ j ∈ Finset.range t, ∑ l : Fin s, mGen l * y j l = xt (N + t) := by
        simp_rw [← hy_eq]
        have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k, (xt (N + j + 1) - xt (N + j)) =
            xt (N + k) - xt N := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, show N + (k + 1) = N + k + 1 by omega]; ring
        rw [htel t, hxtN, sub_zero]
      rw [htele]
      have htail : xt (N + t) - (xt (N + t) +
          ∑ j ∈ Finset.Ico t (N + t), ∑ l : Fin s, mGen l * y j l) =
          -(∑ j ∈ Finset.Ico t (N + t), ∑ l : Fin s, mGen l * y j l) := by ring
      rw [htail]
      refine Submodule.neg_mem _ (Ideal.sum_mem _ fun j hj => ?_)
      rw [← hy_eq j]
      have hge : N + t ≤ N + j := Nat.add_le_add_left (Finset.mem_Ico.mp hj).1 N
      have hmem : xt (N + j + 1) - xt (N + j) ∈ M ^ (N + j) := by
        rw [pow_add]; exact hdiff j
      exact (ideal_pow_le_of_le M hge) hmem
    rw [hxhat_eq]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hmGen_mem l)
  · -- (ker(eval 1))^N ≤ ker(eval N)
    induction N with
    | zero =>
      intro x _
      change adicEvalRingHom M 0 x = 0
      rcases Ideal.Quotient.mk_surjective (adicEvalRingHom M 0 x) with ⟨r, hr⟩
      rw [← hr, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ N ih =>
      rw [pow_succ]
      intro z hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro a ha b hb
        have haN : adicEvalRingHom M N a = 0 := ih ha
        have hb1 : adicEvalRingHom M 1 b = 0 := hb
        rcases Ideal.Quotient.mk_surjective (adicEvalRingHom M (N + 1) a) with ⟨a', ha'⟩
        rcases Ideal.Quotient.mk_surjective (adicEvalRingHom M (N + 1) b) with ⟨b', hb'⟩
        have ha'_mem : a' ∈ M ^ N := by
          have hf := adicEvalRingHom_factor M (Nat.le_succ N) a
          rw [haN, ← ha'] at hf
          exact Ideal.Quotient.eq_zero_iff_mem.mp hf
        have hb'_mem : b' ∈ M := by
          have hf := adicEvalRingHom_factor M (Nat.succ_le_succ (Nat.zero_le N)) b
          rw [hb1, ← hb'] at hf
          have h1 := Ideal.Quotient.eq_zero_iff_mem.mp hf
          rwa [pow_one] at h1
        change adicEvalRingHom M (N + 1) (a * b) = 0
        rw [map_mul, ← ha', ← hb', ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_succ]
        exact Ideal.mul_mem_mul ha'_mem hb'_mem
      · intro z₁ z₂ hz₁ hz₂
        exact (RingHom.ker (adicEvalRingHom M (N + 1))).add_mem hz₁ hz₂

universe u

/-! ### Section 4C: Uniform local model and completion isomorphism -/

noncomputable def localRel (K : Type*) [Field K] (b : Bool) : MvPowerSeries (Fin 2) K :=
  if b then MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)
  else MvPowerSeries.X (1 : Fin 2)

abbrev LocalModel (K : Type*) [Field K] (b : Bool) :=
  MvPowerSeries (Fin 2) K ⧸ Ideal.span ({localRel K b} : Set (MvPowerSeries (Fin 2) K))

noncomputable def constCoeffAlgHom (K : Type*) [Field K] {σ : Type*} :
    MvPowerSeries σ K →ₐ[K] K where
  toRingHom := MvPowerSeries.constantCoeff
  commutes' c := MvPowerSeries.constantCoeff_C c

noncomputable def localConstCoeff (K : Type*) [Field K] (b : Bool) :
    LocalModel K b →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (constCoeffAlgHom K) (fun f hf => by
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun c x _ hx => by simp [smul_eq_mul, hx]) hf
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    change MvPowerSeries.constantCoeff (localRel K b) = 0
    cases b <;> simp [localRel, MvPowerSeries.constantCoeff_X])

noncomputable def localMax (K : Type*) [Field K] (b : Bool) : Ideal (LocalModel K b) :=
  RingHom.ker (localConstCoeff K b).toRingHom

lemma isLocalRing_localModel (K : Type*) [Field K] (b : Bool) : IsLocalRing (LocalModel K b) := by
  have : Nontrivial (LocalModel K b) := ⟨⟨1, 0, fun h => by
    have := congrArg (localConstCoeff K b) h
    rw [map_one, map_zero] at this
    exact one_ne_zero this⟩⟩
  have hunit : ∀ x : LocalModel K b, localConstCoeff K b x ≠ 0 → IsUnit x := fun x hx => by
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    have hf0 : MvPowerSeries.constantCoeff f ≠ 0 := hx
    have hfu : IsUnit f := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf0)
    exact hfu.map (Ideal.Quotient.mk _)
  refine IsLocalRing.of_nonunits_add fun {x y} hx hy hu => ?_
  have hx0 : localConstCoeff K b x = 0 := by by_contra hne; exact hx (hunit x hne)
  have hy0 : localConstCoeff K b y = 0 := by by_contra hne; exact hy (hunit y hne)
  rcases hu with ⟨u, hu⟩
  have h1 : localConstCoeff K b ((x + y) * (u⁻¹ : (LocalModel K b)ˣ)) = 1 := by
    rw [← hu]; exact (congrArg (localConstCoeff K b) (Units.mul_inv u)).trans (map_one _)
  rw [map_mul, map_add, hx0, hy0, add_zero, zero_mul] at h1
  exact zero_ne_one h1

lemma maximalIdeal_localModel (K : Type*) [Field K] (b : Bool) :
    @IsLocalRing.maximalIdeal (LocalModel K b) _ (isLocalRing_localModel K b) = localMax K b := by
  have := isLocalRing_localModel K b
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, localMax, RingHom.mem_ker]
  constructor
  · intro hnu
    by_contra hne
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    have hfu : IsUnit f := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne)
    exact hnu (hfu.map (Ideal.Quotient.mk _))
  · intro hx0 hu
    rcases hu with ⟨u, hu⟩
    have hx0' : localConstCoeff K b x = 0 := hx0
    have h1 : localConstCoeff K b (x * (u⁻¹ : (LocalModel K b)ˣ)) = 1 := by
      rw [← hu]; exact (congrArg (localConstCoeff K b) (Units.mul_inv u)).trans (map_one _)
    rw [map_mul, hx0', zero_mul] at h1
    exact zero_ne_one h1

lemma algEquiv_map_maximalIdeal {K R S : Type*} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [IsLocalRing R] [IsLocalRing S] (e : R ≃ₐ[K] S) :
    Ideal.map e.toRingHom (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal S := by
  ext y
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hy hu
    have hmem : e.symm y ∈ IsLocalRing.maximalIdeal R := by
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hy
      rcases hy with ⟨x, hx, hxy⟩
      have : e.symm y = x := by rw [← hxy]; exact e.symm_apply_apply x
      rwa [this]
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem (hu.map e.symm.toRingHom)
  · intro hnu
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 : IsUnit (e (e.symm y)) := hu.map e.toRingHom
    rw [e.apply_symm_apply] at h1
    exact hnu h1

/-- `K[[t]] ≃ₐ[K] K[[u, v]] / (v)`. -/
noncomputable def smoothPointRingEquivLocalModelFalse (K : Type*) [Field K] :
    SmoothPointRing K ≃ₐ[K] LocalModel K false := by
  let fwdRaw : PowerSeries K →ₐ[K] MvPowerSeries (Fin 2) K :=
    { toFun := fun f =>
        (fun e => if e 1 = 0 then PowerSeries.coeff (e 0) f else 0 : MvPowerSeries (Fin 2) K)
      map_zero' := by ext e; simp; rfl
      map_one' := by
        ext e
        change (if e 1 = 0 then PowerSeries.coeff (e 0) 1 else 0) = MvPowerSeries.coeff e 1
        rw [MvPowerSeries.coeff_one, PowerSeries.coeff_one]
        by_cases he : e = 0
        · subst he; simp
        · rw [if_neg he]
          split_ifs with h1 h0
          · exfalso; apply he; ext i; fin_cases i <;> simp [h0, h1]
          · rfl
          · rfl
      map_add' := fun f g => by
        ext e
        let pf : MvPowerSeries (Fin 2) K := fun e' =>
          if e' 1 = 0 then PowerSeries.coeff (e' 0) f else 0
        let pg : MvPowerSeries (Fin 2) K := fun e' =>
          if e' 1 = 0 then PowerSeries.coeff (e' 0) g else 0
        change (if e 1 = 0 then PowerSeries.coeff (e 0) (f + g) else 0) =
          MvPowerSeries.coeff e (pf + pg)
        rw [map_add, map_add]
        change (if e 1 = 0 then PowerSeries.coeff (e 0) f + PowerSeries.coeff (e 0) g else 0) =
          (if e 1 = 0 then PowerSeries.coeff (e 0) f else 0) +
          (if e 1 = 0 then PowerSeries.coeff (e 0) g else 0)
        split_ifs <;> simp
      map_mul' := fun f g => by
        ext e
        let pf : MvPowerSeries (Fin 2) K := fun e' =>
          if e' 1 = 0 then PowerSeries.coeff (e' 0) f else 0
        let pg : MvPowerSeries (Fin 2) K := fun e' =>
          if e' 1 = 0 then PowerSeries.coeff (e' 0) g else 0
        change (if e 1 = 0 then PowerSeries.coeff (e 0) (f * g) else 0) =
          MvPowerSeries.coeff e (pf * pg)
        rw [MvPowerSeries.coeff_mul, PowerSeries.coeff_mul]
        split_ifs with he1
        · refine Finset.sum_bij (fun p _ => (Finsupp.single 0 p.1, Finsupp.single 0 p.2))
            ?_ ?_ ?_ ?_
          · intro p hp
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
            ext i; fin_cases i <;> simp [hp, he1]
          · intro p₁ _ p₂ _ heq
            ext1
            · have := DFunLike.congr_fun (congrArg Prod.fst heq) 0; simpa using this
            · have := DFunLike.congr_fun (congrArg Prod.snd heq) 0; simpa using this
          · intro q hq
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
            have hq1 : q.1 1 = 0 := by have := DFunLike.congr_fun hq 1; simp [he1] at this; omega
            have hq2 : q.2 1 = 0 := by have := DFunLike.congr_fun hq 1; simp [he1] at this; omega
            refine ⟨(q.1 0, q.2 0), ?_, ?_⟩
            · rw [Finset.HasAntidiagonal.mem_antidiagonal]
              have := DFunLike.congr_fun hq 0; simpa using this
            · ext1 <;> (ext i; fin_cases i <;> simp [hq1, hq2])
          · intro p _
            change PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g =
              (if (Finsupp.single (0 : Fin 2) p.1) 1 = 0 then
                PowerSeries.coeff ((Finsupp.single (0 : Fin 2) p.1) 0) f else 0) *
              (if (Finsupp.single (0 : Fin 2) p.2) 1 = 0 then
                PowerSeries.coeff ((Finsupp.single (0 : Fin 2) p.2) 0) g else 0)
            simp
        · symm
          apply Finset.sum_eq_zero
          intro q hq
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
          change (if q.1 1 = 0 then PowerSeries.coeff (q.1 0) f else 0) *
            (if q.2 1 = 0 then PowerSeries.coeff (q.2 0) g else 0) = 0
          by_cases h1 : q.1 1 = 0
          · have h2 : q.2 1 ≠ 0 := by
              intro hz; apply he1; have := DFunLike.congr_fun hq 1
              simp [h1, hz] at this; exact this.symm
            simp [h2]
          · simp [h1]
      commutes' := fun c => by
        ext e
        change (if e 1 = 0 then PowerSeries.coeff (e 0) (PowerSeries.C c) else 0) =
          MvPowerSeries.coeff e (MvPowerSeries.C c)
        rw [PowerSeries.coeff_C, MvPowerSeries.coeff_C]
        by_cases he : e = 0
        · subst he; simp
        · rw [if_neg he]
          split_ifs with h1 h0
          · exfalso; apply he; ext i; fin_cases i <;> simp [h0, h1]
          · rfl
          · rfl }
  let bwdRaw : MvPowerSeries (Fin 2) K →ₐ[K] PowerSeries K :=
    { toFun := fun g => PowerSeries.mk (fun n => MvPowerSeries.coeff (Finsupp.single 0 n) g)
      map_zero' := by ext n; simp
      map_one' := by
        ext n
        rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn]
      map_add' := fun g₁ g₂ => by ext n; simp [PowerSeries.coeff_mk, map_add]
      map_mul' := fun g₁ g₂ => by
        ext n
        rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_bij (fun q _ => (q.1 0, q.2 0)) ?_ ?_ ?_ ?_
        · intro q hq
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
          have := DFunLike.congr_fun hq 0; simpa using this
        · intro q₁ hq₁ q₂ hq₂ heq
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq₁ hq₂
          have h11 : q₁.1 1 = 0 := by have := DFunLike.congr_fun hq₁ 1; simp at this; omega
          have h12 : q₁.2 1 = 0 := by have := DFunLike.congr_fun hq₁ 1; simp at this; omega
          have h21 : q₂.1 1 = 0 := by have := DFunLike.congr_fun hq₂ 1; simp at this; omega
          have h22 : q₂.2 1 = 0 := by have := DFunLike.congr_fun hq₂ 1; simp at this; omega
          have hf : q₁.1 0 = q₂.1 0 := congrArg Prod.fst heq
          have hs : q₁.2 0 = q₂.2 0 := congrArg Prod.snd heq
          ext1 <;> (ext i; fin_cases i <;> simp [h11, h12, h21, h22, hf, hs])
        · intro p hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          refine ⟨(Finsupp.single 0 p.1, Finsupp.single 0 p.2), ?_, by simp⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add, hp]
        · intro q hq
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
          have h1 : q.1 1 = 0 := by have := DFunLike.congr_fun hq 1; simp at this; omega
          have h2 : q.2 1 = 0 := by have := DFunLike.congr_fun hq 1; simp at this; omega
          have hq1 : q.1 = Finsupp.single 0 (q.1 0) := by ext i; fin_cases i <;> simp [h1]
          have hq2 : q.2 = Finsupp.single 0 (q.2 0) := by ext i; fin_cases i <;> simp [h2]
          rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← hq1, ← hq2]
      commutes' := fun c => by
        ext n
        rw [PowerSeries.coeff_mk]
        change MvPowerSeries.coeff (Finsupp.single 0 n) (MvPowerSeries.C c) =
          PowerSeries.coeff n (PowerSeries.C c)
        rw [MvPowerSeries.coeff_C, PowerSeries.coeff_C]
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn] }
  let fwd : SmoothPointRing K →ₐ[K] LocalModel K false :=
    (Ideal.Quotient.mkₐ K _).comp fwdRaw
  let bwd : LocalModel K false →ₐ[K] SmoothPointRing K :=
    Ideal.Quotient.liftₐ _ bwdRaw (fun f hf => by
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
        (fun c x _ hx => by simp [smul_eq_mul, hx]) hf
      intro g hg
      rw [Set.mem_singleton_iff.mp hg]
      ext n
      rw [map_zero]
      dsimp only [bwdRaw, localRel, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [PowerSeries.coeff_mk, if_neg Bool.false_ne_true, MvPowerSeries.coeff_X, if_neg]
      intro heq
      have := DFunLike.congr_fun heq 1
      simp at this)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · ext q
    rcases Ideal.Quotient.mk_surjective q with ⟨g, rfl⟩
    change Ideal.Quotient.mk _ (fwdRaw (bwdRaw g)) = Ideal.Quotient.mk _ g
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hcov : ∀ m : Fin 2 →₀ ℕ, MvPowerSeries.coeff m (fwdRaw (bwdRaw g) - g) ≠ 0 →
        ∃ e ∈ ({Finsupp.single (1 : Fin 2) 1} : Finset (Fin 2 →₀ ℕ)), e ≤ m := by
      intro m hm
      refine ⟨Finsupp.single (1 : Fin 2) 1, Finset.mem_singleton_self _, ?_⟩
      have hm1 : m 1 ≠ 0 := by
        intro h0
        apply hm
        rw [map_sub]
        have hm0 : m = Finsupp.single 0 (m 0) := by ext i; fin_cases i <;> simp [h0]
        have hstep : MvPowerSeries.coeff m (fwdRaw (bwdRaw g)) =
            MvPowerSeries.coeff (Finsupp.single 0 (m 0)) g := by
          dsimp only [fwdRaw, bwdRaw, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk]
          change (if m 1 = 0 then PowerSeries.coeff (m 0)
            (PowerSeries.mk (fun n => MvPowerSeries.coeff (Finsupp.single 0 n) g)) else 0) = _
          rw [if_pos h0, PowerSeries.coeff_mk]
        rw [hstep, ← hm0, sub_self]
      intro i
      fin_cases i
      · simp
      · simp; omega
    have hmem := mem_span_monomials_of_support_covered (E := {Finsupp.single (1 : Fin 2) 1})
      (fwdRaw (bwdRaw g) - g) hcov
    simpa [localRel, mvPowerSeries_X_eq_monomial'] using hmem
  · ext f n
    dsimp only [bwd, fwd, AlgHom.comp_apply, AlgHom.id_apply]
    change PowerSeries.coeff n (bwdRaw (fwdRaw f)) = PowerSeries.coeff n f
    dsimp only [bwdRaw, fwdRaw, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [PowerSeries.coeff_mk]
    change (if (Finsupp.single (0 : Fin 2) n) 1 = 0 then
      PowerSeries.coeff ((Finsupp.single (0 : Fin 2) n) 0) f else 0) = PowerSeries.coeff n f
    simp

/-- Block embedding `κ_raw j : K[[u, v]] →ₐ[K] K[[u_i, v_i]]` into coordinate block `j`. -/
noncomputable def blockExp {d : ℕ} (j : Fin d) (e : Fin 2 →₀ ℕ) : (Fin d × Fin 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p => if p.1 = j then e p.2 else 0)

noncomputable def blockProj {d : ℕ} (j : Fin d) (m : (Fin d × Fin 2) →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => m (j, b))

lemma blockExp_apply {d : ℕ} (j : Fin d) (e : Fin 2 →₀ ℕ) (i : Fin d) (b : Fin 2) :
    blockExp j e (i, b) = if i = j then e b else 0 := by
  simp [blockExp]

lemma blockProj_apply {d : ℕ} (j : Fin d) (m : (Fin d × Fin 2) →₀ ℕ) (b : Fin 2) :
    blockProj j m b = m (j, b) := by
  simp [blockProj]

lemma blockProj_blockExp {d : ℕ} (j : Fin d) (e : Fin 2 →₀ ℕ) :
    blockProj j (blockExp j e) = e := by
  ext b; simp [blockProj_apply, blockExp_apply]

lemma blockExp_add {d : ℕ} (j : Fin d) (e₁ e₂ : Fin 2 →₀ ℕ) :
    blockExp j (e₁ + e₂) = blockExp j e₁ + blockExp j e₂ := by
  ext ⟨i, b⟩
  simp only [Finsupp.add_apply, blockExp_apply]
  split_ifs <;> simp

lemma blockExp_injective {d : ℕ} (j : Fin d) : Function.Injective (blockExp j) := by
  intro e₁ e₂ h
  have := congrArg (blockProj j) h
  simpa [blockProj_blockExp] using this

noncomputable def blockEmbedRaw (K : Type*) [Field K] {d : ℕ} (j : Fin d) :
    MvPowerSeries (Fin 2) K →ₐ[K] MvPowerSeries (Fin d × Fin 2) K where
  toFun g := (fun m =>
    if (∀ i : Fin d, i ≠ j → m (i, 0) = 0 ∧ m (i, 1) = 0) then
      MvPowerSeries.coeff (blockProj j m) g
    else 0 : MvPowerSeries (Fin d × Fin 2) K)
  map_zero' := by ext m; simp; rfl
  map_one' := by
    ext m
    change (if ∀ i ≠ j, m (i, 0) = 0 ∧ m (i, 1) = 0 then
      MvPowerSeries.coeff (blockProj j m) 1 else 0) = MvPowerSeries.coeff m 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm
      have h0 : blockProj j 0 = 0 := by ext b; simp [blockProj_apply]
      simp [h0]
    · rw [if_neg hm]
      split_ifs with h1 h2
      · exfalso; apply hm; ext ⟨i, b⟩
        by_cases hij : i = j
        · subst hij
          have := DFunLike.congr_fun h2 b
          simpa [blockProj_apply] using this
        · fin_cases b
          · exact (h1 i hij).1
          · exact (h1 i hij).2
      · rfl
      · rfl
  map_add' g₁ g₂ := by
    ext m
    let bg₁ : MvPowerSeries (Fin d × Fin 2) K := fun m' =>
      if ∀ i ≠ j, m' (i, 0) = 0 ∧ m' (i, 1) = 0 then MvPowerSeries.coeff (blockProj j m') g₁ else 0
    let bg₂ : MvPowerSeries (Fin d × Fin 2) K := fun m' =>
      if ∀ i ≠ j, m' (i, 0) = 0 ∧ m' (i, 1) = 0 then MvPowerSeries.coeff (blockProj j m') g₂ else 0
    change (if ∀ i ≠ j, m (i, 0) = 0 ∧ m (i, 1) = 0 then
      MvPowerSeries.coeff (blockProj j m) (g₁ + g₂) else 0) = MvPowerSeries.coeff m (bg₁ + bg₂)
    rw [map_add, map_add]
    change (if ∀ i ≠ j, m (i, 0) = 0 ∧ m (i, 1) = 0 then
      MvPowerSeries.coeff (blockProj j m) g₁ + MvPowerSeries.coeff (blockProj j m) g₂ else 0) =
      (if ∀ i ≠ j, m (i, 0) = 0 ∧ m (i, 1) = 0 then MvPowerSeries.coeff (blockProj j m) g₁ else 0) +
      (if ∀ i ≠ j, m (i, 0) = 0 ∧ m (i, 1) = 0 then MvPowerSeries.coeff (blockProj j m) g₂ else 0)
    split_ifs <;> simp
  map_mul' g₁ g₂ := by
    ext m
    let bg₁ : MvPowerSeries (Fin d × Fin 2) K := fun m' =>
      if ∀ i ≠ j, m' (i, 0) = 0 ∧ m' (i, 1) = 0 then MvPowerSeries.coeff (blockProj j m') g₁ else 0
    let bg₂ : MvPowerSeries (Fin d × Fin 2) K := fun m' =>
      if ∀ i ≠ j, m' (i, 0) = 0 ∧ m' (i, 1) = 0 then MvPowerSeries.coeff (blockProj j m') g₂ else 0
    change (if ∀ i ≠ j, m (i, 0) = 0 ∧ m (i, 1) = 0 then
      MvPowerSeries.coeff (blockProj j m) (g₁ * g₂) else 0) = MvPowerSeries.coeff m (bg₁ * bg₂)
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    split_ifs with hm
    · refine Finset.sum_bij (fun p _ => (blockExp j p.1, blockExp j p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        rw [← blockExp_add, hp]
        ext ⟨i, b⟩
        by_cases hij : i = j
        · subst hij; simp [blockExp_apply, blockProj_apply]
        · simp [blockExp_apply, hij]
          fin_cases b
          · exact (hm i hij).1.symm
          · exact (hm i hij).2.symm
      · intro p₁ _ p₂ _ heq
        ext1
        · exact blockExp_injective j (congrArg Prod.fst heq)
        · exact blockExp_injective j (congrArg Prod.snd heq)
      · intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        have hq1 : ∀ i ≠ j, q.1 (i, 0) = 0 ∧ q.1 (i, 1) = 0 := fun i hi => by
          have h0 := DFunLike.congr_fun hq (i, 0)
          have h1 := DFunLike.congr_fun hq (i, 1)
          simp [(hm i hi).1, (hm i hi).2] at h0 h1
          exact ⟨by omega, by omega⟩
        have hq2 : ∀ i ≠ j, q.2 (i, 0) = 0 ∧ q.2 (i, 1) = 0 := fun i hi => by
          have h0 := DFunLike.congr_fun hq (i, 0)
          have h1 := DFunLike.congr_fun hq (i, 1)
          simp [(hm i hi).1, (hm i hi).2] at h0 h1
          exact ⟨by omega, by omega⟩
        refine ⟨(blockProj j q.1, blockProj j q.2), ?_, ?_⟩
        · rw [Finset.HasAntidiagonal.mem_antidiagonal]
          ext b; have := DFunLike.congr_fun hq (j, b); simpa [blockProj_apply] using this
        · ext1
          · ext ⟨i, b⟩
            by_cases hij : i = j
            · subst hij; simp [blockExp_apply, blockProj_apply]
            · simp [blockExp_apply, hij]; fin_cases b
              · exact (hq1 i hij).1.symm
              · exact (hq1 i hij).2.symm
          · ext ⟨i, b⟩
            by_cases hij : i = j
            · subst hij; simp [blockExp_apply, blockProj_apply]
            · simp [blockExp_apply, hij]; fin_cases b
              · exact (hq2 i hij).1.symm
              · exact (hq2 i hij).2.symm
      · intro p _
        have hok : ∀ e : Fin 2 →₀ ℕ, ∀ i ≠ j,
            blockExp j e (i, 0) = 0 ∧ blockExp j e (i, 1) = 0 := fun e i hi => by
          simp [blockExp_apply, hi]
        change MvPowerSeries.coeff p.1 g₁ * MvPowerSeries.coeff p.2 g₂ =
          (if ∀ i ≠ j, blockExp j p.1 (i, 0) = 0 ∧ blockExp j p.1 (i, 1) = 0 then
            MvPowerSeries.coeff (blockProj j (blockExp j p.1)) g₁ else 0) *
          (if ∀ i ≠ j, blockExp j p.2 (i, 0) = 0 ∧ blockExp j p.2 (i, 1) = 0 then
            MvPowerSeries.coeff (blockProj j (blockExp j p.2)) g₂ else 0)
        rw [if_pos (hok p.1), if_pos (hok p.2), blockProj_blockExp, blockProj_blockExp]
    · symm
      apply Finset.sum_eq_zero
      intro q hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      change (if ∀ i ≠ j, q.1 (i, 0) = 0 ∧ q.1 (i, 1) = 0 then
        MvPowerSeries.coeff (blockProj j q.1) g₁ else 0) *
        (if ∀ i ≠ j, q.2 (i, 0) = 0 ∧ q.2 (i, 1) = 0 then
        MvPowerSeries.coeff (blockProj j q.2) g₂ else 0) = 0
      by_cases h1 : ∀ i ≠ j, q.1 (i, 0) = 0 ∧ q.1 (i, 1) = 0
      · have h2 : ¬ (∀ i ≠ j, q.2 (i, 0) = 0 ∧ q.2 (i, 1) = 0) := by
          intro h2; apply hm; intro i hi
          have h0 := DFunLike.congr_fun hq (i, 0)
          have h1' := DFunLike.congr_fun hq (i, 1)
          simp [(h1 i hi).1, (h1 i hi).2, (h2 i hi).1, (h2 i hi).2] at h0 h1'
          exact ⟨h0.symm, h1'.symm⟩
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  commutes' c := by
    ext m
    change (if ∀ i ≠ j, m (i, 0) = 0 ∧ m (i, 1) = 0 then
      MvPowerSeries.coeff (blockProj j m) (MvPowerSeries.C c) else 0) =
      MvPowerSeries.coeff m (MvPowerSeries.C c)
    rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
    by_cases hm : m = 0
    · subst hm
      have h0 : blockProj j 0 = 0 := by ext b; simp [blockProj_apply]
      simp [h0]
    · rw [if_neg hm]
      split_ifs with h1 h2
      · exfalso; apply hm; ext ⟨i, b⟩
        by_cases hij : i = j
        · subst hij; have := DFunLike.congr_fun h2 b; simpa [blockProj_apply] using this
        · fin_cases b
          · exact (h1 i hij).1
          · exact (h1 i hij).2
      · rfl
      · rfl

lemma blockEmbedRaw_X (K : Type*) [Field K] {d : ℕ} (j : Fin d) (b : Fin 2) :
    blockEmbedRaw K j (MvPowerSeries.X b) = MvPowerSeries.X (j, b) := by
  ext m
  change (if ∀ i ≠ j, m (i, 0) = 0 ∧ m (i, 1) = 0 then
    MvPowerSeries.coeff (blockProj j m) (MvPowerSeries.X b) else 0) =
    MvPowerSeries.coeff m (MvPowerSeries.X (j, b))
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases hm : m = Finsupp.single (j, b) 1
  · subst hm
    have h1 : ∀ i ≠ j, (Finsupp.single (j, b) 1) (i, 0) = 0 ∧
        (Finsupp.single (j, b) 1) (i, 1) = 0 := fun i hi => by
      simp [Ne.symm hi]
    rw [if_pos h1]
    have h2 : blockProj j (Finsupp.single (j, b) 1) = Finsupp.single b 1 := by
      ext b'; simp [blockProj_apply, Finsupp.single_apply]
    simp [h2]
  · rw [if_neg hm]
    split_ifs with h1 h2
    · exfalso; apply hm; ext ⟨i, b'⟩
      by_cases hij : i = j
      · subst hij
        have := DFunLike.congr_fun h2 b'
        simpa [blockProj_apply, Finsupp.single_apply] using this
      · simp [hij]
        fin_cases b'
        · exact (h1 i hij).1
        · exact (h1 i hij).2
    · rfl
    · rfl

noncomputable def blockEmbed (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool) (j : Fin d) :
    LocalModel K (isNode j) →ₐ[K] NodeProductRing K isNode :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K (prodIdeal K isNode)).comp (blockEmbedRaw K j))
    (fun f hf => by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hf
      intro g hg
      rw [Set.mem_singleton_iff.mp hg]
      change Ideal.Quotient.mk (prodIdeal K isNode) (blockEmbedRaw K j (localRel K (isNode j))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have heq : blockEmbedRaw K j (localRel K (isNode j)) = relGen K isNode j := by
        unfold localRel relGen
        cases isNode j
        · simp [blockEmbedRaw_X]
        · simp [map_mul, blockEmbedRaw_X]
      rw [heq]
      exact Ideal.subset_span ⟨j, rfl⟩)

noncomputable def nodeProductConstCoeff (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool) :
    NodeProductRing K isNode →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (constCoeffAlgHom K) (fun f hf => by
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun c x _ hx => by simp [smul_eq_mul, hx]) hf
    rintro _ ⟨j, rfl⟩
    change MvPowerSeries.constantCoeff (relGen K isNode j) = 0
    unfold relGen
    cases isNode j <;> simp [MvPowerSeries.constantCoeff_X])

noncomputable def nodeProductMax (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool) :
    Ideal (NodeProductRing K isNode) :=
  RingHom.ker (nodeProductConstCoeff K isNode).toRingHom

/-! ### Extracted Helper 1: Bounded-box evaluation algebra homomorphism -/

noncomputable def boundedBox (d N : ℕ) : Finset ((Fin d × Fin 2) →₀ ℕ) := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin d × Fin 2 => Finset.range N)).image
    Finsupp.equivFunOnFinite.symm).filter (fun m => ∀ j : Fin d, m (j, 0) + m (j, 1) < N)

lemma mem_boundedBox_iff (d N : ℕ) (m : (Fin d × Fin 2) →₀ ℕ) :
    m ∈ boundedBox d N ↔ ∀ j : Fin d, m (j, 0) + m (j, 1) < N := by
  classical
  simp only [boundedBox, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hm
    refine ⟨⟨fun p => m p, fun ⟨j, b⟩ => ?_, by ext p; simp⟩, hm⟩
    have hj := hm j
    fin_cases b
    · change m (j, 0) < N; omega
    · change m (j, 1) < N; omega

noncomputable def boundedBoxEvalAlgHom {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {d N : ℕ} (hNpos : 1 ≤ N) (u : (Fin d × Fin 2) → R)
    (hu_nilp : ∀ (j : Fin d) (a b : ℕ), N ≤ a + b → u (j, 0) ^ a * u (j, 1) ^ b = 0) :
    MvPowerSeries (Fin d × Fin 2) K →ₐ[K] R := by
  classical
  have hprod_zero : ∀ m : (Fin d × Fin 2) →₀ ℕ, m ∉ boundedBox d N →
      (∏ p : Fin d × Fin 2, u p ^ m p) = 0 := fun m hm => by
    rw [mem_boundedBox_iff] at hm
    push Not at hm
    rcases hm with ⟨j₀, hj₀⟩
    have hsplit : (∏ p : Fin d × Fin 2, u p ^ m p) =
        (u (j₀, 0) ^ m (j₀, 0) * u (j₀, 1) ^ m (j₀, 1)) *
        ∏ p ∈ (Finset.univ.erase (j₀, (0 : Fin 2))).erase (j₀, (1 : Fin 2)), u p ^ m p := by
      rw [← Finset.mul_prod_erase Finset.univ (fun p => u p ^ m p) (Finset.mem_univ (j₀, 0))]
      have hmem1 : (j₀, (1 : Fin 2)) ∈ Finset.univ.erase (j₀, (0 : Fin 2)) :=
        Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ (fun p => u p ^ m p) hmem1, mul_assoc]
    rw [hsplit, hu_nilp j₀ _ _ hj₀, zero_mul]
  exact
    { toFun := fun f =>
        ∑ m ∈ boundedBox d N, (MvPowerSeries.coeff m f) • ∏ p : Fin d × Fin 2, u p ^ m p
      map_zero' := by simp
      map_one' := by
        have h0box : (0 : (Fin d × Fin 2) →₀ ℕ) ∈ boundedBox d N :=
          (mem_boundedBox_iff d N 0).mpr fun j => by simp; omega
        rw [Finset.sum_eq_single 0]
        · simp
        · intro m _ hm; rw [MvPowerSeries.coeff_one, if_neg hm, zero_smul K]
        · intro h; exact absurd h0box h
      map_add' := fun f g => by
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_mul' := fun f g => by
        have hsum_L : ∑ m ∈ boundedBox d N,
            (MvPowerSeries.coeff m (f * g)) • ∏ p : Fin d × Fin 2, u p ^ m p =
            ∑ m ∈ boundedBox d N, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
              (MvPowerSeries.coeff x.1 f * MvPowerSeries.coeff x.2 g) •
                ∏ p : Fin d × Fin 2, u p ^ m p :=
          Finset.sum_congr rfl fun m _ => by rw [MvPowerSeries.coeff_mul, Finset.sum_smul]
        rw [hsum_L, Finset.sum_mul_sum]
        have hLHS : ∑ m ∈ boundedBox d N, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
            (MvPowerSeries.coeff x.1 f * MvPowerSeries.coeff x.2 g) •
              ∏ p : Fin d × Fin 2, u p ^ m p =
            ∑ x ∈ (boundedBox d N ×ˢ boundedBox d N).filter (fun x => x.1 + x.2 ∈ boundedBox d N),
              ((MvPowerSeries.coeff x.1 f) • ∏ p : Fin d × Fin 2, u p ^ x.1 p) *
              ((MvPowerSeries.coeff x.2 g) • ∏ p : Fin d × Fin 2, u p ^ x.2 p) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun (z : Σ _ : (Fin d × Fin 2) →₀ ℕ,
              ((Fin d × Fin 2) →₀ ℕ) × ((Fin d × Fin 2) →₀ ℕ)) _ => z.2) ?_ ?_ ?_ ?_
          · intro z hz
            rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hz
            rw [Finset.mem_filter, Finset.mem_product]
            refine ⟨⟨?_, ?_⟩, hz.2.symm ▸ hz.1⟩
            · rw [mem_boundedBox_iff] at hz ⊢; intro j
              have := hz.1 j; have h0 := DFunLike.congr_fun hz.2 (j, 0)
              have h1 := DFunLike.congr_fun hz.2 (j, 1); simp at h0 h1; omega
            · rw [mem_boundedBox_iff] at hz ⊢; intro j
              have := hz.1 j; have h0 := DFunLike.congr_fun hz.2 (j, 0)
              have h1 := DFunLike.congr_fun hz.2 (j, 1); simp at h0 h1; omega
          · intro z₁ hz₁ z₂ hz₂ heq
            rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hz₁ hz₂
            have hfst : z₁.1 = z₂.1 := by rw [← hz₁.2, ← hz₂.2, heq]
            exact Sigma.ext hfst (heq_of_eq heq)
          · intro x hx
            rw [Finset.mem_filter, Finset.mem_product] at hx
            refine ⟨⟨x.1 + x.2, x⟩, ?_, rfl⟩
            rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
            exact ⟨hx.2, rfl⟩
          · intro z hz
            rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hz
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun p _ => ?_
            rw [← pow_add, ← Finsupp.add_apply, hz.2]
        rw [hLHS, ← Finset.sum_product']
        symm
        rw [← Finset.sum_filter_add_sum_filter_not (boundedBox d N ×ˢ boundedBox d N)
          (fun x => x.1 + x.2 ∈ boundedBox d N)]
        have hzero : ∑ x ∈ (boundedBox d N ×ˢ boundedBox d N).filter
            (fun x => x.1 + x.2 ∉ boundedBox d N),
            ((MvPowerSeries.coeff x.1 f) • ∏ p : Fin d × Fin 2, u p ^ x.1 p) *
            ((MvPowerSeries.coeff x.2 g) • ∏ p : Fin d × Fin 2, u p ^ x.2 p) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hnot : x.1 + x.2 ∉ boundedBox d N := (Finset.mem_filter.mp hx).2
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.prod_mul_distrib]
          have hp : (∏ p : Fin d × Fin 2, u p ^ x.1 p * u p ^ x.2 p) =
              ∏ p : Fin d × Fin 2, u p ^ (x.1 + x.2) p :=
            Finset.prod_congr rfl fun p _ => by rw [← pow_add, Finsupp.add_apply]
          rw [hp, hprod_zero _ hnot, smul_zero]
        rw [hzero, add_zero]
      commutes' := fun c => by
        have h0box : (0 : (Fin d × Fin 2) →₀ ℕ) ∈ boundedBox d N :=
          (mem_boundedBox_iff d N 0).mpr fun j => by simp; omega
        rw [Finset.sum_eq_single 0]
        · simp [Algebra.algebraMap_eq_smul_one]
        · intro m _ hm
          change (MvPowerSeries.coeff m (MvPowerSeries.C c)) • ∏ p : Fin d × Fin 2, u p ^ m p = 0
          rw [MvPowerSeries.coeff_C, if_neg hm, zero_smul K]
        · intro h; exact absurd h0box h }

lemma boundedBoxEvalAlgHom_X {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {d N : ℕ} (hNpos : 1 ≤ N) (u : (Fin d × Fin 2) → R)
    (hu_nilp : ∀ (j : Fin d) (a b : ℕ), N ≤ a + b → u (j, 0) ^ a * u (j, 1) ^ b = 0)
    (p : Fin d × Fin 2) :
    boundedBoxEvalAlgHom (K := K) hNpos u hu_nilp (MvPowerSeries.X p) = u p := by
  classical
  by_cases hN2 : 2 ≤ N
  · have hp_box : Finsupp.single p 1 ∈ boundedBox d N := by
      rw [mem_boundedBox_iff]; intro j
      rcases p with ⟨i, b⟩
      by_cases hij : i = j
      · subst hij
        fin_cases b
        · change (Finsupp.single (i, (0 : Fin 2)) 1) (i, 0) +
            (Finsupp.single (i, (0 : Fin 2)) 1) (i, 1) < N
          simp; omega
        · change (Finsupp.single (i, (1 : Fin 2)) 1) (i, 0) +
            (Finsupp.single (i, (1 : Fin 2)) 1) (i, 1) < N
          simp; omega
      · simp [hij]; omega
    change ∑ m ∈ boundedBox d N, (MvPowerSeries.coeff m (MvPowerSeries.X p)) •
      ∏ q : Fin d × Fin 2, u q ^ m q = u p
    rw [Finset.sum_eq_single (Finsupp.single p 1)]
    · rw [MvPowerSeries.coeff_X, if_pos rfl, one_smul, Finset.prod_eq_single p]
      · simp
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ p) h
    · intro m _ hm; rw [MvPowerSeries.coeff_X, if_neg hm, zero_smul K]
    · intro h; exact absurd hp_box h
  · have hN1 : N = 1 := by omega
    have hup0 : u p = 0 := by
      rcases p with ⟨i, b⟩
      fin_cases b
      · have := hu_nilp i 1 0 (by omega); simpa using this
      · have := hu_nilp i 0 1 (by omega); simpa using this
    rw [hup0]
    change ∑ m ∈ boundedBox d N, (MvPowerSeries.coeff m (MvPowerSeries.X p)) •
      ∏ q : Fin d × Fin 2, u q ^ m q = 0
    apply Finset.sum_eq_zero
    intro m hm
    rw [mem_boundedBox_iff] at hm
    have hm0 : m = 0 := by
      ext ⟨i, b⟩
      have hi := hm i
      fin_cases b
      · change m (i, 0) = 0; omega
      · change m (i, 1) = 0; omega
    subst hm0
    have hne : (0 : (Fin d × Fin 2) →₀ ℕ) ≠ Finsupp.single p 1 := by
      intro h; have := DFunLike.congr_fun h p; simp at this
    rw [MvPowerSeries.coeff_X, if_neg hne, zero_smul K]

lemma boundedBoxEvalAlgHom_blockEmbedRaw {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {d N : ℕ} (hNpos : 1 ≤ N) (u : (Fin d × Fin 2) → R)
    (hu_nilp : ∀ (j : Fin d) (a b : ℕ), N ≤ a + b → u (j, 0) ^ a * u (j, 1) ^ b = 0)
    (j : Fin d) (η : MvPowerSeries (Fin 2) K →ₐ[K] R)
    (hη_X : ∀ b : Fin 2, η (MvPowerSeries.X b) = u (j, b))
    (hη_ker : ∀ h ∈ (RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin 2) (R := K))) ^ N, η h = 0)
    (g : MvPowerSeries (Fin 2) K) :
    boundedBoxEvalAlgHom (K := K) hNpos u hu_nilp (blockEmbedRaw K j g) = η g := by
  classical
  let box2 : Finset (Fin 2 →₀ ℕ) :=
    ((Fintype.piFinset (fun _ : Fin 2 => Finset.range N)).image
      Finsupp.equivFunOnFinite.symm).filter (fun e => e 0 + e 1 < N)
  have hmem_box2 : ∀ e : Fin 2 →₀ ℕ, e ∈ box2 ↔ e 0 + e 1 < N := fun e => by
    simp only [box2, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
      Finset.mem_range]
    refine ⟨fun h => h.2, fun he => ⟨⟨fun b => e b, fun b => ?_, by ext b; simp⟩, he⟩⟩
    fin_cases b
    · change e 0 < N; omega
    · change e 1 < N; omega
  let gTrunc : MvPowerSeries (Fin 2) K :=
    ∑ e ∈ box2, (MvPowerSeries.coeff e g) • MvPowerSeries.monomial e (1 : K)
  have hdiff_zero : ∀ e : Fin 2 →₀ ℕ, totalDeg e < N →
      MvPowerSeries.coeff e (g - gTrunc) = 0 := fun e he => by
    have he2 : e ∈ box2 := (hmem_box2 e).mpr (by simpa [totalDeg, Fin.sum_univ_two] using he)
    rw [map_sub, map_sum, Finset.sum_eq_single e]
    · simp
    · intro e' _ hne; simp [MvPowerSeries.coeff_monomial, Ne.symm hne]
    · intro h; exact absurd he2 h
  have hdiff_mem : g - gTrunc ∈
      (RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin 2) (R := K))) ^ N :=
    mem_ker_constCoeff_pow_of_coeff_zero N (g - gTrunc) hdiff_zero
  have hΘ_diff : boundedBoxEvalAlgHom (K := K) hNpos u hu_nilp
      (blockEmbedRaw K j (g - gTrunc)) = 0 := by
    change ∑ m ∈ boundedBox d N, (MvPowerSeries.coeff m (blockEmbedRaw K j (g - gTrunc))) •
      ∏ p : Fin d × Fin 2, u p ^ m p = 0
    apply Finset.sum_eq_zero
    intro m hm
    rw [mem_boundedBox_iff] at hm
    change (if ∀ i ≠ j, m (i, 0) = 0 ∧ m (i, 1) = 0 then
      MvPowerSeries.coeff (blockProj j m) (g - gTrunc) else 0) • _ = 0
    split_ifs with h1
    · rw [hdiff_zero (blockProj j m) (by
        simpa [totalDeg, Fin.sum_univ_two, blockProj_apply] using hm j), zero_smul K]
    · rw [zero_smul K]
  have hagree : boundedBoxEvalAlgHom (K := K) hNpos u hu_nilp (blockEmbedRaw K j gTrunc) =
      η gTrunc := by
    simp only [gTrunc, map_sum, map_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rw [monomial_eq_prod_X_pow, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [map_pow, map_pow, map_pow, blockEmbedRaw_X, boundedBoxEvalAlgHom_X, hη_X]
  have h1 : boundedBoxEvalAlgHom (K := K) hNpos u hu_nilp (blockEmbedRaw K j g) =
      boundedBoxEvalAlgHom (K := K) hNpos u hu_nilp (blockEmbedRaw K j gTrunc) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]; exact hΘ_diff
  have h2 : η g = η gTrunc := by
    rw [← sub_eq_zero, ← map_sub]; exact hη_ker (g - gTrunc) hdiff_mem
  rw [h1, h2, hagree]

/-! ### Extracted Helper 2: AdicCompletion isomorphism from quotient bijections -/

lemma adicCompletion_iso_nodeProductRing_of_quot_bij
    {K T : Type*} [Field K] [CommRing T] [Algebra K T]
    {d : ℕ} (isNode : Fin d → Bool)
    (M : Ideal T)
    (Ψ : T →ₐ[K] NodeProductRing K isNode)
    (hΨ_pow : ∀ N : ℕ, Ideal.map Ψ.toRingHom (M ^ N) ≤ (nodeProductMax K isNode) ^ N)
    (hΨBar_bij : ∀ N : ℕ, Function.Bijective (Ideal.Quotient.liftₐ (M ^ N)
      ((Ideal.Quotient.mkₐ K ((nodeProductMax K isNode) ^ N)).comp Ψ) (fun t ht => by
        change Ideal.Quotient.mk ((nodeProductMax K isNode) ^ N) (Ψ t) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact hΨ_pow N (Ideal.mem_map_of_mem _ ht)))) :
    Nonempty (AdicCompletion M T ≃+* NodeProductRing K isNode) := by
  classical
  let S := NodeProductRing K isNode
  let maxS : Ideal S := nodeProductMax K isNode
  let ΨBar : ∀ N : ℕ, (T ⧸ M ^ N) →ₐ[K] (S ⧸ maxS ^ N) := fun N =>
    Ideal.Quotient.liftₐ (M ^ N) ((Ideal.Quotient.mkₐ K (maxS ^ N)).comp Ψ) (fun t ht => by
      change Ideal.Quotient.mk (maxS ^ N) (Ψ t) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hΨ_pow N (Ideal.mem_map_of_mem _ ht))
  let ΨEquiv : ∀ N : ℕ, (T ⧸ M ^ N) ≃ₐ[K] (S ⧸ maxS ^ N) :=
    fun N => AlgEquiv.ofBijective (ΨBar N) (hΨBar_bij N)
  have hΨBar_factor : ∀ {m n : ℕ} (hmn : m ≤ n) (x : T ⧸ M ^ n),
      Ideal.Quotient.factor (ideal_pow_le_of_le maxS hmn) (ΨEquiv n x) =
        ΨEquiv m (Ideal.Quotient.factor (ideal_pow_le_of_le M hmn) x) := by
    intro m n hmn x
    rcases Ideal.Quotient.mk_surjective x with ⟨t, rfl⟩
    rfl
  have hΨEquiv_symm_factor : ∀ {m n : ℕ} (hmn : m ≤ n) (y : S ⧸ maxS ^ n),
      Ideal.Quotient.factor (ideal_pow_le_of_le M hmn) ((ΨEquiv n).symm y) =
        (ΨEquiv m).symm (Ideal.Quotient.factor (ideal_pow_le_of_le maxS hmn) y) := by
    intro m n hmn y
    apply (ΨEquiv m).injective
    rw [AlgEquiv.apply_symm_apply, ← hΨBar_factor hmn, AlgEquiv.apply_symm_apply]
  let mkVal : S → AdicCompletion M T := fun s =>
    ⟨fun N => (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ N))).symm
      ((ΨEquiv N).symm (Ideal.Quotient.mk (maxS ^ N) s)),
     fun {m n} hmn => by
      apply (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ m))).injective
      have hcomm : ∀ z : T ⧸ (M ^ n • (⊤ : Submodule T T)),
          Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ m))
            (AdicCompletion.transitionMap M T hmn z) =
          Ideal.Quotient.factor (ideal_pow_le_of_le M hmn)
            (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ n)) z) := fun z => by
        rcases Submodule.Quotient.mk_surjective (M ^ n • (⊤ : Submodule T T)) z with ⟨r, rfl⟩
        rfl
      rw [hcomm, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
          hΨEquiv_symm_factor hmn]
      rfl⟩
  let Φinv : S →+* AdicCompletion M T :=
    { toFun := mkVal
      map_zero' := by apply AdicCompletion.ext; intro N; simp [mkVal]
      map_one' := by
        apply AdicCompletion.ext; intro N
        rw [AdicCompletion.val_one]; simp [mkVal]
      map_add' := fun s₁ s₂ => by
        apply AdicCompletion.ext; intro N
        change (mkVal (s₁ + s₂)).val N = (mkVal s₁ + mkVal s₂).val N
        rw [AdicCompletion.val_add]; simp [mkVal]
      map_mul' := fun s₁ s₂ => by
        apply AdicCompletion.ext; intro N
        change (mkVal (s₁ * s₂)).val N = (mkVal s₁ * mkVal s₂).val N
        rw [AdicCompletion.val_mul]; simp [mkVal] }
  have hvalid_zero_of_maxS_pow : ∀ (N : ℕ) (f : MvPowerSeries (Fin d × Fin 2) K),
      Ideal.Quotient.mk (prodIdeal K isNode) f ∈ maxS ^ N →
      ∀ m : (Fin d × Fin 2) →₀ ℕ, ValidExp isNode m → totalDeg m < N →
        MvPowerSeries.coeff m f = 0 := fun N f hf m hm hdeg => by
    have hmap : Ideal.map (Ideal.Quotient.mk (prodIdeal K isNode))
        ((RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin d × Fin 2) (R := K))) ^ N) =
        maxS ^ N := by
      rw [Ideal.map_pow]; congr 1
      ext s
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact hg
      · intro hs; rcases Ideal.Quotient.mk_surjective s with ⟨g, rfl⟩; exact ⟨g, hs, rfl⟩
    rw [← hmap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hf
    rcases hf with ⟨g, hg, hgf⟩
    have hdiff : f - g ∈ prodIdeal K isNode :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hgf, sub_self])
    have hg0 : MvPowerSeries.coeff m g = 0 := coeff_eq_zero_of_mem_ker_constCoeff_pow hg hdeg
    have hdiff0 : MvPowerSeries.coeff m (f - g) = 0 := by
      let ε := canonicalBranch isNode m hm
      have hbr : branchHom K ε.1 (f - g) = 0 := by
        refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
          (fun c a _ ha => by simp [smul_eq_mul, ha]) hdiff
        rintro _ ⟨j, rfl⟩
        exact branchHom_relGen_eq_zero K isNode ε j
      have := congrFun hbr (projExp m)
      change MvPowerSeries.coeff (liftExp ε.1 (projExp m)) (f - g) = 0 at this
      rwa [liftExp_canonicalBranch] at this
    rw [map_sub, hg0, sub_zero] at hdiff0
    exact hdiff0
  have hΦinv_bij : Function.Bijective Φinv := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro s hs
      rcases Ideal.Quotient.mk_surjective s with ⟨f, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem]
      apply mem_prodIdeal_of_valid_coeff_zero
      intro m hm
      have hN : Ideal.Quotient.mk (maxS ^ (totalDeg m + 1))
          (Ideal.Quotient.mk (prodIdeal K isNode) f) = 0 := by
        have hv := congrArg (fun z : AdicCompletion M T =>
          adicEvalRingHom M (totalDeg m + 1) z) hs
        rw [map_zero] at hv
        have h1 : adicEvalRingHom M (totalDeg m + 1) (Φinv (Ideal.Quotient.mk _ f)) =
            (ΨEquiv (totalDeg m + 1)).symm (Ideal.Quotient.mk (maxS ^ (totalDeg m + 1))
              (Ideal.Quotient.mk _ f)) := by
          change Ideal.quotEquivOfEq _ ((Ideal.quotEquivOfEq _).symm _) = _
          exact RingEquiv.apply_symm_apply _ _
        rw [h1] at hv
        exact (ΨEquiv (totalDeg m + 1)).symm.injective (by simpa using hv)
      exact hvalid_zero_of_maxS_pow (totalDeg m + 1) f (Ideal.Quotient.eq_zero_iff_mem.mp hN)
        m hm (Nat.lt_succ_self _)
    · intro xhat
      have hrep : ∀ N : ℕ, ∃ fN : MvPowerSeries (Fin d × Fin 2) K,
          Ideal.Quotient.mk (maxS ^ N) (Ideal.Quotient.mk (prodIdeal K isNode) fN) =
            ΨEquiv N (adicEvalRingHom M N xhat) := fun N => by
        rcases Ideal.Quotient.mk_surjective (ΨEquiv N (adicEvalRingHom M N xhat)) with ⟨sN, hsN⟩
        rcases Ideal.Quotient.mk_surjective sN with ⟨fN, rfl⟩
        exact ⟨fN, hsN⟩
      choose fN hfN using hrep
      let f : MvPowerSeries (Fin d × Fin 2) K := fun m =>
        if ValidExp isNode m then MvPowerSeries.coeff m (fN (totalDeg m + 1)) else 0
      refine ⟨Ideal.Quotient.mk (prodIdeal K isNode) f, ?_⟩
      apply AdicCompletion.ext; intro N
      apply (Ideal.quotEquivOfEq (smul_top_eq_ideal (M ^ N))).injective
      change adicEvalRingHom M N (Φinv (Ideal.Quotient.mk (prodIdeal K isNode) f)) =
        adicEvalRingHom M N xhat
      have h1 : adicEvalRingHom M N (Φinv (Ideal.Quotient.mk (prodIdeal K isNode) f)) =
          (ΨEquiv N).symm (Ideal.Quotient.mk (maxS ^ N)
            (Ideal.Quotient.mk (prodIdeal K isNode) f)) := by
        change Ideal.quotEquivOfEq _ ((Ideal.quotEquivOfEq _).symm _) = _
        exact RingEquiv.apply_symm_apply _ _
      rw [h1]
      apply (ΨEquiv N).injective
      rw [AlgEquiv.apply_symm_apply, ← hfN N, ← sub_eq_zero, ← map_sub, ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
      let low : MvPowerSeries (Fin d × Fin 2) K := fun m =>
        if totalDeg m < N then MvPowerSeries.coeff m (f - fN N) else 0
      let high : MvPowerSeries (Fin d × Fin 2) K := fun m =>
        if totalDeg m < N then 0 else MvPowerSeries.coeff m (f - fN N)
      have hsplit : f - fN N = low + high := by
        ext m
        change MvPowerSeries.coeff m (f - fN N) =
          (if totalDeg m < N then MvPowerSeries.coeff m (f - fN N) else 0) +
          (if totalDeg m < N then 0 else MvPowerSeries.coeff m (f - fN N))
        split_ifs <;> simp
      have hlow_mem : low ∈ prodIdeal K isNode := by
        apply mem_prodIdeal_of_valid_coeff_zero
        intro m hm
        change (if totalDeg m < N then MvPowerSeries.coeff m (f - fN N) else 0) = 0
        split_ifs with hlt
        · have hle : totalDeg m + 1 ≤ N := hlt
          have hfac := hΨBar_factor hle (adicEvalRingHom M N xhat)
          rw [adicEvalRingHom_factor M hle xhat, ← hfN N, ← hfN (totalDeg m + 1)] at hfac
          have hmem_k : Ideal.Quotient.mk (prodIdeal K isNode) (fN N - fN (totalDeg m + 1)) ∈
              maxS ^ (totalDeg m + 1) := by
            have hfac' : Ideal.Quotient.mk (maxS ^ (totalDeg m + 1))
                (Ideal.Quotient.mk (prodIdeal K isNode) (fN N)) =
                Ideal.Quotient.mk (maxS ^ (totalDeg m + 1))
                (Ideal.Quotient.mk (prodIdeal K isNode) (fN (totalDeg m + 1))) := hfac
            rw [map_sub]
            exact Ideal.Quotient.eq.mp hfac'
          have hcz := hvalid_zero_of_maxS_pow (totalDeg m + 1) (fN N - fN (totalDeg m + 1))
            hmem_k m hm (Nat.lt_succ_self _)
          rw [map_sub, sub_eq_zero] at hcz
          rw [map_sub]
          change (if ValidExp isNode m then MvPowerSeries.coeff m (fN (totalDeg m + 1)) else 0) -
            MvPowerSeries.coeff m (fN N) = 0
          rw [if_pos hm, hcz, sub_self]
        · rfl
      have hhigh_mem : high ∈
          (RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin d × Fin 2) (R := K))) ^ N :=
        mem_ker_constCoeff_pow_of_coeff_zero N high (fun m hm => by
          change (if totalDeg m < N then 0 else MvPowerSeries.coeff m (f - fN N)) = 0
          rw [if_pos hm])
      rw [hsplit, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hlow_mem, zero_add]
      have hmap : Ideal.map (Ideal.Quotient.mk (prodIdeal K isNode))
          ((RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin d × Fin 2) (R := K))) ^ N) ≤
          maxS ^ N := by
        rw [Ideal.map_pow]; refine ideal_pow_mono ?_ N
        rw [Ideal.map_le_iff_le_comap]; exact fun _ h => h
      exact hmap (Ideal.mem_map_of_mem _ hhigh_mem)
  exact ⟨(RingEquiv.ofBijective Φinv hΦinv_bij).symm⟩

lemma trunc_sub_mem_blockPowIdeal {K : Type*} [Field K] {d N : ℕ} (isNode : Fin d → Bool)
    (f : MvPowerSeries (Fin d × Fin 2) K) :
    Ideal.Quotient.mk (prodIdeal K isNode)
      ((∑ m ∈ boundedBox d N, (MvPowerSeries.coeff m f) • MvPowerSeries.monomial m (1 : K)) - f) ∈
      ⨆ j : Fin d, Ideal.map (blockEmbed K isNode j).toRingHom ((localMax K (isNode j)) ^ N) := by
  classical
  let LN : Ideal (NodeProductRing K isNode) :=
    ⨆ j : Fin d, Ideal.map (blockEmbed K isNode j).toRingHom ((localMax K (isNode j)) ^ N)
  let fTrunc : MvPowerSeries (Fin d × Fin 2) K :=
    ∑ m ∈ boundedBox d N, (MvPowerSeries.coeff m f) • MvPowerSeries.monomial m (1 : K)
  let E : Finset ((Fin d × Fin 2) →₀ ℕ) :=
    (Finset.univ ×ˢ Finset.range (N + 1)).image (fun jr : Fin d × ℕ =>
      Finsupp.single (jr.1, (0 : Fin 2)) jr.2 + Finsupp.single (jr.1, (1 : Fin 2)) (N - jr.2))
  have hcov : ∀ m : (Fin d × Fin 2) →₀ ℕ, MvPowerSeries.coeff m (fTrunc - f) ≠ 0 →
      ∃ e ∈ E, e ≤ m := by
    intro m hm
    have hnot : m ∉ boundedBox d N := by
      intro hmb
      apply hm
      rw [map_sub, map_sum, Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; simp [MvPowerSeries.coeff_monomial, Ne.symm hne]
      · intro h; exact absurd hmb h
    rw [mem_boundedBox_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨j₀, hj₀⟩
    let r := min (m (j₀, 0)) N
    have hr_mem : (j₀, r) ∈ Finset.univ ×ˢ Finset.range (N + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_univ j₀, Finset.mem_range.mpr (by omega)⟩
    refine ⟨Finsupp.single (j₀, 0) r + Finsupp.single (j₀, 1) (N - r),
      Finset.mem_image.mpr ⟨(j₀, r), hr_mem, rfl⟩, ?_⟩
    intro ⟨i, b⟩
    by_cases hij : i = j₀
    · subst hij
      fin_cases b
      · change (Finsupp.single (i, (0 : Fin 2)) r + Finsupp.single (i, (1 : Fin 2)) (N - r))
          (i, 0) ≤ m (i, 0)
        simp; omega
      · change (Finsupp.single (i, (0 : Fin 2)) r + Finsupp.single (i, (1 : Fin 2)) (N - r))
          (i, 1) ≤ m (i, 1)
        simp; omega
    · simp [hij]
  have hmem_span := mem_span_monomials_of_support_covered (E := E) (fTrunc - f) hcov
  have hspan_le : Ideal.map (Ideal.Quotient.mk (prodIdeal K isNode))
      (Ideal.span ((fun e => MvPowerSeries.monomial e (1 : K)) '' (E : Set _))) ≤ LN := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨e, heE, rfl⟩, rfl⟩
    rcases Finset.mem_image.mp heE with ⟨⟨j₀, r⟩, hr_mem, rfl⟩
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hr_mem).2)
    have hmon : MvPowerSeries.monomial
        (Finsupp.single (j₀, (0 : Fin 2)) r + Finsupp.single (j₀, (1 : Fin 2)) (N - r)) (1 : K) =
        blockEmbedRaw K j₀ ((MvPowerSeries.X (0 : Fin 2)) ^ r *
          (MvPowerSeries.X (1 : Fin 2)) ^ (N - r)) := by
      rw [map_mul, map_pow, map_pow, blockEmbedRaw_X, blockEmbedRaw_X, monomial_eq_prod_X_pow]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (j₀, (0 : Fin 2)))]
      have hm1 : (j₀, (1 : Fin 2)) ∈ Finset.univ.erase (j₀, (0 : Fin 2)) :=
        Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hm1]
      have hrest : ∏ p ∈ (Finset.univ.erase (j₀, (0 : Fin 2))).erase (j₀, (1 : Fin 2)),
          (MvPowerSeries.X p : MvPowerSeries (Fin d × Fin 2) K) ^
            ((Finsupp.single (j₀, (0 : Fin 2)) r +
              Finsupp.single (j₀, (1 : Fin 2)) (N - r)) p) = 1 := by
        refine Finset.prod_eq_one fun ⟨i, b⟩ hp => ?_
        have hne1 : (i, b) ≠ (j₀, (1 : Fin 2)) := (Finset.mem_erase.mp hp).1
        have hne0 : (i, b) ≠ (j₀, (0 : Fin 2)) :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        simp [hne0, hne1]
      rw [hrest, mul_one]
      simp
    dsimp only
    rw [hmon]
    change blockEmbed K isNode j₀ (Ideal.Quotient.mk _ ((MvPowerSeries.X 0) ^ r *
      (MvPowerSeries.X 1) ^ (N - r))) ∈ LN
    refine le_iSup (fun i : Fin d =>
      Ideal.map (blockEmbed K isNode i).toRingHom ((localMax K (isNode i)) ^ N)) j₀
      (Ideal.mem_map_of_mem _ ?_)
    have h0 : Ideal.Quotient.mk (Ideal.span {localRel K (isNode j₀)})
        (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) ∈ localMax K (isNode j₀) := by
      change MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 2)) = 0
      exact MvPowerSeries.constantCoeff_X _
    have h1 : Ideal.Quotient.mk (Ideal.span {localRel K (isNode j₀)})
        (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K) ∈ localMax K (isNode j₀) := by
      change MvPowerSeries.constantCoeff (MvPowerSeries.X (1 : Fin 2)) = 0
      exact MvPowerSeries.constantCoeff_X _
    rw [map_mul, map_pow, map_pow]
    have hpow_eq : (localMax K (isNode j₀)) ^ r * (localMax K (isNode j₀)) ^ (N - r) =
        (localMax K (isNode j₀)) ^ N := by
      simpa [Nat.add_sub_of_le hrN] using (pow_add (localMax K (isNode j₀)) r (N - r)).symm
    exact hpow_eq ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow h0 r) (Ideal.pow_mem_pow h1 (N - r))
  exact hspan_le (Ideal.mem_map_of_mem _ hmem_span)

/-! ### Extracted Helper 3: Quotient bijection for a fixed positive level `N ≥ 1` -/

noncomputable def factorPsiMap
    {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {d : ℕ} (isNode : Fin d → Bool)
    (ψ : ∀ j : Fin d, B →ₐ[K] LocalModel K (isNode j)) :
    PiTensorProduct K (fun _ : Fin d => B) →ₐ[K] NodeProductRing K isNode :=
  piTensorAlgHom (fun j => (blockEmbed K isNode j).comp (ψ j))

noncomputable def blockPowIdealT
    (K B : Type*) [Field K] [CommRing B] [Algebra K B]
    {d : ℕ} (𝔪 : Fin d → Ideal B) (N : ℕ) :
    Ideal (PiTensorProduct K (fun _ : Fin d => B)) :=
  ⨆ j : Fin d, Ideal.map (factorAlgHom K B j).toRingHom ((𝔪 j) ^ N)

noncomputable def blockPowIdealS
    (K : Type*) [Field K] {d : ℕ} (isNode : Fin d → Bool) (N : ℕ) :
    Ideal (NodeProductRing K isNode) :=
  ⨆ j : Fin d, Ideal.map (blockEmbed K isNode j).toRingHom ((localMax K (isNode j)) ^ N)

lemma factorPsiMap_factorAlgHom
    {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {d : ℕ} (isNode : Fin d → Bool)
    (ψ : ∀ j : Fin d, B →ₐ[K] LocalModel K (isNode j)) (j : Fin d) (b : B) :
    factorPsiMap isNode ψ (factorAlgHom K B j b) = blockEmbed K isNode j (ψ j b) := by
  change piTensorAlgHom (fun i => (blockEmbed K isNode i).comp (ψ i))
    (PiTensorProduct.tprod K (Function.update 1 j b)) = _
  rw [piTensorAlgHom_tprod, Finset.prod_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma blockEmbed_mem_nodeProductMax
    {K : Type*} [Field K] {d : ℕ} (isNode : Fin d → Bool) (j : Fin d)
    (y : LocalModel K (isNode j)) (hy : y ∈ localMax K (isNode j)) :
    blockEmbed K isNode j y ∈ nodeProductMax K isNode := by
  rcases Ideal.Quotient.mk_surjective y with ⟨g, rfl⟩
  have hy' : MvPowerSeries.constantCoeff g = 0 := hy
  change MvPowerSeries.constantCoeff (blockEmbedRaw K j g) = 0
  change MvPowerSeries.coeff 0 (blockEmbedRaw K j g) = 0
  change (if ∀ i ≠ j, (0 : (Fin d × Fin 2) →₀ ℕ) (i, 0) = 0 ∧
    (0 : (Fin d × Fin 2) →₀ ℕ) (i, 1) = 0 then MvPowerSeries.coeff (blockProj j 0) g else 0) = 0
  have h0 : blockProj j 0 = 0 := by ext b; simp [blockProj_apply]
  simpa [h0] using hy'

lemma blockPowQuot_exists_fwd
    {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {d : ℕ} (isNode : Fin d → Bool)
    (𝔪 : Fin d → Ideal B)
    (ψ : ∀ j : Fin d, B →ₐ[K] LocalModel K (isNode j))
    (hψ_ker : ∀ (j : Fin d) (k : ℕ),
      RingHom.ker (((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ k)).comp (ψ j)).toRingHom) =
        (𝔪 j) ^ k)
    (N : ℕ) :
    ∃ ΨJ : (PiTensorProduct K (fun _ : Fin d => B) ⧸ blockPowIdealT K B 𝔪 N) →ₐ[K]
        (NodeProductRing K isNode ⧸ blockPowIdealS K isNode N),
      ∀ t, ΨJ (Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N) t) =
        Ideal.Quotient.mk (blockPowIdealS K isNode N) (factorPsiMap isNode ψ t) := by
  have hΨ_JN : Ideal.map (factorPsiMap isNode ψ).toRingHom (blockPowIdealT K B 𝔪 N) ≤
      blockPowIdealS K isNode N := by
    rw [blockPowIdealT, Ideal.map_le_iff_le_comap]
    refine iSup_le fun j => ?_
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change factorPsiMap isNode ψ (factorAlgHom K B j b) ∈ blockPowIdealS K isNode N
    rw [factorPsiMap_factorAlgHom]
    have hmem : ψ j b ∈ (localMax K (isNode j)) ^ N := by
      rw [← hψ_ker j N] at hb
      exact Ideal.Quotient.eq_zero_iff_mem.mp hb
    exact le_iSup (fun i : Fin d =>
      Ideal.map (blockEmbed K isNode i).toRingHom ((localMax K (isNode i)) ^ N)) j
      (Ideal.mem_map_of_mem _ hmem)
  exact ⟨Ideal.Quotient.liftₐ (blockPowIdealT K B 𝔪 N)
    ((Ideal.Quotient.mkₐ K (blockPowIdealS K isNode N)).comp (factorPsiMap isNode ψ))
    (fun t ht => by
      change Ideal.Quotient.mk (blockPowIdealS K isNode N) (factorPsiMap isNode ψ t) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hΨ_JN (Ideal.mem_map_of_mem _ ht)), fun _ => rfl⟩

lemma blockPowQuot_exists_bwd
    {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {d : ℕ} (isNode : Fin d → Bool)
    (𝔪 : Fin d → Ideal B)
    (ψ : ∀ j : Fin d, B →ₐ[K] LocalModel K (isNode j))
    (hψ_ker : ∀ (j : Fin d) (k : ℕ),
      RingHom.ker (((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ k)).comp (ψ j)).toRingHom) =
        (𝔪 j) ^ k)
    (hψ_surj : ∀ (j : Fin d) (k : ℕ),
      Function.Surjective ((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ k)).comp (ψ j)))
    {N : ℕ} (hNpos : 1 ≤ N) :
    ∃ ΘBar : (NodeProductRing K isNode ⧸ blockPowIdealS K isNode N) →ₐ[K]
        (PiTensorProduct K (fun _ : Fin d => B) ⧸ blockPowIdealT K B 𝔪 N),
      (∀ (j : Fin d) (b : B),
        ΘBar (Ideal.Quotient.mk (blockPowIdealS K isNode N) (blockEmbed K isNode j (ψ j b))) =
          Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N) (factorAlgHom K B j b)) ∧
      (∀ (j : Fin d) (b : Fin 2), ∃ a : B,
        ΘBar (Ideal.Quotient.mk (blockPowIdealS K isNode N)
          (Ideal.Quotient.mk (prodIdeal K isNode) (MvPowerSeries.X (j, b)))) =
          Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N) (factorAlgHom K B j a) ∧
        ψ j a - Ideal.Quotient.mk (Ideal.span {localRel K (isNode j)}) (MvPowerSeries.X b) ∈
          (localMax K (isNode j)) ^ N) ∧
      (∀ (f : MvPowerSeries (Fin d × Fin 2) K),
        ΘBar (Ideal.Quotient.mk (blockPowIdealS K isNode N)
          (Ideal.Quotient.mk (prodIdeal K isNode) f)) =
          ∑ m ∈ boundedBox d N, (MvPowerSeries.coeff m f) •
            ∏ p : Fin d × Fin 2,
              (ΘBar (Ideal.Quotient.mk (blockPowIdealS K isNode N)
                (Ideal.Quotient.mk (prodIdeal K isNode) (MvPowerSeries.X p)))) ^ m p) := by
  classical
  obtain ⟨ιJ, hιJ_mk⟩ :
      ∃ f : ∀ j : Fin d, (B ⧸ (𝔪 j) ^ N) →ₐ[K]
          (PiTensorProduct K (fun _ : Fin d => B) ⧸ blockPowIdealT K B 𝔪 N),
        ∀ (j : Fin d) (b : B), f j (Ideal.Quotient.mk ((𝔪 j) ^ N) b) =
          Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N) (factorAlgHom K B j b) :=
    ⟨fun j => Ideal.Quotient.liftₐ ((𝔪 j) ^ N)
      ((Ideal.Quotient.mkₐ K (blockPowIdealT K B 𝔪 N)).comp (factorAlgHom K B j))
      (fun b hb => by
        change Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N) (factorAlgHom K B j b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact le_iSup (fun i : Fin d =>
          Ideal.map (factorAlgHom K B i).toRingHom ((𝔪 i) ^ N)) j
          (Ideal.mem_map_of_mem _ hb)), fun _ _ => rfl⟩
  obtain ⟨ψBar, hψBar_mk⟩ :
      ∃ e : ∀ j : Fin d,
          (B ⧸ (𝔪 j) ^ N) ≃ₐ[K] (LocalModel K (isNode j) ⧸ (localMax K (isNode j)) ^ N),
        ∀ (j : Fin d) (b : B),
          e j (Ideal.Quotient.mk ((𝔪 j) ^ N) b) =
            Ideal.Quotient.mk ((localMax K (isNode j)) ^ N) (ψ j b) :=
    ⟨fun j =>
      AlgEquiv.ofBijective
        (Ideal.Quotient.liftₐ ((𝔪 j) ^ N)
          ((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ N)).comp (ψ j))
          (fun b hb => by rw [← hψ_ker j N] at hb; exact hb))
        ⟨by
          rw [injective_iff_map_eq_zero]
          intro q hq
          rcases Ideal.Quotient.mk_surjective q with ⟨b, rfl⟩
          rw [Ideal.Quotient.eq_zero_iff_mem, ← hψ_ker j N]
          exact hq,
         fun y => by
          rcases hψ_surj j N y with ⟨b, hb⟩
          exact ⟨Ideal.Quotient.mk ((𝔪 j) ^ N) b, hb⟩⟩,
     fun _ _ => rfl⟩
  let η : ∀ j : Fin d,
      MvPowerSeries (Fin 2) K →ₐ[K]
        (PiTensorProduct K (fun _ : Fin d => B) ⧸ blockPowIdealT K B 𝔪 N) := fun j =>
    (ιJ j).comp ((ψBar j).symm.toAlgHom.comp
      ((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ N)).comp
        (Ideal.Quotient.mkₐ K _)))
  let u : (Fin d × Fin 2) → (PiTensorProduct K (fun _ : Fin d => B) ⧸ blockPowIdealT K B 𝔪 N) :=
    fun p => η p.1 (MvPowerSeries.X p.2)
  have hu_rel : ∀ j : Fin d,
      (if isNode j then u (j, 0) * u (j, 1) else u (j, 1)) = 0 := fun j => by
    have hrel0 : η j (localRel K (isNode j)) = 0 := by
      dsimp [η]
      have : Ideal.Quotient.mk (Ideal.span {localRel K (isNode j)}) (localRel K (isNode j)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      simp [this]
    unfold localRel at hrel0
    cases h : isNode j
    · simp [h, u] at hrel0 ⊢; exact hrel0
    · simp [h, u, map_mul] at hrel0 ⊢; exact hrel0
  have hu_nilp : ∀ (j : Fin d) (a b : ℕ), N ≤ a + b →
      u (j, 0) ^ a * u (j, 1) ^ b = 0 := fun j a b hab => by
    have hmem : (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) ^ a *
        (MvPowerSeries.X (1 : Fin 2)) ^ b ∈
        (RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin 2) (R := K))) ^ N := by
      have h0 : (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) ∈
          RingHom.ker MvPowerSeries.constantCoeff := by
        simp [RingHom.mem_ker, MvPowerSeries.constantCoeff_X]
      have h1 : (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K) ∈
          RingHom.ker MvPowerSeries.constantCoeff := by
        simp [RingHom.mem_ker, MvPowerSeries.constantCoeff_X]
      have hpow := Ideal.mul_mem_mul (Ideal.pow_mem_pow h0 a) (Ideal.pow_mem_pow h1 b)
      rw [← pow_add] at hpow
      exact (ideal_pow_le_of_le _ hab) hpow
    have hker : Ideal.map (Ideal.Quotient.mk (Ideal.span {localRel K (isNode j)}))
        ((RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin 2) (R := K))) ^ N) ≤
        (localMax K (isNode j)) ^ N := by
      rw [Ideal.map_pow]; refine ideal_pow_mono ?_ N
      rw [Ideal.map_le_iff_le_comap]; exact fun _ h => h
    have hz : Ideal.Quotient.mk ((localMax K (isNode j)) ^ N)
        (Ideal.Quotient.mk _ ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) ^ a *
          (MvPowerSeries.X (1 : Fin 2)) ^ b)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hker (Ideal.mem_map_of_mem _ hmem))
    have hη0 : η j ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) ^ a *
        (MvPowerSeries.X (1 : Fin 2)) ^ b) = 0 := by
      dsimp [η]; rw [hz, map_zero, map_zero]
    simpa [u, map_mul, map_pow] using hη0
  let Θ : MvPowerSeries (Fin d × Fin 2) K →ₐ[K]
      (PiTensorProduct K (fun _ : Fin d => B) ⧸ blockPowIdealT K B 𝔪 N) :=
    boundedBoxEvalAlgHom hNpos u hu_nilp
  have hΘ_X : ∀ p : Fin d × Fin 2, Θ (MvPowerSeries.X p) = u p :=
    fun p => boundedBoxEvalAlgHom_X hNpos u hu_nilp p
  have hΘ_block : ∀ (j : Fin d) (g : MvPowerSeries (Fin 2) K),
      Θ (blockEmbedRaw K j g) = η j g := fun j g =>
    boundedBoxEvalAlgHom_blockEmbedRaw hNpos u hu_nilp j (η j) (fun _ => rfl) (fun h hh => by
      have hker : Ideal.map (Ideal.Quotient.mk (Ideal.span {localRel K (isNode j)}))
          ((RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin 2) (R := K))) ^ N) ≤
          (localMax K (isNode j)) ^ N := by
        rw [Ideal.map_pow]; refine ideal_pow_mono ?_ N
        rw [Ideal.map_le_iff_le_comap]; exact fun _ hx => hx
      have hz : Ideal.Quotient.mk ((localMax K (isNode j)) ^ N)
          (Ideal.Quotient.mk _ h) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hker (Ideal.mem_map_of_mem _ hh))
      dsimp [η]; rw [hz, map_zero, map_zero]) g
  obtain ⟨ΘS, hΘS_mk⟩ :
      ∃ f : NodeProductRing K isNode →ₐ[K]
          (PiTensorProduct K (fun _ : Fin d => B) ⧸ blockPowIdealT K B 𝔪 N),
        ∀ g : MvPowerSeries (Fin d × Fin 2) K,
          f (Ideal.Quotient.mk (prodIdeal K isNode) g) = Θ g :=
    ⟨Ideal.Quotient.liftₐ (prodIdeal K isNode) Θ (fun f hf => by
      refine Submodule.span_induction ?_ (map_zero Θ)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hf
      rintro _ ⟨j, rfl⟩
      unfold relGen
      cases h : isNode j
      · rw [if_neg Bool.false_ne_true, hΘ_X]
        have := hu_rel j
        rw [h, if_neg Bool.false_ne_true] at this
        exact this
      · rw [if_pos rfl, map_mul, hΘ_X, hΘ_X]
        have := hu_rel j
        rw [h, if_pos rfl] at this
        exact this), fun _ => rfl⟩
  have hΘS_κ : ∀ (j : Fin d) (y : LocalModel K (isNode j)),
      ΘS (blockEmbed K isNode j y) = ιJ j ((ψBar j).symm (Ideal.Quotient.mk _ y)) := fun j y => by
    rcases Ideal.Quotient.mk_surjective y with ⟨g, rfl⟩
    have h1 : blockEmbed K isNode j (Ideal.Quotient.mk _ g) =
        Ideal.Quotient.mk (prodIdeal K isNode) (blockEmbedRaw K j g) := rfl
    rw [h1, hΘS_mk, hΘ_block j g]
    rfl
  have hLN_ker : blockPowIdealS K isNode N ≤ RingHom.ker ΘS.toRingHom := iSup_le fun j => by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    change ΘS (blockEmbed K isNode j y) = 0
    rw [hΘS_κ j y, Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero, map_zero]
  obtain ⟨ΘBar, hΘBar_mk⟩ :
      ∃ f : (NodeProductRing K isNode ⧸ blockPowIdealS K isNode N) →ₐ[K]
          (PiTensorProduct K (fun _ : Fin d => B) ⧸ blockPowIdealT K B 𝔪 N),
        ∀ s : NodeProductRing K isNode,
          f (Ideal.Quotient.mk (blockPowIdealS K isNode N) s) = ΘS s :=
    ⟨Ideal.Quotient.liftₐ (blockPowIdealS K isNode N) ΘS (fun s hs => hLN_ker hs), fun _ => rfl⟩
  refine ⟨ΘBar, ?_, ?_, ?_⟩
  · intro j b
    rw [hΘBar_mk, hΘS_κ, ← hψBar_mk, AlgEquiv.symm_apply_apply, hιJ_mk]
  · intro j b
    rcases Ideal.Quotient.mk_surjective ((ψBar j).symm (Ideal.Quotient.mk _
      (Ideal.Quotient.mk (Ideal.span {localRel K (isNode j)}) (MvPowerSeries.X b)))) with ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · rw [hΘBar_mk, hΘS_mk, hΘ_X]
      change ιJ j ((ψBar j).symm (Ideal.Quotient.mk _
        (Ideal.Quotient.mk (Ideal.span {localRel K (isNode j)}) (MvPowerSeries.X b)))) = _
      rw [← ha, hιJ_mk]
    · have ha' : Ideal.Quotient.mk ((localMax K (isNode j)) ^ N) (ψ j a) =
          Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPowerSeries.X b)) := by
        rw [← hψBar_mk, ha, AlgEquiv.apply_symm_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, ha', sub_self])
  · intro f
    rw [hΘBar_mk, hΘS_mk]
    have hXeq : ∀ p : Fin d × Fin 2,
        ΘBar (Ideal.Quotient.mk (blockPowIdealS K isNode N)
          (Ideal.Quotient.mk (prodIdeal K isNode) (MvPowerSeries.X p))) = u p := fun p => by
      rw [hΘBar_mk, hΘS_mk, hΘ_X]
    simp only [hXeq]
    rfl

lemma blockPowQuot_bijective
    {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {d : ℕ} (isNode : Fin d → Bool)
    (𝔪 : Fin d → Ideal B)
    (ψ : ∀ j : Fin d, B →ₐ[K] LocalModel K (isNode j))
    (hψ_ker : ∀ (j : Fin d) (k : ℕ),
      RingHom.ker (((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ k)).comp (ψ j)).toRingHom) =
        (𝔪 j) ^ k)
    (hψ_surj : ∀ (j : Fin d) (k : ℕ),
      Function.Surjective ((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ k)).comp (ψ j)))
    {N : ℕ} (hNpos : 1 ≤ N) :
    ∃ ΨJ : (PiTensorProduct K (fun _ : Fin d => B) ⧸ blockPowIdealT K B 𝔪 N) →ₐ[K]
        (NodeProductRing K isNode ⧸ blockPowIdealS K isNode N),
      (∀ t, ΨJ (Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N) t) =
        Ideal.Quotient.mk (blockPowIdealS K isNode N) (factorPsiMap isNode ψ t)) ∧
      Function.Bijective ΨJ := by
  classical
  rcases blockPowQuot_exists_fwd isNode 𝔪 ψ hψ_ker N with ⟨ΨJ, hΨJ_mk⟩
  rcases blockPowQuot_exists_bwd isNode 𝔪 ψ hψ_ker hψ_surj hNpos with
    ⟨ΘBar, hΘBar_ψ, hΘBar_X, hΘBar_f⟩
  have hleft : ∀ x, ΘBar (ΨJ x) = x := fun x => by
    rcases Ideal.Quotient.mk_surjective x with ⟨t, rfl⟩
    refine PiTensorProduct.induction_on t (fun r v => ?_) (fun t₁ t₂ h₁ h₂ => by
      rw [map_add, map_add, map_add, h₁, h₂])
    rw [Algebra.smul_def, map_mul, map_mul, map_mul]
    have hcomm : ΘBar (ΨJ (Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N)
        (algebraMap K (PiTensorProduct K (fun _ : Fin d => B)) r))) =
        Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N)
          (algebraMap K (PiTensorProduct K (fun _ : Fin d => B)) r) := by
      change ΘBar (ΨJ (Ideal.Quotient.mkₐ K (blockPowIdealT K B 𝔪 N)
        (algebraMap K (PiTensorProduct K (fun _ : Fin d => B)) r))) =
        Ideal.Quotient.mkₐ K (blockPowIdealT K B 𝔪 N)
          (algebraMap K (PiTensorProduct K (fun _ : Fin d => B)) r)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    rw [hcomm]
    congr 1
    rw [tprod_eq_prod_factorAlgHom, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hΨJ_mk, factorPsiMap_factorAlgHom, hΘBar_ψ]
  have hright : ∀ y, ΨJ (ΘBar y) = y := fun y => by
    rcases Ideal.Quotient.mk_surjective y with ⟨s, rfl⟩
    rcases Ideal.Quotient.mk_surjective s with ⟨f, rfl⟩
    have hΨJ_X : ∀ p : Fin d × Fin 2,
        ΨJ (ΘBar (Ideal.Quotient.mk (blockPowIdealS K isNode N)
          (Ideal.Quotient.mk (prodIdeal K isNode) (MvPowerSeries.X p)))) =
        Ideal.Quotient.mk (blockPowIdealS K isNode N)
          (Ideal.Quotient.mk (prodIdeal K isNode) (MvPowerSeries.X p)) := fun ⟨j, b⟩ => by
      rcases hΘBar_X j b with ⟨a, ha_eq, ha_sub⟩
      rw [ha_eq, hΨJ_mk, factorPsiMap_factorAlgHom, ← sub_eq_zero, ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
      have hκX : blockEmbed K isNode j (Ideal.Quotient.mk _ (MvPowerSeries.X b)) =
          Ideal.Quotient.mk (prodIdeal K isNode) (MvPowerSeries.X (j, b)) := by
        change Ideal.Quotient.mk _ (blockEmbedRaw K j (MvPowerSeries.X b)) = _
        rw [blockEmbedRaw_X]
      rw [← hκX, ← map_sub]
      exact le_iSup (fun i : Fin d =>
        Ideal.map (blockEmbed K isNode i).toRingHom ((localMax K (isNode i)) ^ N)) j
        (Ideal.mem_map_of_mem _ ha_sub)
    let fTrunc : MvPowerSeries (Fin d × Fin 2) K :=
      ∑ m ∈ boundedBox d N, (MvPowerSeries.coeff m f) • MvPowerSeries.monomial m (1 : K)
    have hΨΘ : ΨJ (ΘBar (Ideal.Quotient.mk (blockPowIdealS K isNode N)
        (Ideal.Quotient.mk (prodIdeal K isNode) f))) =
        Ideal.Quotient.mk (blockPowIdealS K isNode N)
          (Ideal.Quotient.mk (prodIdeal K isNode) fTrunc) := by
      rw [hΘBar_f f]
      change _ = Ideal.Quotient.mkₐ K (blockPowIdealS K isNode N)
        (Ideal.Quotient.mkₐ K (prodIdeal K isNode) fTrunc)
      simp only [fTrunc, map_sum, map_smul, map_prod, map_pow, hΨJ_X]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      rw [monomial_eq_prod_X_pow, map_prod, map_prod]
      refine Finset.prod_congr rfl fun p _ => by rw [map_pow, map_pow]; rfl
    rw [hΨΘ, ← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact trunc_sub_mem_blockPowIdeal isNode f
  exact ⟨ΨJ, hΨJ_mk, fun x₁ x₂ h => by rw [← hleft x₁, ← hleft x₂, h], fun y => ⟨ΘBar y, hright y⟩⟩

lemma blockPowQuot_map_max
    {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {d : ℕ} (isNode : Fin d → Bool)
    (𝔪 : Fin d → Ideal B)
    (M : Ideal (PiTensorProduct K (fun _ : Fin d => B)))
    (hM_eq : M = ⨆ j : Fin d, Ideal.map (factorAlgHom K B j).toRingHom (𝔪 j))
    (ψ : ∀ j : Fin d, B →ₐ[K] LocalModel K (isNode j))
    (hψ_ker : ∀ (j : Fin d) (k : ℕ),
      RingHom.ker (((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ k)).comp (ψ j)).toRingHom) =
        (𝔪 j) ^ k)
    (hψ_surj : ∀ (j : Fin d) (k : ℕ),
      Function.Surjective ((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ k)).comp (ψ j)))
    {N : ℕ} (hNpos : 1 ≤ N)
    (ΨJ : (PiTensorProduct K (fun _ : Fin d => B) ⧸ blockPowIdealT K B 𝔪 N) →ₐ[K]
        (NodeProductRing K isNode ⧸ blockPowIdealS K isNode N))
    (hΨJ_mk : ∀ t, ΨJ (Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N) t) =
      Ideal.Quotient.mk (blockPowIdealS K isNode N) (factorPsiMap isNode ψ t))
    (hΨ_M : Ideal.map (factorPsiMap isNode ψ).toRingHom M ≤ nodeProductMax K isNode) :
    Ideal.map ΨJ.toRingHom (Ideal.map (Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N)) M) =
      Ideal.map (Ideal.Quotient.mk (blockPowIdealS K isNode N)) (nodeProductMax K isNode) := by
  classical
  apply le_antisymm
  · rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro t ht
    change ΨJ (Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N) t) ∈
      Ideal.map (Ideal.Quotient.mk (blockPowIdealS K isNode N)) (nodeProductMax K isNode)
    rw [hΨJ_mk]
    exact Ideal.mem_map_of_mem _ (hΨ_M (Ideal.mem_map_of_mem _ ht))
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rcases Ideal.Quotient.mk_surjective s with ⟨f, rfl⟩
    have hf0 : MvPowerSeries.constantCoeff f = 0 := hs
    have hcov1 : ∀ m : (Fin d × Fin 2) →₀ ℕ, MvPowerSeries.coeff m f ≠ 0 →
        ∃ e ∈ (Finset.univ.image (fun p : Fin d × Fin 2 => Finsupp.single p 1)), e ≤ m := by
      intro m hm
      have hmne : m ≠ 0 := fun h0 => hm (by rw [h0]; exact hf0)
      have hex : ∃ p : Fin d × Fin 2, 0 < m p := by
        by_contra hall; push Not at hall
        exact hmne (Finsupp.ext fun p => Nat.eq_zero_of_le_zero (hall p))
      rcases hex with ⟨p, hp⟩
      refine ⟨Finsupp.single p 1, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, ?_⟩
      intro q; by_cases hqp : q = p
      · subst hqp; simp; omega
      · simp [hqp]
    have hspan1 := mem_span_monomials_of_support_covered
      (E := Finset.univ.image (fun p : Fin d × Fin 2 => Finsupp.single p 1)) f hcov1
    have hX_mem : ∀ p : Fin d × Fin 2,
        Ideal.Quotient.mk (blockPowIdealS K isNode N)
          (Ideal.Quotient.mk (prodIdeal K isNode) (MvPowerSeries.X p)) ∈
          Ideal.map ΨJ.toRingHom
            (Ideal.map (Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N)) M) := fun ⟨j, b⟩ => by
      rcases hψ_surj j N (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPowerSeries.X b)))
        with ⟨a, ha⟩
      have ha' : Ideal.Quotient.mk ((localMax K (isNode j)) ^ N) (ψ j a) =
          Ideal.Quotient.mk ((localMax K (isNode j)) ^ N)
            (Ideal.Quotient.mk (Ideal.span {localRel K (isNode j)}) (MvPowerSeries.X b)) := ha
      have hsub : ψ j a - Ideal.Quotient.mk _ (MvPowerSeries.X b) ∈
          (localMax K (isNode j)) ^ N :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, ha', sub_self])
      have ha_mem : a ∈ 𝔪 j := by
        have hψa : ψ j a ∈ localMax K (isNode j) := by
          have hXloc : Ideal.Quotient.mk (Ideal.span {localRel K (isNode j)})
              (MvPowerSeries.X b : MvPowerSeries (Fin 2) K) ∈ localMax K (isNode j) := by
            change MvPowerSeries.constantCoeff (MvPowerSeries.X b) = 0
            exact MvPowerSeries.constantCoeff_X b
          have h1 : ψ j a - Ideal.Quotient.mk _ (MvPowerSeries.X b) ∈ localMax K (isNode j) :=
            (pow_one (localMax K (isNode j))) ▸
              ideal_pow_le_of_le (localMax K (isNode j)) hNpos hsub
          simpa using (localMax K (isNode j)).add_mem h1 hXloc
        have h1 := hψ_ker j 1
        have : a ∈ (𝔪 j) ^ 1 := by
          rw [← h1, RingHom.mem_ker]
          change Ideal.Quotient.mk ((localMax K (isNode j)) ^ 1) (ψ j a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact (pow_one (localMax K (isNode j))).symm ▸ hψa
        rwa [pow_one] at this
      have hιa_M : factorAlgHom K B j a ∈ M := by
        rw [hM_eq]
        exact le_iSup (fun i : Fin d => Ideal.map (factorAlgHom K B i).toRingHom (𝔪 i)) j
          (Ideal.mem_map_of_mem _ ha_mem)
      have heq : ΨJ (Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N) (factorAlgHom K B j a)) =
          Ideal.Quotient.mk (blockPowIdealS K isNode N)
            (Ideal.Quotient.mk (prodIdeal K isNode) (MvPowerSeries.X (j, b))) := by
        rw [hΨJ_mk, factorPsiMap_factorAlgHom, ← sub_eq_zero, ← map_sub,
            Ideal.Quotient.eq_zero_iff_mem]
        have hκX : blockEmbed K isNode j (Ideal.Quotient.mk _ (MvPowerSeries.X b)) =
            Ideal.Quotient.mk (prodIdeal K isNode) (MvPowerSeries.X (j, b)) := by
          change Ideal.Quotient.mk _ (blockEmbedRaw K j (MvPowerSeries.X b)) = _
          rw [blockEmbedRaw_X]
        rw [← hκX, ← map_sub]
        exact le_iSup (fun i : Fin d =>
          Ideal.map (blockEmbed K isNode i).toRingHom ((localMax K (isNode i)) ^ N)) j
          (Ideal.mem_map_of_mem _ hsub)
      rw [← heq]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hιa_M)
    have hlift : Ideal.map ((Ideal.Quotient.mk (blockPowIdealS K isNode N)).comp
        (Ideal.Quotient.mk (prodIdeal K isNode)))
        (Ideal.span ((fun e => MvPowerSeries.monomial e (1 : K)) ''
          (Finset.univ.image (fun p : Fin d × Fin 2 => Finsupp.single p 1) : Set _))) ≤
        Ideal.map ΨJ.toRingHom
          (Ideal.map (Ideal.Quotient.mk (blockPowIdealT K B 𝔪 N)) M) := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨_, hp, rfl⟩, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨p, _, rfl⟩
      dsimp only
      rw [← mvPowerSeries_X_eq_monomial']
      exact hX_mem p
    exact hlift (Ideal.mem_map_of_mem _ hspan1)

lemma quotMap_bijective_of_quot_bijective
    {K T S : Type*} [Field K] [CommRing T] [CommRing S] [Algebra K T] [Algebra K S]
    (Ψ : T →ₐ[K] S)
    (M JN : Ideal T) (maxS LN : Ideal S) (N : ℕ)
    (hJN : JN ≤ M ^ N) (hLN : LN ≤ maxS ^ N)
    (hΨ_pow : Ideal.map Ψ.toRingHom (M ^ N) ≤ maxS ^ N)
    (ΨJ : (T ⧸ JN) →ₐ[K] (S ⧸ LN))
    (hΨJ_mk : ∀ t, ΨJ (Ideal.Quotient.mk JN t) = Ideal.Quotient.mk LN (Ψ t))
    (hΨJ_bij : Function.Bijective ΨJ)
    (hΨJ_map : Ideal.map ΨJ.toRingHom (Ideal.map (Ideal.Quotient.mk JN) M) =
      Ideal.map (Ideal.Quotient.mk LN) maxS) :
    Function.Bijective (Ideal.Quotient.liftₐ (M ^ N)
      ((Ideal.Quotient.mkₐ K (maxS ^ N)).comp Ψ)
      (fun t ht => by
        change Ideal.Quotient.mk (maxS ^ N) (Ψ t) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact hΨ_pow (Ideal.mem_map_of_mem _ ht))) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    rcases Ideal.Quotient.mk_surjective q with ⟨t, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hΨt : Ψ t ∈ maxS ^ N := Ideal.Quotient.eq_zero_iff_mem.mp hq
    have hfx : ΨJ (Ideal.Quotient.mk JN t) ∈ Ideal.map ΨJ.toRingHom
        ((Ideal.map (Ideal.Quotient.mk JN) M) ^ N) := by
      rw [Ideal.map_pow, hΨJ_map, ← Ideal.map_pow, hΨJ_mk]
      exact Ideal.mem_map_of_mem _ hΨt
    rw [Ideal.mem_map_iff_of_surjective ΨJ.toRingHom hΨJ_bij.2] at hfx
    rcases hfx with ⟨x, hx, hxt⟩
    have hxeq : x = Ideal.Quotient.mk JN t := hΨJ_bij.1 hxt
    rw [hxeq, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      at hx
    rcases hx with ⟨t', ht', htt'⟩
    have hsub : t - t' ∈ JN :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, htt', sub_self])
    have : t = t' + (t - t') := by ring
    rw [this]
    exact (M ^ N).add_mem ht' (hJN hsub)
  · intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨s, rfl⟩
    rcases hΨJ_bij.2 (Ideal.Quotient.mk LN s) with ⟨x, hx⟩
    rcases Ideal.Quotient.mk_surjective x with ⟨t, rfl⟩
    refine ⟨Ideal.Quotient.mk (M ^ N) t, ?_⟩
    change Ideal.Quotient.mk (maxS ^ N) (Ψ t) = Ideal.Quotient.mk (maxS ^ N) s
    have hsub : Ψ t - s ∈ LN :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, ← hΨJ_mk, hx, sub_self])
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hLN hsub

lemma quotMap_bijective_of_factor_isos
    {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {d : ℕ} (isNode : Fin d → Bool)
    (𝔪 : Fin d → Ideal B)
    (M : Ideal (PiTensorProduct K (fun _ : Fin d => B)))
    (hM_eq : M = ⨆ j : Fin d, Ideal.map (factorAlgHom K B j).toRingHom (𝔪 j))
    (ψ : ∀ j : Fin d, B →ₐ[K] LocalModel K (isNode j))
    (hψ_ker : ∀ (j : Fin d) (k : ℕ),
      RingHom.ker (((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ k)).comp (ψ j)).toRingHom) =
        (𝔪 j) ^ k)
    (hψ_surj : ∀ (j : Fin d) (k : ℕ),
      Function.Surjective ((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ k)).comp (ψ j)))
    (N : ℕ) :
    ∃ hpow : Ideal.map (factorPsiMap isNode ψ).toRingHom (M ^ N) ≤
        (nodeProductMax K isNode) ^ N,
      Function.Bijective (Ideal.Quotient.liftₐ (M ^ N)
        ((Ideal.Quotient.mkₐ K ((nodeProductMax K isNode) ^ N)).comp (factorPsiMap isNode ψ))
        (fun t ht => by
          change Ideal.Quotient.mk ((nodeProductMax K isNode) ^ N) (factorPsiMap isNode ψ t) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact hpow (Ideal.mem_map_of_mem _ ht))) := by
  have hΨ_M : Ideal.map (factorPsiMap isNode ψ).toRingHom M ≤ nodeProductMax K isNode := by
    rw [hM_eq, Ideal.map_le_iff_le_comap]
    refine iSup_le fun j => ?_
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change factorPsiMap isNode ψ (factorAlgHom K B j b) ∈ nodeProductMax K isNode
    rw [factorPsiMap_factorAlgHom]
    have h1 : ψ j b ∈ (localMax K (isNode j)) ^ 1 := by
      have hb' : b ∈ (𝔪 j) ^ 1 := by rwa [pow_one]
      rw [← hψ_ker j 1] at hb'
      exact Ideal.Quotient.eq_zero_iff_mem.mp hb'
    exact blockEmbed_mem_nodeProductMax isNode j (ψ j b)
      ((pow_one (localMax K (isNode j))) ▸ h1)
  have hΨ_pow : Ideal.map (factorPsiMap isNode ψ).toRingHom (M ^ N) ≤
      (nodeProductMax K isNode) ^ N := by
    rw [Ideal.map_pow]; exact ideal_pow_mono hΨ_M N
  refine ⟨hΨ_pow, ?_⟩
  by_cases hN0 : N = 0
  · subst hN0
    have hT0 : ∀ x y : PiTensorProduct K (fun _ : Fin d => B) ⧸ M ^ 0, x = y := fun x y => by
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    have hS0 : ∀ x y : NodeProductRing K isNode ⧸ (nodeProductMax K isNode) ^ 0, x = y :=
      fun x y => by
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
    exact ⟨fun _ _ _ => hT0 _ _, fun y => ⟨0, hS0 _ _⟩⟩
  · have hNpos : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hJN_le : blockPowIdealT K B 𝔪 N ≤ M ^ N := iSup_le fun j => by
      rw [Ideal.map_pow]; refine ideal_pow_mono ?_ N
      rw [hM_eq]; exact le_iSup (fun i : Fin d => Ideal.map (factorAlgHom K B i).toRingHom (𝔪 i)) j
    have hLN_le : blockPowIdealS K isNode N ≤ (nodeProductMax K isNode) ^ N := iSup_le fun j => by
      rw [Ideal.map_pow]; refine ideal_pow_mono ?_ N
      rw [Ideal.map_le_iff_le_comap]
      exact fun y hy => blockEmbed_mem_nodeProductMax isNode j y hy
    rcases blockPowQuot_bijective isNode 𝔪 ψ hψ_ker hψ_surj hNpos with ⟨ΨJ, hΨJ_mk, hΨJ_bij⟩
    have hΨJ_map_max :=
      blockPowQuot_map_max isNode 𝔪 M hM_eq ψ hψ_ker hψ_surj hNpos ΨJ hΨJ_mk hΨ_M
    exact quotMap_bijective_of_quot_bijective (factorPsiMap isNode ψ) M (blockPowIdealT K B 𝔪 N)
      (nodeProductMax K isNode) (blockPowIdealS K isNode N) N hJN_le hLN_le hΨ_pow ΨJ hΨJ_mk
      hΨJ_bij hΨJ_map_max

/-- Key local completion identification: for every maximal ideal `M` of `T_K = B^{\otimes_K d}`,
`AdicCompletion M T_K` is ring-isomorphic to `NodeProductRing K isNode`. -/
lemma exists_adicCompletion_iso_nodeProductRing
    {K B : Type*} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B]
    (hB : ∀ 𝔪 : Ideal B, 𝔪.IsMaximal →
      Nonempty (AdicCompletion 𝔪 B ≃ₐ[K] SmoothPointRing K) ∨
      Nonempty (AdicCompletion 𝔪 B ≃ₐ[K] NodePointRing K))
    {d : ℕ} (M : Ideal (PiTensorProduct K (fun _ : Fin d => B))) [hM : M.IsMaximal] :
    ∃ isNode : Fin d → Bool,
      Nonempty (AdicCompletion M (PiTensorProduct K (fun _ : Fin d => B)) ≃+*
        NodeProductRing K isNode) := by
  classical
  let T := PiTensorProduct K (fun _ : Fin d => B)
  have : Algebra.FiniteType K T := finiteType_piTensorProduct K B d
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing K T
  rcases exists_algHom_ker_eq (K := K) M with ⟨χ, hχ⟩
  let ι : Fin d → B →ₐ[K] T := fun j => factorAlgHom K B j
  let χj : Fin d → B →ₐ[K] K := fun j => χ.comp (ι j)
  let 𝔪 : Fin d → Ideal B := fun j => RingHom.ker (χj j).toRingHom
  have h𝔪_max : ∀ j : Fin d, (𝔪 j).IsMaximal := fun j => by
    have hsurj : Function.Surjective (χj j) := fun c => ⟨algebraMap K B c, by simp⟩
    exact RingHom.ker_isMaximal_of_surjective (χj j).toRingHom hsurj
  have hM_eq : M = ⨆ j : Fin d, Ideal.map (ι j).toRingHom (𝔪 j) := by
    rw [← hχ]; exact maximal_eq_iSup_map χ
  have hloc : ∀ j : Fin d, ∃ (b : Bool),
      Nonempty (AdicCompletion (𝔪 j) B ≃ₐ[K] LocalModel K b) := fun j => by
    rcases hB (𝔪 j) (h𝔪_max j) with h1 | h2
    · rcases h1 with ⟨e⟩
      exact ⟨false, ⟨e.trans (smoothPointRingEquivLocalModelFalse K)⟩⟩
    · rcases h2 with ⟨e⟩
      exact ⟨true, ⟨e⟩⟩
  choose isNode hφ_ne using hloc
  let φ : ∀ j : Fin d, AdicCompletion (𝔪 j) B ≃ₐ[K] LocalModel K (isNode j) :=
    fun j => Classical.choice (hφ_ne j)
  let ψ : ∀ j : Fin d, B →ₐ[K] LocalModel K (isNode j) :=
    fun j => (φ j).toAlgHom.comp (adicOfAlgHom (𝔪 j))
  have hφ_max : ∀ j : Fin d,
      Ideal.map (φ j).toRingHom (RingHom.ker (adicEvalRingHom (𝔪 j) 1)) =
        localMax K (isNode j) := fun j => by
    have := h𝔪_max j
    let : IsLocalRing (AdicCompletion (𝔪 j) B) := isLocalRing_adicCompletion (𝔪 j)
    let : IsLocalRing (LocalModel K (isNode j)) := isLocalRing_localModel K (isNode j)
    have h1 := algEquiv_map_maximalIdeal (φ j)
    rw [maximalIdeal_adicCompletion (𝔪 j), maximalIdeal_localModel K (isNode j)] at h1
    exact h1
  have hφ_pow : ∀ (j : Fin d) (N : ℕ),
      Ideal.map (φ j).toRingHom (RingHom.ker (adicEvalRingHom (𝔪 j) N)) =
        (localMax K (isNode j)) ^ N := fun j N => by
    have := h𝔪_max j
    rw [ker_adicEvalRingHom_eq_pow (𝔪 j) N, Ideal.map_pow, hφ_max j]
  have hψ_ker : ∀ (j : Fin d) (N : ℕ),
      RingHom.ker (((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ N)).comp (ψ j)).toRingHom) =
        (𝔪 j) ^ N := fun j N => by
    ext b
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk ((localMax K (isNode j)) ^ N) (ψ j b) = 0 ↔ b ∈ (𝔪 j) ^ N
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hφ_pow j N,
        Ideal.mem_map_iff_of_surjective (φ j).toRingHom (φ j).surjective]
    constructor
    · rintro ⟨xhat, hxhat, hfx⟩
      have heq : xhat = adicOfRingHom' (𝔪 j) b := (φ j).injective hfx
      subst heq
      have h0 : adicEvalRingHom (𝔪 j) N (adicOfRingHom' (𝔪 j) b) = 0 := hxhat
      rw [adicEvalRingHom_of, Ideal.Quotient.eq_zero_iff_mem] at h0
      exact h0
    · intro hb
      refine ⟨adicOfRingHom' (𝔪 j) b, ?_, rfl⟩
      change adicEvalRingHom (𝔪 j) N (adicOfRingHom' (𝔪 j) b) = 0
      rw [adicEvalRingHom_of, Ideal.Quotient.eq_zero_iff_mem]
      exact hb
  have hψ_surj : ∀ (j : Fin d) (N : ℕ),
      Function.Surjective ((Ideal.Quotient.mkₐ K ((localMax K (isNode j)) ^ N)).comp (ψ j)) :=
    fun j N q => by
      rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
      let xhat := (φ j).symm y
      rcases Ideal.Quotient.mk_surjective (adicEvalRingHom (𝔪 j) N xhat) with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      change Ideal.Quotient.mk _ (ψ j b) = Ideal.Quotient.mk _ y
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← hφ_pow j N,
          Ideal.mem_map_iff_of_surjective (φ j).toRingHom (φ j).surjective]
      refine ⟨adicOfRingHom' (𝔪 j) b - xhat, ?_, by simp [ψ, xhat, adicOfAlgHom]⟩
      change adicEvalRingHom (𝔪 j) N (adicOfRingHom' (𝔪 j) b - xhat) = 0
      rw [map_sub, adicEvalRingHom_of, hb, sub_self]
  have hall := fun N => quotMap_bijective_of_factor_isos isNode 𝔪 M hM_eq ψ hψ_ker hψ_surj N
  exact ⟨isNode, adicCompletion_iso_nodeProductRing_of_quot_bij isNode M (factorPsiMap isNode ψ)
    (fun N => (hall N).1) (fun N => (hall N).2)⟩

/-! ### Section 5: Base-Change Retraction & Main Theorem -/

/-- `PiTensorProduct.reindex` upgraded to a `k`-algebra automorphism. -/
noncomputable def reindexAlgEquiv (k A : Type*) [Field k] [CommRing A] [Algebra k A] {d : ℕ}
    (σ : Equiv.Perm (Fin d)) :
    TensorPower k A d ≃ₐ[k] TensorPower k A d :=
  AlgEquiv.ofLinearEquiv (PiTensorProduct.reindex k (fun _ : Fin d => A) σ)
    (PiTensorProduct.reindex_tprod σ (1 : Fin d → A))
    (fun u v => by
      refine PiTensorProduct.induction_on u (fun r₁ f => ?_) (fun u₁ u₂ hu₁ hu₂ => ?_)
      · refine PiTensorProduct.induction_on v (fun r₂ g => ?_) (fun v₁ v₂ hv₁ hv₂ => ?_)
        · rw [smul_mul_assoc, map_smul, mul_smul_comm, map_smul, PiTensorProduct.tprod_mul_tprod,
              PiTensorProduct.reindex_tprod, map_smul, map_smul,
              PiTensorProduct.reindex_tprod, PiTensorProduct.reindex_tprod,
              smul_mul_assoc, mul_smul_comm, PiTensorProduct.tprod_mul_tprod]
          rfl
        · rw [mul_add, map_add, hv₁, hv₂, map_add, mul_add]
      · rw [add_mul, map_add, hu₁, hu₂, map_add, add_mul])

lemma isSeminormal_symPowerRing_of_isSeminormal_tensorPower
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] (d : ℕ)
    (hT : IsSeminormal (TensorPower k A d)) :
    IsSeminormal (symPowerRing k A d) := by
  have : IsReduced (TensorPower k A d) := hT.1
  let φ : Equiv.Perm (Fin d) → TensorPower k A d →+* TensorPower k A d :=
    fun σ => (reindexAlgEquiv k A σ).toRingHom
  let ψ : Equiv.Perm (Fin d) → TensorPower k A d →+* TensorPower k A d :=
    fun _ => RingHom.id _
  exact isSeminormal_equalizer hT (fun _ => TensorPower k A d) φ ψ
    (symPowerRing k A d).val.toRingHom Subtype.val_injective (fun x => by
      constructor
      · rintro ⟨⟨y, hy⟩, rfl⟩ σ; exact hy σ
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩)

lemma isSeminormal_symPowerRing_of_baseChange
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] (d : ℕ)
    (K : Type*) [Field K] [Algebra k K]
    (hSK : IsSeminormal (symPowerRing K (TensorProduct k K A) d)) :
    IsSeminormal (symPowerRing k A d) := by
  let B := TensorProduct k K A
  let Tk := TensorPower k A d
  let TK := TensorPower K B d
  let inB : A →ₐ[k] B := Algebra.TensorProduct.includeRight
  let α : Tk →ₐ[k] TK :=
    piTensorAlgHom (fun j => ((factorAlgHom K B j).restrictScalars k).comp inB)
  have hα_tprod : ∀ v : Fin d → A, α (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod K (fun j => (1 : K) ⊗ₜ[k] v j) := fun v => by
    rw [piTensorAlgHom_tprod, tprod_eq_prod_factorAlgHom]; rfl
  have hα_eqv : ∀ (σ : Equiv.Perm (Fin d)) (t : Tk),
      PiTensorProduct.reindex K (fun _ : Fin d => B) σ (α t) =
        α (PiTensorProduct.reindex k (fun _ : Fin d => A) σ t) := fun σ t => by
    refine PiTensorProduct.induction_on t (fun r v => ?_) (fun t₁ t₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂])
    rw [map_smul α r, map_smul (PiTensorProduct.reindex k (fun _ : Fin d => A) σ) r,
        map_smul α r, ← algebraMap_smul K r, map_smul, algebraMap_smul,
        PiTensorProduct.reindex_tprod, hα_tprod, hα_tprod, PiTensorProduct.reindex_tprod]
  let β : ∀ j : Fin d, B →ₐ[K] TensorProduct k K Tk := fun j =>
    Algebra.TensorProduct.map (AlgHom.id K K) (factorAlgHom k A j)
  let Φbc : TK →ₐ[K] TensorProduct k K Tk := piTensorAlgHom β
  have hΦbc_α : ∀ t : Tk, Φbc (α t) = (1 : K) ⊗ₜ[k] t := fun t => by
    refine PiTensorProduct.induction_on t (fun r v => ?_) (fun t₁ t₂ h₁ h₂ => by
      simp only [map_add, TensorProduct.tmul_add, h₁, h₂])
    rw [map_smul, hα_tprod]
    have hsm : Φbc (r • PiTensorProduct.tprod K (fun j => (1 : K) ⊗ₜ[k] v j)) =
        r • Φbc (PiTensorProduct.tprod K (fun j => (1 : K) ⊗ₜ[k] v j)) :=
      map_smul (Φbc.restrictScalars k) r _
    rw [hsm, TensorProduct.tmul_smul]; congr 1
    rw [piTensorAlgHom_tprod, tprod_eq_prod_factorAlgHom]
    have hprod : ∀ s : Finset (Fin d),
        ∏ j ∈ s, ((1 : K) ⊗ₜ[k] factorAlgHom k A j (v j) : TensorProduct k K Tk) =
        (1 : K) ⊗ₜ[k] (∏ j ∈ s, factorAlgHom k A j (v j)) := fun s => by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert j s hjs ih =>
        rw [Finset.prod_insert hjs, Finset.prod_insert hjs, ih, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul]
    exact hprod Finset.univ
  have hΦbc_eqv : ∀ (σ : Equiv.Perm (Fin d)) (y : TK),
      Φbc (PiTensorProduct.reindex K (fun _ : Fin d => B) σ y) =
        (TensorProduct.map (LinearMap.id : K →ₗ[k] K)
          (PiTensorProduct.reindex k (fun _ : Fin d => A) σ).toLinearMap) (Φbc y) := fun σ y => by
    let act : TensorProduct k K Tk →ₐ[K] TensorProduct k K Tk :=
      Algebra.TensorProduct.map (AlgHom.id K K) (reindexAlgEquiv k A σ).toAlgHom
    change Φbc (PiTensorProduct.reindex K (fun _ : Fin d => B) σ y) = act (Φbc y)
    refine PiTensorProduct.induction_on y (fun c w => ?_) (fun y₁ y₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂])
    rw [map_smul, map_smul, map_smul, map_smul, PiTensorProduct.reindex_tprod]; congr 1
    rw [piTensorAlgHom_tprod, piTensorAlgHom_tprod, map_prod]
    have hact_β : ∀ j : Fin d, act (β j (w j)) = β (σ j) (w j) := fun j => by
      refine TensorProduct.induction_on (w j) (by simp) (fun c₀ a₀ => ?_) (fun x₁ x₂ h₁ h₂ => by
        simp only [map_add, h₁, h₂])
      change (c₀ ⊗ₜ[k] PiTensorProduct.reindex k (fun _ : Fin d => A) σ
        (factorAlgHom k A j a₀)) = c₀ ⊗ₜ[k] factorAlgHom k A (σ j) a₀
      congr 1
      change PiTensorProduct.reindex k (fun _ : Fin d => A) σ
        (PiTensorProduct.tprod k (Function.update 1 j a₀)) =
        PiTensorProduct.tprod k (Function.update 1 (σ j) a₀)
      rw [PiTensorProduct.reindex_tprod]
      congr 1; ext i
      by_cases hi : i = σ j
      · subst hi; simp
      · have hne : σ.symm i ≠ j := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
        simp [hi, hne]
    simp_rw [hact_β]
    exact (Equiv.prod_comp σ (fun i => β i (w (σ.symm i)))).symm.trans
      (Finset.prod_congr rfl fun j _ => by simp)
  have hinj : Function.Injective (Algebra.linearMap k K) := (algebraMap k K).injective
  rcases LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K)
    (LinearMap.ker_eq_bot.mpr hinj) with ⟨π, hπ⟩
  have hπ1 : π 1 = 1 := by
    have := LinearMap.congr_fun hπ (1 : k)
    simpa using this
  let rπ : TensorProduct k K Tk →ₗ[k] Tk :=
    TensorProduct.lift ((LinearMap.lsmul k Tk).comp π)
  have hrπ_tmul : ∀ (c : K) (t : Tk), rπ (c ⊗ₜ[k] t) = π c • t := fun _ _ => rfl
  have hrπ_mul : ∀ (t : Tk) (z : TensorProduct k K Tk), rπ (((1 : K) ⊗ₜ[k] t) * z) = t * rπ z := by
    intro t z
    refine TensorProduct.induction_on z (by simp) (fun c u => ?_) (fun z₁ z₂ h₁ h₂ => by
      rw [mul_add, map_add, h₁, h₂, map_add, mul_add])
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hrπ_tmul, hrπ_tmul, mul_smul_comm]
  have hrπ_eqv : ∀ (σ : Equiv.Perm (Fin d)) (z : TensorProduct k K Tk),
      rπ (TensorProduct.map (LinearMap.id : K →ₗ[k] K)
        (PiTensorProduct.reindex k (fun _ : Fin d => A) σ).toLinearMap z) =
        PiTensorProduct.reindex k (fun _ : Fin d => A) σ (rπ z) := fun σ z => by
    refine TensorProduct.induction_on z (by simp) (fun c u => ?_) (fun z₁ z₂ h₁ h₂ => by
      simp only [map_add, h₁, h₂])
    simp [hrπ_tmul, map_smul]
  let αS : symPowerRing k A d →+* symPowerRing K B d :=
    { toFun := fun x => ⟨α x.1, fun σ => by rw [hα_eqv, x.2 σ]⟩
      map_zero' := Subtype.ext (map_zero α)
      map_one' := Subtype.ext (map_one α)
      map_add' := fun x y => Subtype.ext (map_add α x.1 y.1)
      map_mul' := fun x y => Subtype.ext (map_mul α x.1 y.1) }
  let ρS : symPowerRing K B d →+ symPowerRing k A d :=
    { toFun := fun y => ⟨rπ (Φbc y.1), fun σ => by
        rw [← hrπ_eqv σ (Φbc y.1), ← hΦbc_eqv σ y.1, y.2 σ]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun y₁ y₂ => Subtype.ext (by simp [map_add]) }
  refine isSeminormal_of_retraction αS ρS ?_ ?_ hSK
  · apply Subtype.ext
    change rπ (Φbc 1) = 1
    rw [map_one]
    change rπ ((1 : K) ⊗ₜ[k] (1 : Tk)) = 1
    rw [hrπ_tmul, hπ1, one_smul]
  · intro r s
    apply Subtype.ext
    change rπ (Φbc (α r.1 * s.1)) = r.1 * rπ (Φbc s.1)
    rw [map_mul, hΦbc_α, hrπ_mul]

/-- Main theorem of MO 141050. -/
theorem main_proved :
    ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A],
      IsAffineNodalCurve k A →
      ∀ d : ℕ, 0 < d →
        IsSeminormal (symPowerRing k A d) := by
  intro k A _ _ _ _ hnodal d _
  let K := AlgebraicClosure k
  let B := TensorProduct k K A
  have : Algebra.FiniteType K B := Algebra.FiniteType.baseChange K
  have : Algebra.FiniteType K (TensorPower K B d) := finiteType_piTensorProduct K B d
  have : IsNoetherianRing (TensorPower K B d) :=
    Algebra.FiniteType.isNoetherianRing K (TensorPower K B d)
  have hTK : IsSeminormal (TensorPower K B d) := by
    apply isSeminormal_of_adicCompletion_maximal
    intro M hM
    have : M.IsMaximal := hM
    rcases exists_adicCompletion_iso_nodeProductRing (K := K) (B := B) hnodal M with ⟨isNode, ⟨e⟩⟩
    exact isSeminormal_of_ringEquiv e (isSeminormal_nodeProductRing K isNode)
  have hSK : IsSeminormal (symPowerRing K B d) :=
    isSeminormal_symPowerRing_of_isSeminormal_tensorPower K B d hTK
  exact isSeminormal_symPowerRing_of_baseChange k A d K hSK
end OMA.S_mo_141050_Proof

theorem OMA.solution : type_of% @OMA.S_mo_141050.main :=
  OMA.S_mo_141050_Proof.main_proved
