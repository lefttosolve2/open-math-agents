import OMAReductions.R_arxiv_2605_12793_R1

namespace OMA.P_arxiv_2605_12793_R1_H2

open OMA.S_arxiv_2605_12793

private def freeGroupFin1Equiv : FreeGroup (Fin 1) ≃* Multiplicative ℤ where
  toFun := FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)
  invFun z := (FreeGroup.of (0 : Fin 1)) ^ (Multiplicative.toAdd z)
  left_inv x := by
    let f : FreeGroup (Fin 1) →* Multiplicative ℤ :=
      FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)
    let g : Multiplicative ℤ →* FreeGroup (Fin 1) :=
      MonoidHom.mk' (fun z => (FreeGroup.of (0 : Fin 1)) ^ (Multiplicative.toAdd z))
        (fun a b => by simp [zpow_add])
    have h : g.comp f = MonoidHom.id (FreeGroup (Fin 1)) := by
      apply FreeGroup.ext_hom
      intro i
      rw [Subsingleton.elim i 0]
      simp [f, g]
    exact DFunLike.congr_fun h x
  right_inv z := by
    simp [map_zpow, ← ofAdd_zsmul]
  map_mul' := map_mul (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ))

private lemma injective_zhom_of_infinite {G : Type} [Group G] [Infinite G]
    (q : Multiplicative ℤ →* G) (hq : Function.Surjective q) : Function.Injective q := by
  rw [injective_iff_map_eq_one]
  intro z hz
  by_contra hne
  have hk : Multiplicative.toAdd z ≠ 0 := by
    intro h0
    apply hne
    simpa using congrArg Multiplicative.ofAdd h0
  let m : ℕ := (Multiplicative.toAdd z).natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr hk
  have hqm : q (Multiplicative.ofAdd (m : ℤ)) = 1 := by
    rcases Int.natAbs_eq (Multiplicative.toAdd z) with hpos | hneg
    · have h1 : Multiplicative.ofAdd (m : ℤ) = z := by
        simpa [m] using congrArg Multiplicative.ofAdd hpos.symm
      rw [h1, hz]
    · have h1 : Multiplicative.ofAdd (-(m : ℤ)) = z := by
        simpa [m] using congrArg Multiplicative.ofAdd hneg.symm
      have h2 : q (Multiplicative.ofAdd (m : ℤ))⁻¹ = 1 := by
        rw [← ofAdd_neg, h1, hz]
      simpa using h2
  have hsurj : Function.Surjective (fun i : Fin m => q (Multiplicative.ofAdd (i : ℤ))) := by
    intro y
    obtain ⟨w, rfl⟩ := hq y
    let n : ℤ := Multiplicative.toAdd w
    let r : ℤ := n % (m : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
    have hrm : r < (m : ℤ) := Int.emod_lt_of_pos n (by omega)
    refine ⟨⟨r.toNat, by omega⟩, ?_⟩
    have hri : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    have hdiv : (m : ℤ) * (n / (m : ℤ)) + r = n := Int.mul_ediv_add_emod n (m : ℤ)
    have hpow : Multiplicative.ofAdd n =
        (Multiplicative.ofAdd (m : ℤ)) ^ (n / (m : ℤ)) * Multiplicative.ofAdd r := by
      rw [← ofAdd_zsmul, ← ofAdd_add]
      change Multiplicative.ofAdd n = Multiplicative.ofAdd ((n / (m : ℤ)) * (m : ℤ) + r)
      rw [mul_comm, hdiv]
    change q (Multiplicative.ofAdd ((r.toNat : ℕ) : ℤ)) = q (Multiplicative.ofAdd n)
    rw [hpow, map_mul, map_zpow, hqm, one_zpow, one_mul, hri]
  have : Finite G := Finite.of_surjective _ hsurj
  exact not_finite G

private lemma list_prod_bool {G : Type} [Group G] (g : G) (l : List Bool) :
    (l.map fun b => if b then g else g⁻¹).prod =
      g ^ (l.map fun b => if b then (1 : ℤ) else -1).sum := by
  induction l with
  | nil => simp
  | cons b t ih => cases b <;> simp [ih, zpow_add]

private lemma sum_step_eq_zero_iff {n : ℕ} (w : Fin n → Fin 1 × Bool) :
    (∑ i : Fin n, if (w i).2 then (1 : ℤ) else -1) = 0 ↔
      2 * (Finset.univ.filter fun i : Fin n => (w i).2 = true).card = n := by
  have hsum : (∑ i : Fin n, if (w i).2 then (1 : ℤ) else -1) =
      2 * ((Finset.univ.filter fun i : Fin n => (w i).2 = true).card : ℤ) - (n : ℤ) := by
    have h1 : ∀ i : Fin n, (if (w i).2 then (1 : ℤ) else -1) =
        2 * (if (w i).2 = true then (1 : ℤ) else 0) - 1 := by
      intro i; cases (w i).2 <;> norm_num
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  rw [hsum]
  omega

private lemma coeff_cogrowth_eq {G : Type} [Group G] [Infinite G]
    (p : FreeGroup (Fin 1) →* G) (hp : Function.Surjective p) :
    (∀ k, PowerSeries.coeff (2 * k + 1) (cogrowthSeries p) = 0) ∧
    (∀ k, PowerSeries.coeff (2 * k) (cogrowthSeries p) = (Nat.choose (2 * k) k : ℚ)) := by
  classical
  let q : Multiplicative ℤ →* G := p.comp freeGroupFin1Equiv.symm.toMonoidHom
  have hqinj : Function.Injective q :=
    injective_zhom_of_infinite q (hp.comp freeGroupFin1Equiv.symm.surjective)
  have hpow : ∀ z : ℤ, (p (FreeGroup.of 0)) ^ z = 1 ↔ z = 0 := by
    intro z
    have hqz : q (Multiplicative.ofAdd z) = (p (FreeGroup.of 0)) ^ z :=
      map_zpow p (FreeGroup.of 0) z
    rw [← hqz, ← map_one q, hqinj.eq_iff]
    constructor
    · intro h; simpa using congrArg Multiplicative.toAdd h
    · intro h; rw [h]; rfl
  have hword : ∀ {n : ℕ} (w : Fin n → Fin 1 × Bool),
      (List.ofFn fun i => letterValue p (w i)).prod = 1 ↔
        2 * (Finset.univ.filter fun i : Fin n => (w i).2 = true).card = n := by
    intro n w
    have hlist : (List.ofFn fun i => letterValue p (w i)) =
        (List.ofFn fun i => (w i).2).map
          (fun b => if b then p (FreeGroup.of 0) else (p (FreeGroup.of 0))⁻¹) := by
      rw [List.map_ofFn]
      congr 1; funext i
      simp [letterValue, Subsingleton.elim (w i).1 0]
    rw [hlist, list_prod_bool, List.map_ofFn, List.sum_ofFn, hpow]
    exact sum_step_eq_zero_iff w
  constructor
  · intro k
    rw [cogrowthSeries, PowerSeries.coeff_mk]
    have hempty : (Finset.univ.filter fun w : Fin (2 * k + 1) → Fin 1 × Bool =>
        (List.ofFn fun i => letterValue p (w i)).prod = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _
      rw [hword w]
      omega
    rw [hempty]
    simp
  · intro k
    rw [cogrowthSeries, PowerSeries.coeff_mk]
    suffices hcard : (Finset.univ.filter fun w : Fin (2 * k) → Fin 1 × Bool =>
        (List.ofFn fun i => letterValue p (w i)).prod = 1).card = Nat.choose (2 * k) k by
      exact_mod_cast hcard
    trans ((Finset.univ : Finset (Fin (2 * k))).powersetCard k).card
    · refine Finset.card_bij
        (fun w _ => Finset.univ.filter fun i : Fin (2 * k) => (w i).2 = true) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have h2 := (hword w).mp hw.2
        omega
      · intro w1 _ w2 _ h
        funext i
        apply Prod.ext
        · exact Subsingleton.elim _ _
        · have hi : i ∈ Finset.univ.filter (fun j => (w1 j).2 = true) ↔
              i ∈ Finset.univ.filter (fun j => (w2 j).2 = true) := by rw [h]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          cases h1 : (w1 i).2 <;> cases h2 : (w2 i).2 <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun i => (0, decide (i ∈ s)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hword _).mpr ?_⟩
          have hfilt : (Finset.univ.filter fun i : Fin (2 * k) => decide (i ∈ s) = true) = s := by
            ext i; simp
          rw [hfilt, hs.2]
        · ext i; simp
    · rw [Finset.card_powersetCard, Finset.card_fin]

private lemma choose_recurrence (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
    have := Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - (k + 1) = k by omega] using this
  have h1 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) (k + 1) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ,
      show k.succ = k + 1 from rfl, hsym]
    ring
  have h2 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) :=
    Nat.choose_succ_succ (2 * k) k
  have h3 : Nat.choose (2 * k) (k + 1) * (k + 1) = Nat.choose (2 * k) k * k := by
    have := Nat.choose_succ_right_eq (2 * k) k
    simpa [show 2 * k - k = k by omega] using this
  have h4 : Nat.choose (2 * k + 1) (k + 1) * (k + 1) = (2 * k + 1) * Nat.choose (2 * k) k := by
    rw [h2, add_mul, h3]
    ring
  rw [h1]
  linarith

private lemma cogrowth_sq_eq {f : PowerSeries ℚ}
    (hodd : ∀ k, PowerSeries.coeff (2 * k + 1) f = 0)
    (heven : ∀ k, PowerSeries.coeff (2 * k) f = (Nat.choose (2 * k) k : ℚ)) :
    (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2) * f ^ 2 = 1 := by
  have hode : (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2) * PowerSeries.derivative ℚ f =
      4 * PowerSeries.X * f := by
    ext n
    rw [sub_mul, one_mul, map_sub, mul_assoc, mul_assoc]
    have h4X : PowerSeries.coeff n ((4 : PowerSeries ℚ) * (PowerSeries.X * f)) =
        4 * PowerSeries.coeff n (PowerSeries.X * f) := by
      rw [show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C_mul]
    have h4X2 : PowerSeries.coeff n ((4 : PowerSeries ℚ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℚ f)) =
        4 * PowerSeries.coeff n (PowerSeries.X ^ 2 * PowerSeries.derivative ℚ f) := by
      rw [show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C_mul]
    rw [h4X, h4X2, PowerSeries.coeff_derivative]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, hodd k, zero_mul, zero_sub]
      cases k with
      | zero =>
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ k =>
        rw [show 2 * (k + 1) = 2 * k + 2 by omega,
          PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_derivative, hodd k,
          show 2 * k + 2 = (2 * k + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, hodd k]
        ring
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, heven (k + 1),
        PowerSeries.coeff_succ_X_mul, heven k]
      have hrec : ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ) =
          2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) := by
        exact_mod_cast choose_recurrence k
      cases k with
      | zero =>
        have hX2 : PowerSeries.coeff (2 * 0 + 1)
            ((PowerSeries.X : PowerSeries ℚ) ^ 2 * PowerSeries.derivative ℚ f) = 0 := by
          rw [show 2 * 0 + 1 = 0 + 1 from rfl, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
          simp [PowerSeries.coeff_zero_eq_constantCoeff]
        rw [hX2]
        norm_num at hrec ⊢
      | succ k =>
        have hX2 : PowerSeries.coeff (2 * (k + 1) + 1)
            ((PowerSeries.X : PowerSeries ℚ) ^ 2 * PowerSeries.derivative ℚ f) =
            PowerSeries.coeff (2 * k + 1) (PowerSeries.derivative ℚ f) := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, PowerSeries.coeff_X_pow_mul]
        rw [hX2, PowerSeries.coeff_derivative,
          show 2 * k + 1 + 1 = 2 * (k + 1) by omega, heven (k + 1),
          show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega]
        push_cast at hrec ⊢
        linarith
  have hd0 : PowerSeries.derivative ℚ ((1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2) * f ^ 2) = 0 := by
    have h4 : PowerSeries.derivative ℚ (4 : PowerSeries ℚ) = 0 := by
      rw [show (4 : PowerSeries ℚ) = algebraMap ℚ (PowerSeries ℚ) 4 from (map_ofNat _ 4).symm]
      exact Derivation.map_algebraMap _ _
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, h4,
      Derivation.leibniz_pow, Derivation.leibniz_pow, PowerSeries.derivative_X]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_zero, add_zero, mul_one,
      show 2 - 1 = 1 from rfl, pow_one]
    have hcalc : (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2) *
        (2 * (f * PowerSeries.derivative ℚ f)) +
        f ^ 2 * (0 - 4 * (2 * PowerSeries.X)) =
        2 * f * ((1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative ℚ f - 4 * PowerSeries.X * f) := by
      ring
    rw [hcalc, hode, sub_self, mul_zero]
  ext n
  cases n with
  | zero =>
    have hf0 : PowerSeries.constantCoeff f = 1 := by
      simpa using heven 0
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hf0]
  | succ n =>
    have h0 := congrArg (PowerSeries.coeff n) hd0
    rw [PowerSeries.coeff_derivative, map_zero] at h0
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hcoeff : PowerSeries.coeff (n + 1)
        ((1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2) * f ^ 2) = 0 :=
      (mul_eq_zero.mp h0).resolve_right hne
    rw [hcoeff, PowerSeries.coeff_one]
    simp

end OMA.P_arxiv_2605_12793_R1_H2

theorem OMA.solution : OMA.R_arxiv_2605_12793_R1.H2 := by
  intro G _ _ p hp
  have hqinj : Function.Injective (p.comp OMA.P_arxiv_2605_12793_R1_H2.freeGroupFin1Equiv.symm.toMonoidHom) :=
    OMA.P_arxiv_2605_12793_R1_H2.injective_zhom_of_infinite _
      (hp.comp OMA.P_arxiv_2605_12793_R1_H2.freeGroupFin1Equiv.symm.surjective)
  have hpinj : Function.Injective p := by
    intro a b hab
    have h1 := hqinj (show (p.comp OMA.P_arxiv_2605_12793_R1_H2.freeGroupFin1Equiv.symm.toMonoidHom)
      (OMA.P_arxiv_2605_12793_R1_H2.freeGroupFin1Equiv a) =
      (p.comp OMA.P_arxiv_2605_12793_R1_H2.freeGroupFin1Equiv.symm.toMonoidHom)
      (OMA.P_arxiv_2605_12793_R1_H2.freeGroupFin1Equiv b) by simpa using hab)
    exact OMA.P_arxiv_2605_12793_R1_H2.freeGroupFin1Equiv.injective h1
  let eG : FreeGroup (Fin 1) ≃* G := MulEquiv.ofBijective p ⟨hpinj, hp⟩
  refine ⟨⟨⊤, inferInstance, Fin 1, ⟨Subgroup.topEquiv.trans eG.symm⟩⟩, ?_⟩
  obtain ⟨hodd, heven⟩ := OMA.P_arxiv_2605_12793_R1_H2.coeff_cogrowth_eq p hp
  exact OMA.P_arxiv_2605_12793_R1_H2.cogrowth_sq_eq hodd heven
