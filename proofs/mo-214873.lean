import OMAStatements.S_mo_214873

-- Problem: Bateman-Horn conjecture, continued
-- Upstream: formal-conjectures statements/mo-214873.lean:0 (declaration OMA.S_mo_214873.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Complete formal proof of convergence of the Bateman-Horn constant.

namespace OMA.MO214873

open Polynomial Filter Topology BigOperators Finset

/-- Number of roots of a single polynomial modulo `p` among `0 ≤ n < p`. -/
def rootCount1 (f : ℤ[X]) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun n : ℕ => (p : ℤ) ∣ f.eval (n : ℤ))).card

/-! ### Section 1: Elementary real analysis & polynomial algebra reduction -/

lemma abs_log_one_sub_add_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have h1t : 0 < 1 - t := by linarith
  have hup : Real.log (1 - t) + t ≤ 0 := by
    have := Real.log_le_sub_one_of_pos h1t
    linarith
  have hlo : -(2 * t ^ 2) ≤ Real.log (1 - t) + t := by
    have hinv : 0 < (1 - t)⁻¹ := inv_pos.mpr h1t
    have hlog := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at hlog
    have hfrac : (1 - t)⁻¹ - 1 ≤ t + 2 * t ^ 2 := by
      have hmul : 1 - (1 - t) ≤ (t + 2 * t ^ 2) * (1 - t) := by nlinarith
      have hdiv : (1 - (1 - t)) / (1 - t) ≤ t + 2 * t ^ 2 :=
        (div_le_iff₀ h1t).mpr hmul
      have heq : (1 - t)⁻¹ - 1 = (1 - (1 - t)) / (1 - t) := by
        field_simp [h1t.ne']
      linarith
    linarith
  rw [abs_le]
  constructor <;> nlinarith

lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have hpos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

lemma log_sub_log_le_inv {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ∧
      Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < m := by positivity
  have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  constructor
  · have := Real.log_le_log hmpos (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
    linarith
  · rw [← Real.log_div hm1pos.ne' hmpos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hm1pos hmpos)
    have h2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hmpos.ne']; ring
    linarith

lemma tendsto_sum_range_add_one_of_summable {g : ℕ → ℝ} (hg : Summable g) :
    Tendsto (fun x : ℕ => ∑ n ∈ Finset.range (x + 1), g n) atTop (𝓝 (∑' n, g n)) :=
  hg.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

lemma isPrimitive_of_irreducible_pos_natDegree {f : ℤ[X]} (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨q, hq⟩
  rcases hf.isUnit_or_isUnit hq with hCr | hqU
  · exact Polynomial.isUnit_C.mp hCr
  · exfalso
    have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqU
    have hle : f.natDegree ≤ (C r).natDegree + q.natDegree := by
      rw [hq]
      exact Polynomial.natDegree_mul_le
    simp [hqdeg] at hle
    omega

lemma exists_bezout_int {f g : ℤ[X]} (hf : Irreducible f) (hg : Irreducible g)
    (hfdeg : 0 < f.natDegree) (hgdeg : 0 < g.natDegree)
    (hflc : 0 < f.leadingCoeff) (hglc : 0 < g.leadingCoeff) (hne : f ≠ g) :
    ∃ (D : ℕ) (U V : ℤ[X]), 0 < D ∧ U * f + V * g = C (D : ℤ) := by
  have hfp : f.IsPrimitive := isPrimitive_of_irreducible_pos_natDegree hf hfdeg
  have hgp : g.IsPrimitive := isPrimitive_of_irreducible_pos_natDegree hg hgdeg
  have hfQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfp).mp hf
  have hgQ : Irreducible (g.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hgp).mp hg
  have hndvd : ¬ (f.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ)) := by
    intro hdvdQ
    have hdvd : f ∣ g :=
      (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g hfp).mpr hdvdQ
    rcases hdvd with ⟨u, hu⟩
    rcases hg.isUnit_or_isUnit hu with hfU | huU
    · exact hf.not_isUnit hfU
    · have hu_deg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huU
      have hu_eq : u = C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
      have hcU : IsUnit (u.coeff 0) := Polynomial.isUnit_C.mp (hu_eq ▸ huU)
      have hlc : g.leadingCoeff = f.leadingCoeff * u.coeff 0 := by
        rw [hu, hu_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        simp
      rcases Int.isUnit_iff.mp hcU with hc1 | hcm1
      · apply hne
        rw [hu, hu_eq, hc1, map_one, mul_one]
      · rw [hcm1] at hlc
        linarith
  have hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) :=
    hfQ.coprime_iff_not_dvd.mpr hndvd
  rcases hcop with ⟨u, v, huv⟩
  let Du : ℕ := ∏ k ∈ u.support, (u.coeff k).den
  let Dv : ℕ := ∏ k ∈ v.support, (v.coeff k).den
  let D : ℕ := Du * Dv
  have hDu_pos : 0 < Du := Finset.prod_pos fun k _ => (u.coeff k).pos
  have hDv_pos : 0 < Dv := Finset.prod_pos fun k _ => (v.coeff k).pos
  have hD_pos : 0 < D := Nat.mul_pos hDu_pos hDv_pos
  let U : ℤ[X] := ∑ k ∈ u.support, C ((u.coeff k).num * ((D / (u.coeff k).den : ℕ) : ℤ)) * X ^ k
  let V : ℤ[X] := ∑ k ∈ v.support, C ((v.coeff k).num * ((D / (v.coeff k).den : ℕ) : ℤ)) * X ^ k
  have hU_map : U.map (Int.castRingHom ℚ) = C (D : ℚ) * u := by
    apply Polynomial.ext
    intro n
    simp only [U, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hn
    · have hdvd : (u.coeff n).den ∣ D :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hn) Dv
      have hden_ne : ((u.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u.coeff n).pos.ne'
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden_ne]
      have hrat : ((u.coeff n).num : ℚ) / ((u.coeff n).den : ℚ) = u.coeff n := Rat.num_div_den _
      calc ((u.coeff n).num : ℚ) * ((D : ℚ) / ((u.coeff n).den : ℚ))
          = (D : ℚ) * (((u.coeff n).num : ℚ) / ((u.coeff n).den : ℚ)) := by ring
        _ = (D : ℚ) * u.coeff n := by rw [hrat]
    · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
  have hV_map : V.map (Int.castRingHom ℚ) = C (D : ℚ) * v := by
    apply Polynomial.ext
    intro n
    simp only [V, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hn
    · have hdvd : (v.coeff n).den ∣ D :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hn) Du
      have hden_ne : ((v.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v.coeff n).pos.ne'
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden_ne]
      have hrat : ((v.coeff n).num : ℚ) / ((v.coeff n).den : ℚ) = v.coeff n := Rat.num_div_den _
      calc ((v.coeff n).num : ℚ) * ((D : ℚ) / ((v.coeff n).den : ℚ))
          = (D : ℚ) * (((v.coeff n).num : ℚ) / ((v.coeff n).den : ℚ)) := by ring
        _ = (D : ℚ) * v.coeff n := by rw [hrat]
    · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
  refine ⟨D, U, V, hD_pos, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hU_map, hV_map,
    Polynomial.map_C, eq_intCast, Int.cast_natCast]
  calc C (D : ℚ) * u * f.map (Int.castRingHom ℚ) + C (D : ℚ) * v * g.map (Int.castRingHom ℚ)
      = C (D : ℚ) * (u * f.map (Int.castRingHom ℚ) + v * g.map (Int.castRingHom ℚ)) := by ring
    _ = C (D : ℚ) := by rw [huv, mul_one]

lemma rootCount1_le_natDegree {f : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) : rootCount1 f p ≤ f.natDegree := by
  haveI : Fact p.Prime := ⟨hp⟩
  let fp : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have hfp_ne : fp ≠ 0 := by
    intro h0
    have hc : fp.coeff f.natDegree = 0 := by rw [h0]; simp
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree] at hc
    exact hlc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
  have hdeg : fp.natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
  have hcard : rootCount1 f p ≤ fp.roots.toFinset.card := by
    unfold rootCount1
    refine Finset.card_le_card_of_injOn (fun n : ℕ => (n : ZMod p)) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
      change (n : ZMod p) ∈ fp.roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfp_ne, Polynomial.IsRoot.def]
      have heval : fp.eval (n : ZMod p) = ((f.eval (n : ℤ) : ℤ) : ZMod p) := by
        simpa [fp] using (Polynomial.eval_map_apply (Int.castRingHom (ZMod p)) (n : ℤ)).symm
      rw [heval]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn.2
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      have h1 : (a : ZMod p).val = a := ZMod.val_natCast_of_lt ha.1
      have h2 : (b : ZMod p).val = b := ZMod.val_natCast_of_lt hb.1
      exact h1.symm.trans ((congrArg ZMod.val hab).trans h2)
  calc rootCount1 f p ≤ fp.roots.toFinset.card := hcard
    _ ≤ fp.roots.card := Multiset.toFinset_card_le _
    _ ≤ fp.natDegree := Polynomial.card_roots' fp
    _ ≤ f.natDegree := hdeg

lemma rootCount_eq_sum_eventually {m : ℕ} (f : Fin m → ℤ[X])
    (hinj : Function.Injective f) (hirr : ∀ i, Irreducible (f i))
    (hdeg : ∀ i, 0 < (f i).natDegree) (hlc : ∀ i, 0 < (f i).leadingCoeff) :
    ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ < p →
      OMA.S_mo_214873.rootCount f p = ∑ i : Fin m, rootCount1 (f i) p ∧
      OMA.S_mo_214873.rootCount f p ≤ ∑ i : Fin m, (f i).natDegree := by
  have hpair : ∀ i j : Fin m, i ≠ j →
      ∃ D : ℕ, 0 < D ∧ ∀ p : ℕ, D < p → p.Prime →
        ∀ n : ℕ, ¬ ((p : ℤ) ∣ (f i).eval (n : ℤ) ∧ (p : ℤ) ∣ (f j).eval (n : ℤ)) := by
    intro i j hij
    obtain ⟨D, U, V, hDpos, hbez⟩ :=
      exists_bezout_int (hirr i) (hirr j) (hdeg i) (hdeg j) (hlc i) (hlc j) (fun h => hij (hinj h))
    refine ⟨D, hDpos, fun p hpD hp n ⟨hdi, hdj⟩ => ?_⟩
    have heval := congr_arg (Polynomial.eval (n : ℤ)) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at heval
    have hdvdD : (p : ℤ) ∣ (D : ℤ) := by
      rw [← heval]
      exact dvd_add (dvd_mul_of_dvd_right hdi _) (dvd_mul_of_dvd_right hdj _)
    have hDnat : p ∣ D := Int.natCast_dvd_natCast.mp hdvdD
    exact absurd (Nat.le_of_dvd hDpos hDnat) (by omega)
  choose Dpair hDpair using hpair
  let P₁ : ℕ := Finset.univ.sup (fun i : Fin m => (f i).leadingCoeff.toNat)
  let P₂ : ℕ := (Finset.univ ×ˢ Finset.univ).sup
    (fun ij : Fin m × Fin m => if h : ij.1 ≠ ij.2 then Dpair ij.1 ij.2 h else 0)
  refine ⟨max P₁ P₂, fun p hp hpP => ?_⟩
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin m))
      (fun i => (Finset.range p).filter (fun n : ℕ => (p : ℤ) ∣ (f i).eval (n : ℤ))) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hni hnj
    simp only [Finset.mem_filter, Finset.mem_range] at hni hnj
    have hDp : Dpair i j hij < p := by
      have hle : Dpair i j hij ≤ P₂ := by
        have hmem : (i, j) ∈ (Finset.univ : Finset (Fin m)) ×ˢ Finset.univ := by simp
        have := Finset.le_sup (f := fun ij : Fin m × Fin m =>
          if h : ij.1 ≠ ij.2 then Dpair ij.1 ij.2 h else 0) hmem
        simpa only [dif_pos hij] using this
      omega
    exact (hDpair i j hij).2 p hDp hp n ⟨hni.2, hnj.2⟩
  have hfilter_eq :
      (Finset.range p).filter (fun n : ℕ => (p : ℤ) ∣ ∏ i, (f i).eval (n : ℤ)) =
        Finset.univ.biUnion (fun i =>
          (Finset.range p).filter (fun n : ℕ => (p : ℤ) ∣ (f i).eval (n : ℤ))) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hn, hdvd⟩
      have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases (hpInt.dvd_finsetProd_iff _).mp hdvd with ⟨i, _, hi⟩
      exact ⟨i, hn, hi⟩
    · rintro ⟨i, hn, hi⟩
      exact ⟨hn, dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩
  have hsum : OMA.S_mo_214873.rootCount f p = ∑ i : Fin m, rootCount1 (f i) p := by
    unfold OMA.S_mo_214873.rootCount rootCount1
    rw [hfilter_eq, Finset.card_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
  refine ⟨hsum, ?_⟩
  rw [hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  apply rootCount1_le_natDegree hp
  intro hdvd
  have hlci : 0 < (f i).leadingCoeff := hlc i
  have hle : (f i).leadingCoeff.toNat ≤ P₁ :=
    Finset.le_sup (f := fun j : Fin m => (f j).leadingCoeff.toNat) (Finset.mem_univ i)
  have hpos_nat : 0 < (f i).leadingCoeff.toNat := by omega
  have hdvd_nat : p ∣ (f i).leadingCoeff.toNat := by
    have heq : ((f i).leadingCoeff.toNat : ℤ) = (f i).leadingCoeff := Int.toNat_of_nonneg hlci.le
    rw [← heq] at hdvd
    exact Int.natCast_dvd_natCast.mp hdvd
  have := Nat.le_of_dvd hpos_nat hdvd_nat
  omega

lemma reduction_to_single_poly
    (hsingle : ∀ (f : ℤ[X]), Irreducible f → 0 < f.natDegree → 0 < f.leadingCoeff →
      ∃ L : ℝ, Tendsto (fun x : ℕ =>
        ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, ((rootCount1 f p : ℝ) - 1) / p)
        atTop (𝓝 L)) :
    type_of% @OMA.S_mo_214873.main := by
  intro m f hinj hirr hdeg hlc hnodiv
  obtain ⟨P₀, hP₀⟩ := rootCount_eq_sum_eventually f hinj hirr hdeg hlc
  let D : ℕ := ∑ i : Fin m, (f i).natDegree
  let P₁ : ℕ := max P₀ (2 * D + 2)
  have hfactor_pos : ∀ p : ℕ, p.Prime →
      0 < ((1 - 1 / (p : ℝ)) ^ m)⁻¹ * (1 - (OMA.S_mo_214873.rootCount f p : ℝ) / p) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have h2 : 0 < 1 - (OMA.S_mo_214873.rootCount f p : ℝ) / p := by
      have hlt : (OMA.S_mo_214873.rootCount f p : ℝ) < p := by
        exact_mod_cast hnodiv p hp
      have hppos : (0 : ℝ) < p := by linarith
      rw [sub_pos, div_lt_one hppos]
      exact hlt
    positivity
  let term : ℕ → ℝ := fun p =>
    if p.Prime then
      Real.log (((1 - 1 / (p : ℝ)) ^ m)⁻¹ * (1 - (OMA.S_mo_214873.rootCount f p : ℝ) / p))
    else 0
  let mainTerm : ℕ → ℝ := fun p =>
    if p.Prime then
      - ∑ i : Fin m, ((rootCount1 (f i) p : ℝ) - 1) / p
    else 0
  let errTerm : ℕ → ℝ := fun p => term p - mainTerm p
  have herr_bound : ∀ p : ℕ, P₁ < p → |errTerm p| ≤ (2 * (m : ℝ) + 2 * (D : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
    intro p hpP₁
    by_cases hp : p.Prime
    · have hpP₀ : P₀ < p := lt_of_le_of_lt (le_max_left _ _) hpP₁
      have hpD : 2 * D + 2 < p := lt_of_le_of_lt (le_max_right _ _) hpP₁
      obtain ⟨hrc_eq, hrc_le⟩ := hP₀ p hp hpP₀
      have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h1p0 : 0 ≤ 1 / (p : ℝ) := by positivity
      have h1p1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      have hnp0 : 0 ≤ (OMA.S_mo_214873.rootCount f p : ℝ) / p := by positivity
      have hnp1 : (OMA.S_mo_214873.rootCount f p : ℝ) / p ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hppos (by norm_num : (0 : ℝ) < 2)]
        have : (OMA.S_mo_214873.rootCount f p : ℝ) ≤ D := by exact_mod_cast hrc_le
        have : (2 * D + 2 : ℝ) < p := by exact_mod_cast hpD
        linarith
      have h1m : 0 < 1 - 1 / (p : ℝ) := by linarith
      have h1n : 0 < 1 - (OMA.S_mo_214873.rootCount f p : ℝ) / p := by linarith
      have hlog_eq : term p =
          -(m : ℝ) * Real.log (1 - 1 / (p : ℝ)) +
            Real.log (1 - (OMA.S_mo_214873.rootCount f p : ℝ) / p) := by
        simp only [term, if_pos hp]
        rw [Real.log_mul (inv_ne_zero (pow_ne_zero m h1m.ne')) h1n.ne', Real.log_inv,
          Real.log_pow]
        ring
      have hmain_eq : mainTerm p =
          ((m : ℝ) - (OMA.S_mo_214873.rootCount f p : ℝ)) / p := by
        simp only [mainTerm, if_pos hp, hrc_eq, Nat.cast_sum]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring
      have herr_eq : errTerm p =
          -(m : ℝ) * (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) +
            (Real.log (1 - (OMA.S_mo_214873.rootCount f p : ℝ) / p) +
              (OMA.S_mo_214873.rootCount f p : ℝ) / p) := by
        simp only [errTerm, hlog_eq, hmain_eq]
        ring
      rw [herr_eq]
      have hb1 := abs_log_one_sub_add_le h1p0 h1p1
      have hb2 := abs_log_one_sub_add_le hnp0 hnp1
      have hrc_real : (OMA.S_mo_214873.rootCount f p : ℝ) ≤ D := by exact_mod_cast hrc_le
      calc |-(m : ℝ) * (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) +
              (Real.log (1 - (OMA.S_mo_214873.rootCount f p : ℝ) / p) +
                (OMA.S_mo_214873.rootCount f p : ℝ) / p)|
          ≤ |-(m : ℝ) * (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))| +
              |Real.log (1 - (OMA.S_mo_214873.rootCount f p : ℝ) / p) +
                (OMA.S_mo_214873.rootCount f p : ℝ) / p| := abs_add_le _ _
        _ = (m : ℝ) * |Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)| +
              |Real.log (1 - (OMA.S_mo_214873.rootCount f p : ℝ) / p) +
                (OMA.S_mo_214873.rootCount f p : ℝ) / p| := by
              rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
        _ ≤ (m : ℝ) * (2 * (1 / (p : ℝ)) ^ 2) +
              2 * ((OMA.S_mo_214873.rootCount f p : ℝ) / p) ^ 2 := by gcongr
        _ ≤ (m : ℝ) * (2 * (1 / (p : ℝ)) ^ 2) + 2 * ((D : ℝ) / p) ^ 2 := by gcongr
        _ = (2 * (m : ℝ) + 2 * (D : ℝ) ^ 2) / (p : ℝ) ^ 2 := by ring
    · simp only [errTerm, term, mainTerm, if_neg hp, sub_self, abs_zero]
      positivity
  have herr_summable : Summable errTerm := by
    have hbase : Summable (fun p : ℕ => (2 * (m : ℝ) + 2 * (D : ℝ) ^ 2) / (p : ℝ) ^ 2) := by
      simpa only [div_eq_mul_inv] using
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
    have hshifted : Summable (fun k : ℕ => errTerm (k + (P₁ + 1))) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ =>
        (2 * (m : ℝ) + 2 * (D : ℝ) ^ 2) / ((k + (P₁ + 1) : ℕ) : ℝ) ^ 2)
        (hbase.comp_injective (add_left_injective (P₁ + 1))) (fun k => ?_)
      rw [Real.norm_eq_abs]
      exact herr_bound (k + (P₁ + 1)) (by omega)
    exact (summable_nat_add_iff (P₁ + 1)).mp hshifted
  choose L_i hL_i using fun i : Fin m => hsingle (f i) (hirr i) (hdeg i) (hlc i)
  have hmain_tendsto : Tendsto (fun x : ℕ => ∑ p ∈ Finset.range (x + 1), mainTerm p)
      atTop (𝓝 (- ∑ i : Fin m, L_i i)) := by
    have hsum_t : Tendsto (fun x : ℕ =>
        - ∑ i : Fin m, ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
          ((rootCount1 (f i) p : ℝ) - 1) / p)
        atTop (𝓝 (- ∑ i : Fin m, L_i i)) :=
      (tendsto_finset_sum Finset.univ fun i _ => hL_i i).neg
    refine hsum_t.congr fun x => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.sum_filter]
  have hterm_tendsto : Tendsto (fun x : ℕ => ∑ p ∈ Finset.range (x + 1), term p)
      atTop (𝓝 ((∑' p, errTerm p) + (- ∑ i : Fin m, L_i i))) := by
    have hadd := (tendsto_sum_range_add_one_of_summable herr_summable).add hmain_tendsto
    refine hadd.congr fun x => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [errTerm]
  refine ⟨Real.exp ((∑' p, errTerm p) + (- ∑ i : Fin m, L_i i)), Real.exp_pos _, ?_⟩
  refine (Real.continuous_exp.continuousAt.tendsto.comp hterm_tendsto).congr fun x => ?_
  dsimp only [Function.comp_def]
  unfold OMA.S_mo_214873.partialProduct
  rw [Real.exp_sum]
  have hfilt : ∑ p ∈ Finset.range (x + 1), term p =
      ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        Real.log (((1 - 1 / (p : ℝ)) ^ m)⁻¹ * (1 - (OMA.S_mo_214873.rootCount f p : ℝ) / p)) := by
    rw [Finset.sum_filter]
  rw [← Real.exp_sum, hfilt, Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact Real.exp_log (hfactor_pos p (Finset.mem_filter.mp hp).2)

/-! ### Section 2: Elementary Chebyshev upper bound -/

lemma prod_primes_Ioc_dvd_choose (k : ℕ) :
    ∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p ∣ Nat.choose (2 * k + 1) k := by
  have hcop : (∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p).Coprime
      (k.factorial * (k + 1).factorial) := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have h1 : ¬ p ∣ k.factorial := by
      rw [hp.2.dvd_factorial]; omega
    have h2 : ¬ p ∣ (k + 1).factorial := by
      rw [hp.2.dvd_factorial]; omega
    exact (hp.2.coprime_iff_not_dvd.mpr h1).mul_right (hp.2.coprime_iff_not_dvd.mpr h2)
  have hdvd_fac : ∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p ∣
      (2 * k + 1).factorial := by
    have hpw : ((Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime : Set ℕ).Pairwise
        (fun a b => Nat.Coprime a b) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact (Nat.coprime_primes ha.2 hb.2).mpr hab
    exact Finset.prod_dvd_of_isRelPrime (fun a ha b hb hab => Nat.coprime_iff_isRelPrime.mp (hpw ha hb hab)) fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact hp.2.dvd_factorial.mpr hp.1.2
  have hchoose_eq : Nat.choose (2 * k + 1) k * (k.factorial * (k + 1).factorial) =
      (2 * k + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k + 1)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at h
    linarith [h]
  rw [← hchoose_eq] at hdvd_fac
  exact hcop.dvd_of_dvd_mul_right hdvd_fac

lemma choose_two_mul_add_one_le_four_pow (k : ℕ) :
    Nat.choose (2 * k + 1) k ≤ 4 ^ k := by
  have hsymm : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have h := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rwa [hsub] at h
  have hsum : ∑ i ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) i = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have htwo : Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) ≤
      ∑ i ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) i := by
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    calc Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1)
        = ∑ i ∈ ({k, k + 1} : Finset ℕ), Nat.choose (2 * k + 1) i := by
            rw [Finset.sum_pair (by omega)]
      _ ≤ ∑ i ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) i :=
            Finset.sum_le_sum_of_subset hsub
  rw [hsymm, hsum] at htwo
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    ring
  omega

lemma chebyshev_theta_le (n : ℕ) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; norm_num [Finset.filter_singleton]
    by_cases h1 : n = 1
    · subst h1
      have : (Finset.range 2).filter Nat.Prime = ∅ := by decide
      rw [this]; simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    by_cases h2 : n = 2
    · subst h2
      have : (Finset.range 3).filter Nat.Prime = {2} := by decide
      rw [this, Finset.sum_singleton]
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      push_cast; linarith
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hnotprime : ¬ n.Prime := by
        intro hp
        have h2dvd : 2 ∣ n := ⟨k, by omega⟩
        rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
      have hfilt : (Finset.range (n + 1)).filter Nat.Prime =
          (Finset.range n).filter Nat.Prime := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hnotprime]
      have hn1 : n - 1 + 1 = n := by omega
      rw [hfilt]
      conv_lhs => rw [← hn1]
      calc ∑ p ∈ (Finset.range (n - 1 + 1)).filter Nat.Prime, Real.log (p : ℝ)
          ≤ ((n - 1 : ℕ) : ℝ) * Real.log 4 := ih (n - 1) (by omega)
        _ ≤ (n : ℝ) * Real.log 4 := by
            have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            have hle : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
            nlinarith
    · have hk1 : 1 ≤ k := by omega
      have hsplit : (Finset.range (n + 1)).filter Nat.Prime =
          (Finset.range (k + 1 + 1)).filter Nat.Prime ∪
            (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
        constructor
        · rintro ⟨hp, hprime⟩
          by_cases hpk : p < k + 1 + 1
          · exact Or.inl ⟨hpk, hprime⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hprime⟩
        · rintro (⟨hp, hprime⟩ | ⟨⟨hp1, hp2⟩, hprime⟩)
          · exact ⟨by omega, hprime⟩
          · exact ⟨by omega, hprime⟩
      have hdisj : Disjoint ((Finset.range (k + 1 + 1)).filter Nat.Prime)
          ((Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hih : ∑ p ∈ (Finset.range (k + 1 + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * Real.log 4 := ih (k + 1) (by omega)
      have hIoc : ∑ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤
          (k : ℝ) * Real.log 4 := by
        have hprod_pos : (0 : ℝ) <
            ((∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p : ℕ) : ℝ) := by
          apply Nat.cast_pos.mpr
          exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
        have hchoose_pos : 0 < Nat.choose (2 * k + 1) k :=
          Nat.choose_pos (by omega)
        have hprod_le : (∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p) ≤ 4 ^ k :=
          (Nat.le_of_dvd hchoose_pos (prod_primes_Ioc_dvd_choose k)).trans
            (choose_two_mul_add_one_le_four_pow k)
        have hlog_prod : ∑ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, Real.log (p : ℝ) =
            Real.log ((∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro p hp
          exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
        rw [hlog_prod]
        calc Real.log ((∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p : ℕ) : ℝ)
            ≤ Real.log ((4 : ℝ) ^ k) := by
                apply Real.log_le_log hprod_pos
                exact_mod_cast hprod_le
          _ = (k : ℝ) * Real.log 4 := by rw [Real.log_pow]
      have hn_cast : (n : ℝ) = ((k + 1 : ℕ) : ℝ) + (k : ℝ) := by
        rw [hk]; push_cast; ring
      rw [hn_cast]
      linarith

/-! ### Section 3: Discrete Abel summation & Abstract Mertens First and Second Theorems -/

lemma sum_Icc_abel_sub {N : ℕ} (hN : 1 ≤ N) (S : ℕ → ℝ) (hS0 : S 0 = 0) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 N, (S m - S (m - 1)) * g m =
      S N * g N - ∑ m ∈ Finset.Icc 1 (N - 1), S m * (g (m + 1) - g m) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp [hS0]
    · have hk1 : 1 ≤ k := by omega
      have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem1 : k + 1 ∉ Finset.Icc 1 k := by simp
      have hIcc2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem2 : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
      rw [hIcc1, Finset.sum_insert hnotmem1, ih hk1]
      simp only [Nat.add_sub_cancel]
      rw [hIcc2, Finset.sum_insert hnotmem2]
      ring

lemma sum_Icc_two_abel {N : ℕ} (hN : 2 ≤ N) (b g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 2 N, b n * g n =
      (∑ k ∈ Finset.Icc 2 N, b k) * g N +
        ∑ n ∈ Finset.Icc 2 (N - 1), (∑ k ∈ Finset.Icc 2 n, b k) * (g n - g (n + 1)) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      have h1 : Finset.Icc 2 2 = {2} := by decide
      have h2 : Finset.Icc 2 1 = ∅ := by decide
      simp [h1, h2]
    · have hm2 : 2 ≤ m := by omega
      have hIcc1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm1 : m + 1 ∉ Finset.Icc 2 m := by simp
      have hIcc2 : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm2 : m ∉ Finset.Icc 2 (m - 1) := by simp; omega
      rw [hIcc1, Finset.sum_insert hnm1, ih hm2, Finset.sum_insert hnm1]
      simp only [Nat.add_sub_cancel]
      have hsum : ∑ k ∈ Finset.Icc 2 m, b k = b m + ∑ k ∈ Finset.Icc 2 (m - 1), b k := by
        rw [hIcc2, Finset.sum_insert hnm2]
      rw [hIcc2, Finset.sum_insert hnm2]
      simp only [Finset.sum_insert hnm2, hsum]
      ring

lemma rpow_sub_rpow_le {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (m : ℝ) ^ (δ - 1) - ((m : ℝ) + 1) ^ (δ - 1) ≤ (1 - δ) * (m : ℝ) ^ (δ - 2) := by
  have hmpos : (0 : ℝ) < m := by positivity
  have hlt : (m : ℝ) < (m : ℝ) + 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => t ^ (δ - 1)) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_
    exact (lt_of_lt_of_le hmpos ht.1).ne'
  have hdiff : ∀ t ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt (fun x : ℝ => x ^ (δ - 1)) ((δ - 1) * t ^ (δ - 1 - 1)) t := by
    intro t ht
    exact Real.hasDerivAt_rpow_const (Or.inl (lt_trans hmpos ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (δ - 1))
    (fun t => (δ - 1) * t ^ (δ - 1 - 1)) hlt hcont hdiff
  have hden : ((m : ℝ) + 1) - (m : ℝ) = 1 := by ring
  rw [hden, div_one] at hslope
  have hcm : (m : ℝ) ≤ c := hc.1.le
  have hpow : c ^ (δ - 2) ≤ (m : ℝ) ^ (δ - 2) :=
    Real.rpow_le_rpow_of_nonpos hmpos hcm (by linarith)
  have hsub2 : δ - 1 - 1 = δ - 2 := by ring
  rw [hsub2] at hslope
  have hneg : (m : ℝ) ^ (δ - 1) - ((m : ℝ) + 1) ^ (δ - 1) = (1 - δ) * c ^ (δ - 2) := by
    linarith
  rw [hneg]
  exact mul_le_mul_of_nonneg_left hpow (by linarith)

lemma rpow_le_sub_rpow_div {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (m : ℝ) ^ (δ - 1) ≤ (1 / δ) * ((m : ℝ) ^ δ - ((m - 1 : ℕ) : ℝ) ^ δ) := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
      Real.zero_rpow hδ0.ne', sub_zero, mul_one, one_div]
    exact one_le_inv₀ hδ0 |>.mpr hδ1.le
  · have hm2 : 2 ≤ m := by omega
    have ha_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - 1 by omega)
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      have : m - 1 + 1 = m := by omega
      exact_mod_cast this
    have hlt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by linarith
    have hcont : ContinuousOn (fun t : ℝ => t ^ δ) (Set.Icc ((m - 1 : ℕ) : ℝ) (m : ℝ)) := by
      refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_
      exact (lt_of_lt_of_le ha_pos ht.1).ne'
    have hdiff : ∀ t ∈ Set.Ioo ((m - 1 : ℕ) : ℝ) (m : ℝ),
        HasDerivAt (fun x : ℝ => x ^ δ) (δ * t ^ (δ - 1)) t := by
      intro t ht
      exact Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha_pos ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ δ)
      (fun t => δ * t ^ (δ - 1)) hlt hcont hdiff
    have hden : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by linarith
    rw [hden, div_one] at hslope
    have hcpos : 0 < c := lt_trans ha_pos hc.1
    have hpow : (m : ℝ) ^ (δ - 1) ≤ c ^ (δ - 1) :=
      Real.rpow_le_rpow_of_nonpos hcpos hc.2.le (by linarith)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ0]
    nlinarith

lemma sum_primes_log_div_rpow_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ (1 - δ) ≤
      (Real.log 4 / δ) * (N : ℝ) ^ δ := by
  let θ : ℕ → ℝ := fun m => ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ)
  have hθ0 : θ 0 = 0 := by norm_num [θ, Finset.filter_singleton]
  have hθ_step : ∀ m : ℕ, 1 ≤ m →
      θ m - θ (m - 1) = if m.Prime then Real.log (m : ℝ) else 0 := by
    intro m hm
    have hm1 : m - 1 + 1 = m := by omega
    dsimp only [θ]
    rw [hm1, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.sum_insert (by simp)]
      ring
    · ring
  have hlhs : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ (1 - δ) =
      ∑ m ∈ Finset.Icc 1 N, (θ m - θ (m - 1)) * (m : ℝ) ^ (δ - 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [hθ_step m hm1]
    split_ifs with hp
    · rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      congr 2; ring
    · simp
  rw [hlhs, sum_Icc_abel_sub hN θ hθ0 (fun m => (m : ℝ) ^ (δ - 1))]
  have h1 : θ N * (N : ℝ) ^ (δ - 1) ≤ Real.log 4 * (N : ℝ) ^ δ := by
    have hθN := chebyshev_theta_le N
    have hNpos : (0 : ℝ) < N := by positivity
    have hpow : (N : ℝ) * (N : ℝ) ^ (δ - 1) = (N : ℝ) ^ δ := by
      rw [← Real.rpow_one_add' hNpos.le (by linarith)]
      congr 1; ring
    calc θ N * (N : ℝ) ^ (δ - 1)
        ≤ ((N : ℝ) * Real.log 4) * (N : ℝ) ^ (δ - 1) :=
          mul_le_mul_of_nonneg_right hθN (Real.rpow_nonneg hNpos.le _)
      _ = Real.log 4 * ((N : ℝ) * (N : ℝ) ^ (δ - 1)) := by ring
      _ = Real.log 4 * (N : ℝ) ^ δ := by rw [hpow]
  have h2 : - ∑ m ∈ Finset.Icc 1 (N - 1), θ m * (((m + 1 : ℕ) : ℝ) ^ (δ - 1) - (m : ℝ) ^ (δ - 1)) ≤
      (Real.log 4 * (1 - δ) / δ) * (N : ℝ) ^ δ := by
    rw [← Finset.sum_neg_distrib]
    have hterm : ∀ m ∈ Finset.Icc 1 (N - 1),
        -(θ m * (((m + 1 : ℕ) : ℝ) ^ (δ - 1) - (m : ℝ) ^ (δ - 1))) ≤
          (Real.log 4 * (1 - δ) / δ) * ((m : ℝ) ^ δ - ((m - 1 : ℕ) : ℝ) ^ δ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmpos : (0 : ℝ) < m := by positivity
      have hdiff_nonneg : 0 ≤ (m : ℝ) ^ (δ - 1) - ((m : ℝ) + 1) ^ (δ - 1) := by
        have := Real.rpow_le_rpow_of_nonpos hmpos (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
          (by linarith : δ - 1 ≤ 0)
        linarith
      have hθm : θ m ≤ (m : ℝ) * Real.log 4 := chebyshev_theta_le m
      have hθm_nonneg : 0 ≤ θ m :=
        Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
      have hmvt := rpow_sub_rpow_le hm1 hδ0 hδ1
      have htele := rpow_le_sub_rpow_div hm1 hδ0 hδ1
      have hpow_eq : (m : ℝ) * (m : ℝ) ^ (δ - 2) = (m : ℝ) ^ (δ - 1) := by
        rw [← Real.rpow_one_add' hmpos.le (by linarith)]
        congr 1; ring
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc -(θ m * (((m + 1 : ℕ) : ℝ) ^ (δ - 1) - (m : ℝ) ^ (δ - 1)))
          = θ m * ((m : ℝ) ^ (δ - 1) - ((m : ℝ) + 1) ^ (δ - 1)) := by push_cast; ring
        _ ≤ ((m : ℝ) * Real.log 4) * ((1 - δ) * (m : ℝ) ^ (δ - 2)) :=
            mul_le_mul hθm hmvt hdiff_nonneg (by positivity)
        _ = (Real.log 4 * (1 - δ)) * ((m : ℝ) * (m : ℝ) ^ (δ - 2)) := by ring
        _ = (Real.log 4 * (1 - δ)) * (m : ℝ) ^ (δ - 1) := by rw [hpow_eq]
        _ ≤ (Real.log 4 * (1 - δ)) * ((1 / δ) * ((m : ℝ) ^ δ - ((m - 1 : ℕ) : ℝ) ^ δ)) :=
            mul_le_mul_of_nonneg_left htele (by nlinarith)
        _ = (Real.log 4 * (1 - δ) / δ) * ((m : ℝ) ^ δ - ((m - 1 : ℕ) : ℝ) ^ δ) := by ring
    calc ∑ m ∈ Finset.Icc 1 (N - 1), -(θ m * (((m + 1 : ℕ) : ℝ) ^ (δ - 1) - (m : ℝ) ^ (δ - 1)))
        ≤ ∑ m ∈ Finset.Icc 1 (N - 1),
            (Real.log 4 * (1 - δ) / δ) * ((m : ℝ) ^ δ - ((m - 1 : ℕ) : ℝ) ^ δ) :=
          Finset.sum_le_sum hterm
      _ = (Real.log 4 * (1 - δ) / δ) *
            ∑ m ∈ Finset.Icc 1 (N - 1), ((m : ℝ) ^ δ - ((m - 1 : ℕ) : ℝ) ^ δ) := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.log 4 * (1 - δ) / δ) * (N : ℝ) ^ δ := by
          have htele_sum : ∑ m ∈ Finset.Icc 1 (N - 1), ((m : ℝ) ^ δ - ((m - 1 : ℕ) : ℝ) ^ δ) =
              ((N - 1 : ℕ) : ℝ) ^ δ := by
            have hAux : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ δ - ((m - 1 : ℕ) : ℝ) ^ δ) =
                (M : ℝ) ^ δ := by
              intro M
              induction M with
              | zero => simp [Real.zero_rpow hδ0.ne']
              | succ k ihk =>
                have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp), ihk]
                simp only [Nat.add_sub_cancel]
                ring
            exact hAux (N - 1)
          rw [htele_sum]
          have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have hcoef : 0 ≤ Real.log 4 * (1 - δ) / δ := by
            exact div_nonneg (mul_nonneg hlog4 (by linarith)) hδ0.le
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le N 1) hδ0.le) hcoef
  have hsum_eq : Real.log 4 * (N : ℝ) ^ δ + (Real.log 4 * (1 - δ) / δ) * (N : ℝ) ^ δ =
      (Real.log 4 / δ) * (N : ℝ) ^ δ := by
    field_simp [hδ0.ne']; ring
  linarith

lemma summable_log_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ s) := by
  let α : ℝ := (s - 1) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hbase : Summable (fun n : ℕ => (1 / α) * ((n : ℝ) ^ (s - α))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by dsimp [α]; linarith : 1 < s - α)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
  · by_cases hn : n = 0
    · subst hn; simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by linarith : s ≠ 0)]
      positivity
    · have hnpos : (0 : ℝ) < n := by positivity
      have hlog := log_le_rpow_div hnpos hα
      calc Real.log (n : ℝ) / (n : ℝ) ^ s
          ≤ ((n : ℝ) ^ α / α) / (n : ℝ) ^ s :=
            div_le_div_of_nonneg_right hlog (Real.rpow_nonneg hnpos.le _)
        _ = (1 / α) * ((n : ℝ) ^ α / (n : ℝ) ^ s) := by ring
        _ = (1 / α) * ((n : ℝ) ^ (s - α))⁻¹ := by
            rw [← Real.rpow_sub hnpos, ← Real.rpow_neg hnpos.le]
            congr 2; ring

/-- Abstract Mertens First Theorem from a Weber ideal-counting error bound `O(m^{1 - δ})`. -/
theorem abstract_mertens_first
    (a : ℕ → ℕ) (I : ℕ → ℕ) (d : ℕ) (κ C δ : ℝ)
    (hd : 1 ≤ d) (hκ : 0 < κ) (hC : 0 ≤ C) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (hI0 : I 0 = 0)
    (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (ha_le : ∀ n, a n ≤ d)
    (ha_supp : ∀ n, a n ≠ 0 → ∃ p f, p.Prime ∧ 1 ≤ f ∧ f ≤ d ∧ n = p ^ f)
    (hweber : ∀ m : ℕ, |(I m : ℝ) - κ * (m : ℝ)| ≤ C * (m : ℝ) ^ (1 - δ))
    (hlog_id : ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 1 N, ((I m : ℝ) - (I (m - 1) : ℝ)) * Real.log (m : ℝ) =
        ∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) *
          (∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (I (N / n ^ k) : ℝ))) :
    ∃ M : ℝ, ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) - Real.log (N : ℝ)| ≤ M := by
  have hI_bound : ∀ m : ℕ, (I m : ℝ) ≤ (κ + C) * (m : ℝ) := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp [hI0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      have hw := (abs_le.mp (hweber m)).2
      have hpow : (m : ℝ) ^ (1 - δ) ≤ (m : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : 1 - δ ≤ 1)
      nlinarith
  -- Step 1: Bound the LHS `∑_{m=1}^N (I m - I (m-1)) log m - κ N log N = O(N)`
  have hlhs_err : ∀ N : ℕ, 1 ≤ N →
      |∑ m ∈ Finset.Icc 1 N, ((I m : ℝ) - (I (m - 1) : ℝ)) * Real.log (m : ℝ) -
          κ * (N : ℝ) * Real.log (N : ℝ)| ≤ (κ + C / δ + C) * (N : ℝ) := by
    intro N hN
    rw [sum_Icc_abel_sub hN (fun m => (I m : ℝ)) (by simp [hI0]) (fun m => Real.log (m : ℝ))]
    have hsplit : (I N : ℝ) * Real.log (N : ℝ) -
        ∑ m ∈ Finset.Icc 1 (N - 1), (I m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) -
        κ * (N : ℝ) * Real.log (N : ℝ) =
        ((I N : ℝ) - κ * (N : ℝ)) * Real.log (N : ℝ) -
          ∑ m ∈ Finset.Icc 1 (N - 1),
            ((I m : ℝ) - κ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) -
          κ * ∑ m ∈ Finset.Icc 1 (N - 1),
            (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
      rw [Finset.mul_sum]
      simp only [sub_sub]
      rw [← Finset.sum_add_distrib]
      have hcongr : ∑ m ∈ Finset.Icc 1 (N - 1),
          (((I m : ℝ) - κ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) +
            κ * ((m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)))) =
          ∑ m ∈ Finset.Icc 1 (N - 1),
            (I m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) :=
        Finset.sum_congr rfl fun m _ => by ring
      rw [hcongr]; ring
    rw [hsplit]
    have hNpos : (0 : ℝ) < N := by positivity
    have hb1 : |((I N : ℝ) - κ * (N : ℝ)) * Real.log (N : ℝ)| ≤ (C / δ) * (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hN))]
      have hw := hweber N
      have hlog := log_le_rpow_div hNpos hδ0
      have hmul : (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]
        simp
      calc |(I N : ℝ) - κ * (N : ℝ)| * Real.log (N : ℝ)
          ≤ (C * (N : ℝ) ^ (1 - δ)) * ((N : ℝ) ^ δ / δ) :=
            mul_le_mul hw hlog (Real.log_nonneg (by exact_mod_cast hN)) (by positivity)
        _ = (C / δ) * ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ) := by ring
        _ = (C / δ) * (N : ℝ) := by rw [hmul]
    have hb2 : |∑ m ∈ Finset.Icc 1 (N - 1),
        ((I m : ℝ) - κ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))| ≤ C * (N : ℝ) := by
      calc |∑ m ∈ Finset.Icc 1 (N - 1),
              ((I m : ℝ) - κ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))|
          ≤ ∑ m ∈ Finset.Icc 1 (N - 1),
              |((I m : ℝ) - κ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc 1 (N - 1), C := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmpos : (0 : ℝ) < m := by positivity
            have hlog := log_sub_log_le_inv hm1
            rw [abs_mul, Nat.cast_add, Nat.cast_one, abs_of_nonneg hlog.1]
            have hpow : (m : ℝ) ^ (1 - δ) ≤ (m : ℝ) := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)
                (by linarith : 1 - δ ≤ 1)
            calc |(I m : ℝ) - κ * (m : ℝ)| * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ))
                ≤ (C * (m : ℝ) ^ (1 - δ)) * (1 / (m : ℝ)) :=
                  mul_le_mul (hweber m) hlog.2 hlog.1 (by positivity)
              _ ≤ (C * (m : ℝ)) * (1 / (m : ℝ)) := by gcongr
              _ = C := by field_simp [hmpos.ne']
        _ = ((N - 1 : ℕ) : ℝ) * C := by simp
        _ ≤ (N : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) hC
        _ = C * (N : ℝ) := mul_comm _ _
    have hb3 : |κ * ∑ m ∈ Finset.Icc 1 (N - 1),
        (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))| ≤ κ * (N : ℝ) := by
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (N - 1),
          (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) :=
        Finset.sum_nonneg fun m hm => by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          rw [Nat.cast_add, Nat.cast_one]
          exact mul_nonneg (by positivity) (log_sub_log_le_inv hm1).1
      rw [abs_of_nonneg (mul_nonneg hκ.le hsum_nn)]
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      calc ∑ m ∈ Finset.Icc 1 (N - 1), (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))
          ≤ ∑ m ∈ Finset.Icc 1 (N - 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmpos : (0 : ℝ) < m := by positivity
            rw [Nat.cast_add, Nat.cast_one]
            calc (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ))
                ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left (log_sub_log_le_inv hm1).2 hmpos.le
              _ = 1 := by field_simp [hmpos.ne']
        _ = ((N - 1 : ℕ) : ℝ) := by simp
        _ ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have htri : ∀ x y z : ℝ, |x - y - z| ≤ |x| + |y| + |z| := fun x y z => by
      calc |x - y - z| ≤ |x - y| + |z| := abs_sub _ _
        _ ≤ |x| + |y| + |z| := by linarith [abs_sub x y]
    calc |((I N : ℝ) - κ * (N : ℝ)) * Real.log (N : ℝ) -
            ∑ m ∈ Finset.Icc 1 (N - 1),
              ((I m : ℝ) - κ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) -
            κ * ∑ m ∈ Finset.Icc 1 (N - 1),
              (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))|
        ≤ |((I N : ℝ) - κ * (N : ℝ)) * Real.log (N : ℝ)| +
            |∑ m ∈ Finset.Icc 1 (N - 1),
              ((I m : ℝ) - κ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))| +
            |κ * ∑ m ∈ Finset.Icc 1 (N - 1),
              (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))| := htri _ _ _
      _ ≤ (C / δ) * (N : ℝ) + C * (N : ℝ) + κ * (N : ℝ) := by linarith
      _ = (κ + C / δ + C) * (N : ℝ) := by ring
  -- Step 2: Uniform bound for higher prime powers `n = p^f` with `f ≥ 2`
  let S_log2 : ℝ := ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℝ)
  let S_log43 : ℝ := ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 3)
  have hsum_log2 : Summable (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℝ)) :=
    summable_log_div_rpow (by norm_num)
  have hsum_log43 : Summable (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ((4 : ℝ) / 3)) :=
    summable_log_div_rpow (by norm_num)
  have hS43_nn : 0 ≤ S_log43 := tsum_nonneg fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hS2_nn : 0 ≤ S_log2 := tsum_nonneg fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hnonprime_rpow : ∀ N : ℕ,
      ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n.Prime),
        (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) ≤
        (d : ℝ) ^ 3 * S_log43 := by
    intro N
    let S_np := (Finset.Icc 2 N).filter (fun n => ¬ n.Prime ∧ a n ≠ 0)
    have hfilter_eq : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n.Prime),
        (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) =
        ∑ n ∈ S_np, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) := by
      symm
      refine Finset.sum_subset (fun n hn => by
        simp only [S_np, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩) (fun n hn hns => ?_)
      simp only [S_np, Finset.mem_filter] at hn hns
      have ha0' : a n = 0 := by tauto
      simp [ha0']
    rw [hfilter_eq]
    have hsub : S_np ⊆ (Finset.Icc 2 N ×ˢ Finset.Icc 2 d).image (fun pf => pf.1 ^ pf.2) := by
      intro n hn
      simp only [S_np, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨p, f, hp, hf1, hfd, rfl⟩ := ha_supp n hn.2.2
      have hf2 : 2 ≤ f := by
        by_contra hlt
        have hf_eq : f = 1 := by omega
        subst hf_eq; simp at hn; exact hn.2.1 hp
      have hpN : p ≤ N := le_trans (Nat.le_self_pow (by omega) p) hn.1.2
      exact Finset.mem_image.mpr ⟨(p, f), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpN⟩, Finset.mem_Icc.mpr ⟨hf2, hfd⟩⟩, rfl⟩
    have hnn : ∀ n : ℕ, 0 ≤ (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) := fun n => by
      by_cases hn : n = 0
      · subst hn; simp
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)))
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    calc ∑ n ∈ S_np, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ)
        ≤ ∑ n ∈ (Finset.Icc 2 N ×ˢ Finset.Icc 2 d).image (fun pf => pf.1 ^ pf.2),
            (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hnn n
      _ ≤ ∑ pf ∈ Finset.Icc 2 N ×ˢ Finset.Icc 2 d,
            (a (pf.1 ^ pf.2) : ℝ) * Real.log ((pf.1 ^ pf.2 : ℕ) : ℝ) /
              ((pf.1 ^ pf.2 : ℕ) : ℝ) ^ (1 - δ) :=
          Finset.sum_image_le_of_nonneg fun _ _ => hnn _
      _ ≤ ∑ pf ∈ Finset.Icc 2 N ×ˢ Finset.Icc 2 d,
            ((d : ℝ) ^ 2) * (Real.log (pf.1 : ℝ) / (pf.1 : ℝ) ^ ((4 : ℝ) / 3)) := by
          refine Finset.sum_le_sum fun pf hpf => ?_
          simp only [Finset.mem_product, Finset.mem_Icc] at hpf
          have hp1 : (1 : ℝ) ≤ pf.1 := by exact_mod_cast (by omega : 1 ≤ pf.1)
          have hppos : (0 : ℝ) < pf.1 := by positivity
          have ha_d : (a (pf.1 ^ pf.2) : ℝ) ≤ d := by exact_mod_cast ha_le _
          have hf_d : (pf.2 : ℝ) ≤ d := by exact_mod_cast hpf.2.2
          have hexp : (4 : ℝ) / 3 ≤ (pf.2 : ℝ) * (1 - δ) := by
            have hf2 : (2 : ℝ) ≤ pf.2 := by exact_mod_cast hpf.2.1
            nlinarith
          have hpow_ge : (pf.1 : ℝ) ^ ((4 : ℝ) / 3) ≤ ((pf.1 ^ pf.2 : ℕ) : ℝ) ^ (1 - δ) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hppos.le]
            exact Real.rpow_le_rpow_of_exponent_le hp1 hexp
          have hlog_pow : Real.log ((pf.1 ^ pf.2 : ℕ) : ℝ) = (pf.2 : ℝ) * Real.log (pf.1 : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow]
          rw [hlog_pow]
          have hlog_nn : 0 ≤ Real.log (pf.1 : ℝ) := Real.log_nonneg hp1
          calc (a (pf.1 ^ pf.2) : ℝ) * ((pf.2 : ℝ) * Real.log (pf.1 : ℝ)) /
                  ((pf.1 ^ pf.2 : ℕ) : ℝ) ^ (1 - δ)
              ≤ (d : ℝ) * ((d : ℝ) * Real.log (pf.1 : ℝ)) / (pf.1 : ℝ) ^ ((4 : ℝ) / 3) := by
                refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hppos _) hpow_ge
                gcongr
            _ = (d : ℝ) ^ 2 * (Real.log (pf.1 : ℝ) / (pf.1 : ℝ) ^ ((4 : ℝ) / 3)) := by ring
      _ = ∑ f ∈ Finset.Icc 2 d, ∑ p ∈ Finset.Icc 2 N,
            (d : ℝ) ^ 2 * (Real.log (p : ℝ) / (p : ℝ) ^ ((4 : ℝ) / 3)) := by
          rw [Finset.sum_product_right]
      _ ≤ ∑ _f ∈ Finset.Icc 2 d, (d : ℝ) ^ 2 * S_log43 := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsum_log43.sum_le_tsum (Finset.Icc 2 N) fun n _ => by
            by_cases hn : n = 0
            · subst hn; simp
            · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
                (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ ≤ (d : ℝ) ^ 3 * S_log43 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.Icc 2 d).card : ℝ) ≤ d := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : d + 1 - 2 ≤ d)
          nlinarith [mul_le_mul_of_nonneg_right hcard (mul_nonneg (sq_nonneg (d : ℝ)) hS43_nn)]
  -- Step 3: Bound `∑_{n=2}^N a(n) log n / n^{1-δ} ≤ C_err * N^δ` and `∑_{n=2}^N a(n) log n ≤ C_log * N`
  have hsum_a_rpow : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) ≤
        ((d : ℝ) * (Real.log 4 / δ) + (d : ℝ) ^ 3 * S_log43) * (N : ℝ) ^ δ := by
    intro N hN
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) Nat.Prime]
    have hprime_part :
        ∑ n ∈ (Finset.Icc 2 N).filter Nat.Prime,
          (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) ≤
          (d : ℝ) * ((Real.log 4 / δ) * (N : ℝ) ^ δ) := by
      have hsub : (Finset.Icc 2 N).filter Nat.Prime ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      calc ∑ n ∈ (Finset.Icc 2 N).filter Nat.Prime,
              (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ)
          ≤ ∑ n ∈ (Finset.Icc 2 N).filter Nat.Prime,
              (d : ℝ) * (Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
            have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast ha_le n) hlog_nn)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = (d : ℝ) * ∑ n ∈ (Finset.Icc 2 N).filter Nat.Prime,
              Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) := by rw [← Finset.mul_sum]
        _ ≤ (d : ℝ) * ∑ n ∈ (Finset.Icc 1 N).filter Nat.Prime,
              Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn1))
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ ≤ (d : ℝ) * ((Real.log 4 / δ) * (N : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left (sum_primes_log_div_rpow_le hδ0 (by linarith) N hN)
              (Nat.cast_nonneg d)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ δ :=
      Real.one_le_rpow (by exact_mod_cast hN) hδ0.le
    have hnp := hnonprime_rpow N
    nlinarith [mul_le_mul_of_nonneg_left hN1 (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) 3) hS43_nn)]
  have hsum_a_log : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) ≤
        ((d : ℝ) * (Real.log 4 / δ) + (d : ℝ) ^ 3 * S_log43) * (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by positivity
    have hle : ∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) ≤
        (N : ℝ) ^ (1 - δ) *
          ∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hnpos : (0 : ℝ) < n := by positivity
      have hpow_le : (n : ℝ) ^ (1 - δ) ≤ (N : ℝ) ^ (1 - δ) :=
        Real.rpow_le_rpow hnpos.le hnN (by linarith)
      have hratio : 1 ≤ (N : ℝ) ^ (1 - δ) / (n : ℝ) ^ (1 - δ) :=
        (one_le_div (Real.rpow_pos_of_pos hnpos _)).mpr hpow_le
      have hterm_nn : 0 ≤ (a n : ℝ) * Real.log (n : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1))
      calc (a n : ℝ) * Real.log (n : ℝ)
          = ((a n : ℝ) * Real.log (n : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((a n : ℝ) * Real.log (n : ℝ)) * ((N : ℝ) ^ (1 - δ) / (n : ℝ) ^ (1 - δ)) :=
            mul_le_mul_of_nonneg_left hratio hterm_nn
        _ = (N : ℝ) ^ (1 - δ) * ((a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ)) := by ring
    have hmul : (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; simp
    calc ∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ)
        ≤ (N : ℝ) ^ (1 - δ) *
            (((d : ℝ) * (Real.log 4 / δ) + (d : ℝ) ^ 3 * S_log43) * (N : ℝ) ^ δ) :=
          hle.trans (mul_le_mul_of_nonneg_left (hsum_a_rpow N hN) (Real.rpow_nonneg hNpos.le _))
      _ = ((d : ℝ) * (Real.log 4 / δ) + (d : ℝ) ^ 3 * S_log43) *
            ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ) := by ring
      _ = ((d : ℝ) * (Real.log 4 / δ) + (d : ℝ) ^ 3 * S_log43) * (N : ℝ) := by rw [hmul]
  -- Step 4: Bound RHS minus `κ * N * ∑_{n=2}^N a(n) log n / n`
  let K_err : ℝ := (d : ℝ) * (Real.log 4 / δ) + (d : ℝ) ^ 3 * S_log43
  have hrhs_err : ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) *
          (∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (I (N / n ^ k) : ℝ)) -
        κ * (N : ℝ) * ∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ)| ≤
        ((κ + C) * K_err + 2 * (κ + C) * (d : ℝ) * S_log2) * (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by positivity
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm_bound : ∀ n ∈ Finset.Icc 2 N,
        |(a n : ℝ) * Real.log (n : ℝ) *
            (∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (I (N / n ^ k) : ℝ)) -
          κ * (N : ℝ) * ((a n : ℝ) * Real.log (n : ℝ) / (n : ℝ))| ≤
          κ * ((a n : ℝ) * Real.log (n : ℝ)) +
            C * (N : ℝ) ^ (1 - δ) * ((a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ)) +
            2 * (κ + C) * (d : ℝ) * (N : ℝ) * (Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hnpos : (0 : ℝ) < n := by positivity
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have h1mem : 1 ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N) := by
        simp only [Finset.mem_filter, Finset.mem_Icc, pow_one]; omega
      have hsplit_k : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (I (N / n ^ k) : ℝ) =
          (I (N / n) : ℝ) +
            ∑ k ∈ ((Finset.Icc 1 N).filter (fun k => n ^ k ≤ N)).erase 1, (I (N / n ^ k) : ℝ) := by
        rw [← Finset.add_sum_erase _ _ h1mem, pow_one]
      rw [hsplit_k]
      have hrearr : (a n : ℝ) * Real.log (n : ℝ) *
          ((I (N / n) : ℝ) +
            ∑ k ∈ ((Finset.Icc 1 N).filter (fun k => n ^ k ≤ N)).erase 1, (I (N / n ^ k) : ℝ)) -
          κ * (N : ℝ) * ((a n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) =
          (a n : ℝ) * Real.log (n : ℝ) * ((I (N / n) : ℝ) - κ * ((N : ℝ) / (n : ℝ))) +
          (a n : ℝ) * Real.log (n : ℝ) *
            ∑ k ∈ ((Finset.Icc 1 N).filter (fun k => n ^ k ≤ N)).erase 1, (I (N / n ^ k) : ℝ) := by
        ring
      rw [hrearr]
      -- Bound first term: |I(N/n) - κ*(N/n)| ≤ κ + C*(N/n)^(1-δ)
      have hpart1 : |(I (N / n) : ℝ) - κ * ((N : ℝ) / (n : ℝ))| ≤
          κ + C * (N : ℝ) ^ (1 - δ) / (n : ℝ) ^ (1 - δ) := by
        have hdiv_le : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / (n : ℝ) := Nat.cast_div_le
        have hdiv_ge : (N : ℝ) / (n : ℝ) - 1 ≤ ((N / n : ℕ) : ℝ) := by
          have hrem : N < (N / n + 1) * n := by
            have := Nat.div_add_mod N n
            have := Nat.mod_lt N (by omega : 0 < n)
            nlinarith
          have hremR : (N : ℝ) < (((N / n : ℕ) : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hrem
          have hdivR : (N : ℝ) / (n : ℝ) < ((N / n : ℕ) : ℝ) + 1 := (div_lt_iff₀ hnpos).mpr hremR
          linarith
        have h1 : |(I (N / n) : ℝ) - κ * ((N / n : ℕ) : ℝ)| ≤
            C * (N : ℝ) ^ (1 - δ) / (n : ℝ) ^ (1 - δ) := by
          calc |(I (N / n) : ℝ) - κ * ((N / n : ℕ) : ℝ)|
              ≤ C * ((N / n : ℕ) : ℝ) ^ (1 - δ) := hweber (N / n)
            _ ≤ C * ((N : ℝ) / (n : ℝ)) ^ (1 - δ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le (by linarith)) hC
            _ = C * (N : ℝ) ^ (1 - δ) / (n : ℝ) ^ (1 - δ) := by
                rw [Real.div_rpow hNpos.le hnpos.le, mul_div_assoc]
        have h2 : |κ * ((N / n : ℕ) : ℝ) - κ * ((N : ℝ) / (n : ℝ))| ≤ κ := by
          rw [← mul_sub, abs_mul, abs_of_pos hκ]
          have : |((N / n : ℕ) : ℝ) - (N : ℝ) / (n : ℝ)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          nlinarith
        calc |(I (N / n) : ℝ) - κ * ((N : ℝ) / (n : ℝ))|
            = |((I (N / n) : ℝ) - κ * ((N / n : ℕ) : ℝ)) +
                (κ * ((N / n : ℕ) : ℝ) - κ * ((N : ℝ) / (n : ℝ)))| := by ring_nf
          _ ≤ |(I (N / n) : ℝ) - κ * ((N / n : ℕ) : ℝ)| +
                |κ * ((N / n : ℕ) : ℝ) - κ * ((N : ℝ) / (n : ℝ))| := abs_add_le _ _
          _ ≤ κ + C * (N : ℝ) ^ (1 - δ) / (n : ℝ) ^ (1 - δ) := by linarith
      -- Bound second term: k ≥ 2 geometric series ≤ 2 / n^2
      have hpart2 : ∑ k ∈ ((Finset.Icc 1 N).filter (fun k => n ^ k ≤ N)).erase 1, (I (N / n ^ k) : ℝ) ≤
          2 * (κ + C) * (N : ℝ) / (n : ℝ) ^ 2 := by
        have hsub : ((Finset.Icc 1 N).filter (fun k => n ^ k ≤ N)).erase 1 ⊆ Finset.Icc 2 N := by
          intro k hk
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          omega
        have hgeom : ∑ k ∈ Finset.Icc 2 N, ((n : ℝ) ^ k)⁻¹ ≤ 2 / (n : ℝ) ^ 2 := by
          have hinv_lt : ((n : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
          have hsub_ge : (1 : ℝ) - (n : ℝ)⁻¹ ≥ 1 / 2 := by
            have : (n : ℝ)⁻¹ ≤ 1 / 2 := by
              simpa only [one_div] using one_div_le_one_div_of_le
                (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)
            linarith
          have hAux : ∀ M : ℕ, ∑ k ∈ Finset.Icc 2 M, ((n : ℝ) ^ k)⁻¹ ≤ 2 / (n : ℝ) ^ 2 := by
            intro M
            have hshift : ∑ k ∈ Finset.Icc 2 M, ((n : ℝ) ^ k)⁻¹ =
                ((n : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (M - 1), ((n : ℝ)⁻¹) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_nbij (fun k => k - 2) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
              · intro k₁ hk₁ k₂ hk₂ heq
                simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
                dsimp only at heq
                omega
              · intro j hj
                simp only [Finset.mem_coe, Finset.mem_range] at hj
                exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
              · intro k hk
                have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
                have heq : k = 2 + (k - 2) := by omega
                conv_lhs => rw [heq, pow_add, mul_inv]
                rw [inv_pow]
            rw [hshift, geom_sum_eq hinv_lt.ne]
            have hnum : (n : ℝ)⁻¹ ^ (M - 1) - 1 ≤ 0 := by
              have : (n : ℝ)⁻¹ ^ (M - 1) ≤ 1 := pow_le_one₀ (by positivity) hinv_lt.le
              linarith
            have hfrac : ((n : ℝ)⁻¹ ^ (M - 1) - 1) / ((n : ℝ)⁻¹ - 1) ≤ 2 := by
              rw [show ((n : ℝ)⁻¹ ^ (M - 1) - 1) / ((n : ℝ)⁻¹ - 1) =
                  (1 - (n : ℝ)⁻¹ ^ (M - 1)) / (1 - (n : ℝ)⁻¹) by
                convert neg_div_neg_eq (1 - (n : ℝ)⁻¹ ^ (M - 1)) (1 - (n : ℝ)⁻¹) using 1 <;> ring]
              rw [div_le_iff₀ (by linarith)]
              have : 0 ≤ (n : ℝ)⁻¹ ^ (M - 1) := by positivity
              linarith
            calc ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ ^ (M - 1) - 1) / ((n : ℝ)⁻¹ - 1))
                ≤ ((n : ℝ) ^ 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left hfrac (by positivity)
              _ = 2 / (n : ℝ) ^ 2 := by ring
          exact hAux N
        calc ∑ k ∈ ((Finset.Icc 1 N).filter (fun k => n ^ k ≤ N)).erase 1, (I (N / n ^ k) : ℝ)
            ≤ ∑ k ∈ Finset.Icc 2 N, (I (N / n ^ k) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
          _ ≤ ∑ k ∈ Finset.Icc 2 N, (κ + C) * (N : ℝ) * ((n : ℝ) ^ k)⁻¹ := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hdiv : ((N / n ^ k : ℕ) : ℝ) ≤ (N : ℝ) / ((n ^ k : ℕ) : ℝ) := Nat.cast_div_le
              calc (I (N / n ^ k) : ℝ)
                  ≤ (κ + C) * ((N / n ^ k : ℕ) : ℝ) := hI_bound _
                _ ≤ (κ + C) * ((N : ℝ) / ((n ^ k : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left hdiv (by linarith)
                _ = (κ + C) * (N : ℝ) * ((n : ℝ) ^ k)⁻¹ := by
                    rw [Nat.cast_pow, div_eq_mul_inv, mul_assoc]
          _ = (κ + C) * (N : ℝ) * ∑ k ∈ Finset.Icc 2 N, ((n : ℝ) ^ k)⁻¹ := by
              rw [← Finset.mul_sum]
          _ ≤ (κ + C) * (N : ℝ) * (2 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = 2 * (κ + C) * (N : ℝ) / (n : ℝ) ^ 2 := by ring
      have hterm_nn : 0 ≤ (a n : ℝ) * Real.log (n : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlog_nn
      have hsum2_nn : 0 ≤ ∑ k ∈ ((Finset.Icc 1 N).filter (fun k => n ^ k ≤ N)).erase 1, (I (N / n ^ k) : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have ha_d : (a n : ℝ) ≤ d := by exact_mod_cast ha_le n
      have hpow2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := by norm_cast
      calc |(a n : ℝ) * Real.log (n : ℝ) * ((I (N / n) : ℝ) - κ * ((N : ℝ) / (n : ℝ))) +
              (a n : ℝ) * Real.log (n : ℝ) *
                ∑ k ∈ ((Finset.Icc 1 N).filter (fun k => n ^ k ≤ N)).erase 1, (I (N / n ^ k) : ℝ)|
          ≤ |(a n : ℝ) * Real.log (n : ℝ) * ((I (N / n) : ℝ) - κ * ((N : ℝ) / (n : ℝ)))| +
            |(a n : ℝ) * Real.log (n : ℝ) *
              ∑ k ∈ ((Finset.Icc 1 N).filter (fun k => n ^ k ≤ N)).erase 1, (I (N / n ^ k) : ℝ)| :=
            abs_add_le _ _
        _ = (a n : ℝ) * Real.log (n : ℝ) * |(I (N / n) : ℝ) - κ * ((N : ℝ) / (n : ℝ))| +
            (a n : ℝ) * Real.log (n : ℝ) *
              ∑ k ∈ ((Finset.Icc 1 N).filter (fun k => n ^ k ≤ N)).erase 1, (I (N / n ^ k) : ℝ) := by
            rw [abs_mul, abs_of_nonneg hterm_nn, abs_of_nonneg (mul_nonneg hterm_nn hsum2_nn)]
        _ ≤ (a n : ℝ) * Real.log (n : ℝ) * (κ + C * (N : ℝ) ^ (1 - δ) / (n : ℝ) ^ (1 - δ)) +
            (d : ℝ) * Real.log (n : ℝ) * (2 * (κ + C) * (N : ℝ) / (n : ℝ) ^ 2) := by
            gcongr
        _ = κ * ((a n : ℝ) * Real.log (n : ℝ)) +
            C * (N : ℝ) ^ (1 - δ) * ((a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ)) +
            2 * (κ + C) * (d : ℝ) * (N : ℝ) * (Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℝ)) := by
            rw [hpow2]; ring
    calc |∑ n ∈ Finset.Icc 2 N,
            ((a n : ℝ) * Real.log (n : ℝ) *
                (∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (I (N / n ^ k) : ℝ)) -
              κ * (N : ℝ) * ((a n : ℝ) * Real.log (n : ℝ) / (n : ℝ)))|
        ≤ ∑ n ∈ Finset.Icc 2 N,
            |(a n : ℝ) * Real.log (n : ℝ) *
                (∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (I (N / n ^ k) : ℝ)) -
              κ * (N : ℝ) * ((a n : ℝ) * Real.log (n : ℝ) / (n : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 2 N,
            (κ * ((a n : ℝ) * Real.log (n : ℝ)) +
              C * (N : ℝ) ^ (1 - δ) * ((a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ)) +
              2 * (κ + C) * (d : ℝ) * (N : ℝ) * (Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℝ))) :=
          Finset.sum_le_sum hterm_bound
      _ = κ * ∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) +
          C * (N : ℝ) ^ (1 - δ) *
            ∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 - δ) +
          2 * (κ + C) * (d : ℝ) * (N : ℝ) *
            ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ κ * (K_err * (N : ℝ)) +
          C * (N : ℝ) ^ (1 - δ) * (K_err * (N : ℝ) ^ δ) +
          2 * (κ + C) * (d : ℝ) * (N : ℝ) * S_log2 := by
          have h1 := hsum_a_log N hN
          have h2 := hsum_a_rpow N hN
          have h3 : ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / (n : ℝ) ^ (2 : ℝ) ≤ S_log2 :=
            hsum_log2.sum_le_tsum (Finset.Icc 2 N) fun n _ => by
              by_cases hn : n = 0
              · subst hn; simp
              · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
                  (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          have hC_nn : 0 ≤ C * (N : ℝ) ^ (1 - δ) := mul_nonneg hC (Real.rpow_nonneg hNpos.le _)
          have h2d_nn : 0 ≤ 2 * (κ + C) * (d : ℝ) * (N : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left h1 hκ.le,
                    mul_le_mul_of_nonneg_left h2 hC_nn,
                    mul_le_mul_of_nonneg_left h3 h2d_nn]
      _ = ((κ + C) * K_err + 2 * (κ + C) * (d : ℝ) * S_log2) * (N : ℝ) := by
          have hmul : (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ = (N : ℝ) := by
            rw [← Real.rpow_add hNpos]; simp
          calc κ * (K_err * (N : ℝ)) + C * (N : ℝ) ^ (1 - δ) * (K_err * (N : ℝ) ^ δ) +
                  2 * (κ + C) * (d : ℝ) * (N : ℝ) * S_log2
              = κ * K_err * (N : ℝ) + C * K_err * ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ) +
                  2 * (κ + C) * (d : ℝ) * S_log2 * (N : ℝ) := by ring
            _ = ((κ + C) * K_err + 2 * (κ + C) * (d : ℝ) * S_log2) * (N : ℝ) := by
                rw [hmul]; ring
  -- Step 5: Combine LHS and RHS and divide by `κ * N`
  let M : ℝ := ((κ + C / δ + C) + ((κ + C) * K_err + 2 * (κ + C) * (d : ℝ) * S_log2)) / κ
  refine ⟨M, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by positivity
  have hκN : 0 < κ * (N : ℝ) := mul_pos hκ hNpos
  have hid := hlog_id N hN
  have hL := hlhs_err N hN
  have hR := hrhs_err N hN
  rw [hid] at hL
  have hcomb : |κ * (N : ℝ) * (∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) -
      Real.log (N : ℝ))| ≤
      ((κ + C / δ + C) + ((κ + C) * K_err + 2 * (κ + C) * (d : ℝ) * S_log2)) * (N : ℝ) := by
    have heq : κ * (N : ℝ) * (∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) -
        Real.log (N : ℝ)) =
        (∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) *
            (∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (I (N / n ^ k) : ℝ)) -
          κ * (N : ℝ) * Real.log (N : ℝ)) -
        (∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) *
            (∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (I (N / n ^ k) : ℝ)) -
          κ * (N : ℝ) * ∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by nlinarith only [hL, hR])
  rw [abs_mul, abs_of_pos hκN] at hcomb
  calc |∑ n ∈ Finset.Icc 2 N, (a n : ℝ) * Real.log (n : ℝ) / (n : ℝ) - Real.log (N : ℝ)|
      ≤ (((κ + C / δ + C) + ((κ + C) * K_err + 2 * (κ + C) * (d : ℝ) * S_log2)) * (N : ℝ)) /
          (κ * (N : ℝ)) := (le_div_iff₀ hκN).mpr (by linarith)
    _ = M := by
        simp only [M]
        field_simp [hκ.ne', hNpos.ne']

/-- Mertens First Theorem for `ℚ`: `∑_{p ≤ N} log p / p = log N + O(1)`. -/
theorem mertens_first_rat :
    ∃ M : ℝ, ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Finset.Icc 2 N,
          ((if n.Prime then (1 : ℕ) else 0 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) -
        Real.log (N : ℝ)| ≤ M := by
  refine abstract_mertens_first (fun n => if n.Prime then 1 else 0) (fun m => m) 1 1 0 (1 / 3)
    le_rfl zero_lt_one le_rfl (by norm_num) le_rfl rfl (by decide) (by decide)
    (fun n => by split_ifs <;> omega)
    (fun n hn => by
      have hp : n.Prime := by by_contra h; simp [h] at hn
      exact ⟨n, 1, hp, le_rfl, le_rfl, (pow_one n).symm⟩)
    (fun m => by simp)
    (fun N hN => ?_)
  -- Prove `∑_{m=1}^N log m = ∑_{p ≤ N} log p * ∑_{k ≥ 1, p^k ≤ N} (N / p^k)`
  have hlhs : ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) - ((m - 1 : ℕ) : ℝ)) * Real.log (m : ℝ) =
      ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hsub : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
      have : m - 1 + 1 = m := by omega
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
      linarith
    rw [hsub, one_mul]
  rw [hlhs]
  have hlog_fac : ∀ m ∈ Finset.Icc 1 N,
      Real.log (m : ℝ) =
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          Real.log (p : ℝ) *
            (((Finset.Icc 1 N).filter (fun k => p ^ k ∣ m)).card : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hm0 : m ≠ 0 := by omega
    have hfact := Nat.factorization_prod_pow_eq_self hm0
    have hlog_m : Real.log (m : ℝ) =
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      conv_lhs => rw [← hfact]
      rw [Finsupp.prod, Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp_pr.ne_zero)
    rw [hlog_m]
    have hsub : m.primeFactors ⊆ (Finset.Icc 2 N).filter Nat.Prime := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le,
        (Nat.le_of_dvd (by omega) hdvd).trans hmN⟩, hpr⟩
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hcard : ((Finset.Icc 1 N).filter (fun k => p ^ k ∣ m)).card = m.factorization p := by
        have hset : (Finset.Icc 1 N).filter (fun k => p ^ k ∣ m) =
            Finset.Icc 1 (m.factorization p) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc]
          rw [hpr.pow_dvd_iff_le_factorization hm0]
          constructor
          · rintro ⟨⟨hk1, _⟩, hkle⟩; exact ⟨hk1, hkle⟩
          · rintro ⟨hk1, hkle⟩
            refine ⟨⟨hk1, ?_⟩, hkle⟩
            have hpow_le : p ^ k ≤ m := Nat.le_of_dvd (by omega)
              ((hpr.pow_dvd_iff_le_factorization hm0).mpr hkle)
            have hk_le_pow : k ≤ p ^ k := le_trans (Nat.lt_two_pow_self.le)
              (Nat.pow_le_pow_left hpr.two_le k)
            omega
        rw [hset, Nat.card_Icc]; omega
      rw [hcard, mul_comm]
    · intro p _ hnot
      have hfac0 : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
      simp [hfac0]
  calc ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ)
      = ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          Real.log (p : ℝ) * (((Finset.Icc 1 N).filter (fun k => p ^ k ∣ m)).card : ℝ) :=
        Finset.sum_congr rfl hlog_fac
    _ = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          Real.log (p : ℝ) *
            ∑ m ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun k => p ^ k ∣ m)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          Real.log (p : ℝ) *
            ∑ k ∈ (Finset.Icc 1 N).filter (fun k => p ^ k ≤ N), ((N / p ^ k : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        congr 1
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have hswap : ∑ m ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun k => p ^ k ∣ m)).card : ℝ) =
            ∑ k ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun m => p ^ k ∣ m)).card : ℝ) := by
          simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          exact Finset.sum_comm
        rw [hswap]
        have hzero : ∀ k ∈ Finset.Icc 1 N, ¬ p ^ k ≤ N →
            (((Finset.Icc 1 N).filter (fun m => p ^ k ∣ m)).card : ℝ) = 0 := by
          intro k _ hnot
          have hemp : (Finset.Icc 1 N).filter (fun m => p ^ k ∣ m) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro m hm hdvd
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
            exact hnot ((Nat.le_of_dvd (by omega) hdvd).trans hmN)
          simp [hemp]
        rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hnk =>
          hzero k hk (by simp only [Finset.mem_filter, hk, true_and] at hnk; exact hnk))]
        refine Finset.sum_congr rfl fun k hk => ?_
        congr 1
        have hd_pos : 0 < p ^ k := pow_pos hpr.pos k
        rw [show N / p ^ k = (Finset.Icc 1 (N / p ^ k)).card by simp]
        refine Finset.card_bij (fun m _ => m / p ^ k) ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          rcases hm.2 with ⟨q, rfl⟩
          rw [Nat.mul_div_cancel_left _ hd_pos]
          refine ⟨?_, ?_⟩
          · by_contra h0
            have hq0 : q = 0 := by omega
            simp [hq0] at hm
          · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
        · intro m₁ hm₁ m₂ hm₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
          rw [← Nat.mul_div_cancel' hm₁.2, ← Nat.mul_div_cancel' hm₂.2, heq]
        · intro q hq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hq
          refine ⟨p ^ k * q, ?_, Nat.mul_div_cancel_left q hd_pos⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨Nat.mul_pos hd_pos (by omega), ?_⟩, dvd_mul_right _ _⟩
          simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd_pos).mp hq.2
    _ = ∑ n ∈ Finset.Icc 2 N,
          ((if n.Prime then (1 : ℕ) else 0 : ℕ) : ℝ) * Real.log (n : ℝ) *
            ∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), ((N / n ^ k : ℕ) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> simp

/-- Convergence of `∑_{n=2}^N b(n) / log n` whenever `∑_{n=2}^N b(n)` is uniformly bounded. -/
theorem tendsto_div_log_of_bounded_partial_sums (b : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ N : ℕ, 2 ≤ N → |∑ n ∈ Finset.Icc 2 N, b n| ≤ M) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N, b n / Real.log (n : ℝ)) atTop (𝓝 L) := by
  let D : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 2 n, b k
  let term : ℕ → ℝ := fun n =>
    if 2 ≤ n then D n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) else 0
  have hterm_summable : Summable term := by
    have hdiff_nn : ∀ n : ℕ, 2 ≤ n →
        0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
      intro n hn
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
      have := one_div_le_one_div_of_le hlog_pos hle
      linarith
    have hnorm_sum : Summable (fun n : ℕ => |term n|) := by
      refine summable_of_sum_range_le (c := M / Real.log 2) (fun n => abs_nonneg _) (fun K => ?_)
      have htele : ∀ K : ℕ, ∑ n ∈ Finset.range K,
          (if 2 ≤ n then 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) else 0) ≤
          1 / Real.log 2 := by
        intro K
        by_cases hK : K ≤ 2
        · have h0 : ∀ n ∈ Finset.range K,
              (if 2 ≤ n then 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) else 0) = 0 := by
            intro n hn; rw [Finset.mem_range] at hn; simp [show ¬ 2 ≤ n by omega]
          rw [Finset.sum_eq_zero h0]
          exact one_div_nonneg.mpr (Real.log_nonneg (by norm_num))
        · have hIcc : ∑ n ∈ Finset.range K,
              (if 2 ≤ n then 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) else 0) =
              ∑ n ∈ Finset.Icc 2 (K - 1),
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
          rw [hIcc]
          have hAux : ∀ m : ℕ, 2 ≤ m →
              ∑ n ∈ Finset.Icc 2 m, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
                1 / Real.log 2 - 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
            intro m hm
            induction m with
            | zero => omega
            | succ k ihk =>
              by_cases hk : k = 1
              · subst hk
                have h22 : Finset.Icc 2 (1 + 1) = {2} := by decide
                rw [h22, Finset.sum_singleton]
                norm_num
              · have hk2 : 2 ≤ k := by omega
                have hIns : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIns, Finset.sum_insert (by simp), ihk hk2]
                ring
          rw [hAux (K - 1) (by omega)]
          have : 0 ≤ 1 / Real.log (((K - 1) + 1 : ℕ) : ℝ) :=
            one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K - 1 + 1)))
          linarith
      calc ∑ n ∈ Finset.range K, |term n|
          ≤ ∑ n ∈ Finset.range K,
              M * (if 2 ≤ n then 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) else 0) := by
            refine Finset.sum_le_sum fun n _ => ?_
            simp only [term]
            split_ifs with hn
            · rw [abs_mul, abs_of_nonneg (hdiff_nn n hn)]
              exact mul_le_mul_of_nonneg_right (hbound n hn) (hdiff_nn n hn)
            · simp
        _ = M * ∑ n ∈ Finset.range K,
              (if 2 ≤ n then 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) else 0) := by
            rw [← Finset.mul_sum]
        _ ≤ M * (1 / Real.log 2) := mul_le_mul_of_nonneg_left (htele K) hM
        _ = M / Real.log 2 := by ring
    exact hnorm_sum.of_abs
  refine ⟨∑' n, term n, ?_⟩
  have h1 : Tendsto (fun N : ℕ => D N / Real.log (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => M / Real.log (N : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))]
      exact div_le_div_of_nonneg_right (hbound N hN)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
    · have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop hlog
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term n) atTop (𝓝 (∑' n, term n)) :=
    hterm_summable.hasSum.tendsto_sum_nat
  have hadd := h1.add h2
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hrange : ∑ n ∈ Finset.range N, term n =
      ∑ n ∈ Finset.Icc 2 (N - 1), D n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    have h0 : ∑ n ∈ Finset.range N, term n =
        ∑ n ∈ (Finset.range N).filter (fun n => 2 ≤ n),
          D n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_filter]
    rw [h0]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hrange]
  symm
  simpa only [D, one_div, div_eq_mul_inv, one_mul] using
    sum_Icc_two_abel hN b (fun n => (Real.log (n : ℝ))⁻¹)

/-! ### Section 4: Elementary Lipschitz-boundary lattice point counting in `ι → ℝ` -/

open scoped Pointwise NNReal

lemma preconnected_inter_frontier_nonempty {E : Type*} [TopologicalSpace E]
    {C U : Set E} (hC : IsPreconnected C) {x y : E}
    (hxC : x ∈ C) (hxU : x ∈ U) (hyC : y ∈ C) (hyU : y ∉ U) :
    (C ∩ frontier U).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcov : C ⊆ interior U ∪ interior Uᶜ := by
    intro z hz
    have hnf : z ∉ frontier U := fun h => by
      have : z ∈ C ∩ frontier U := ⟨hz, h⟩
      rw [hemp] at this; exact this
    rw [frontier, Set.mem_diff, not_and_or, not_not] at hnf
    rcases hnf with hnc | hi
    · right; rwa [interior_compl]
    · left; exact hi
  have hx : (C ∩ interior U).Nonempty := by
    refine ⟨x, hxC, ?_⟩
    rcases hcov hxC with hi | hic
    · exact hi
    · exact absurd hxU (interior_subset hic)
  have hy : (C ∩ interior Uᶜ).Nonempty := by
    refine ⟨y, hyC, ?_⟩
    rcases hcov hyC with hi | hic
    · exact absurd (interior_subset hi) hyU
    · exact hic
  obtain ⟨z, _, hz1, hz2⟩ :=
    hC (interior U) (interior Uᶜ) isOpen_interior isOpen_interior hcov hx hy
  exact interior_subset hz2 (interior_subset hz1)

theorem card_smul_inter_int_sub_volume_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι)
    (S : Set (ι → ℝ)) (hS_bdd : Bornology.IsBounded S) (hS_meas : MeasurableSet S)
    {J : Type*} [Fintype J]
    (f : J → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ))
    (L : ℝ≥0)
    (hf_lip : ∀ j, LipschitzOnWith L (f j) (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1))
    (hfront : frontier S ⊆ ⋃ j : J, f j '' (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      |(Nat.card ((t • S) ∩ Set.range (fun ν : ι → ℤ => fun i => (ν i : ℝ)) : Set (ι → ℝ)) : ℝ) -
        t ^ Fintype.card ι * MeasureTheory.volume.real S| ≤ C * t ^ (Fintype.card ι - 1) := by
  classical
  let d : ℕ := Fintype.card ι
  let k : ℕ := d - 1
  have hk_pos : 1 ≤ k := by omega
  let intCast : (ι → ℤ) → (ι → ℝ) := fun ν i => (ν i : ℝ)
  have hint_inj : Function.Injective intCast := fun ν₁ ν₂ h =>
    funext fun i => Int.cast_injective (congr_fun h i)
  let Q : (ι → ℤ) → Set (ι → ℝ) := fun ν =>
    Set.univ.pi fun i => Set.Ico (ν i : ℝ) ((ν i : ℝ) + 1)
  have hQ_meas : ∀ ν, MeasurableSet (Q ν) := fun ν =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hQ_vol : ∀ ν, MeasureTheory.volume (Q ν) = 1 := fun ν => by
    simp only [Q, MeasureTheory.volume_pi_pi, Real.volume_Ico, add_sub_cancel_left,
      ENNReal.ofReal_one, Finset.prod_const_one]
  have hQ_disj : Set.PairwiseDisjoint (Set.univ : Set (ι → ℤ)) Q := by
    intro ν₁ _ ν₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    have h1 := hx₁ i (Set.mem_univ i)
    have h2 := hx₂ i (Set.mem_univ i)
    have hf1 : ⌊x i⌋ = ν₁ i := Int.floor_eq_iff.mpr h1
    have hf2 : ⌊x i⌋ = ν₂ i := Int.floor_eq_iff.mpr h2
    omega
  have hQ_mem_self : ∀ ν, intCast ν ∈ Q ν := fun ν i _ =>
    ⟨le_rfl, lt_add_one _⟩
  have hQ_preconn : ∀ ν, IsPreconnected (Q ν) := fun ν =>
    (convex_pi fun _ _ => convex_Ico _ _).isPreconnected
  let Cube : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  refine ⟨(Fintype.card J : ℝ) * (3 : ℝ) ^ d * ((L : ℝ) + 2) ^ k, by positivity, fun t ht1 => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  -- Bounded box containing all cubes intersecting `t • S`
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hS_bdd
  let R : ℝ := max (t * max R₀ 0) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have htS_bound : ∀ x ∈ t • S, ∀ i : ι, |x i| ≤ R := by
    rintro x ⟨y, hy, rfl⟩ i
    have hy_norm : ‖y‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hy)
    have hyi : |y i| ≤ R₀ := (norm_le_pi_norm y i).trans hy_norm
    calc |(t • y) i| = t * |y i| := by rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht0]
      _ ≤ t * max R₀ 0 := mul_le_mul_of_nonneg_left (hyi.trans (le_max_left _ _)) ht0.le
      _ ≤ R := le_max_left _ _
  let M : ℤ := ⌈R⌉ + 2
  let Box : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Finset.Icc (-M) M
  have hmem_box : ∀ ν : ι → ℤ, (Q ν ∩ (t • S)).Nonempty → ν ∈ Box := by
    rintro ν ⟨x, hxQ, hxtS⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hxi := htS_bound x hxtS i
    have hQi := hxQ i (Set.mem_univ i)
    have hRceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
    have h1 : (ν i : ℝ) ≤ (M : ℝ) := by
      have : x i ≤ R := (abs_le.mp hxi).2
      have : (M : ℝ) = (⌈R⌉ : ℝ) + 2 := by push_cast [M]; ring
      linarith [hQi.1]
    have h2 : (-M : ℝ) ≤ (ν i : ℝ) := by
      have : -R ≤ x i := (abs_le.mp hxi).1
      have : (M : ℝ) = (⌈R⌉ : ℝ) + 2 := by push_cast [M]; ring
      linarith [hQi.2]
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
  let A_in : Finset (ι → ℤ) := Box.filter (fun ν => Q ν ⊆ t • S)
  let A_pt : Finset (ι → ℤ) := Box.filter (fun ν => intCast ν ∈ t • S)
  let A_hit : Finset (ι → ℤ) := Box.filter (fun ν => (Q ν ∩ (t • S)).Nonempty)
  let A_bd : Finset (ι → ℤ) := Box.filter (fun ν => (Q ν ∩ frontier (t • S)).Nonempty)
  have hsub_in_pt : A_in ⊆ A_pt := by
    intro ν hν
    simp only [A_in, A_pt, Finset.mem_filter] at hν ⊢
    exact ⟨hν.1, hν.2 (hQ_mem_self ν)⟩
  have hsub_pt_hit : A_pt ⊆ A_hit := by
    intro ν hν
    simp only [A_pt, A_hit, Finset.mem_filter] at hν ⊢
    exact ⟨hν.1, ⟨intCast ν, hQ_mem_self ν, hν.2⟩⟩
  have hsub_in_hit : A_in ⊆ A_hit := hsub_in_pt.trans hsub_pt_hit
  have hcard_pt : Nat.card ((t • S) ∩ Set.range intCast : Set (ι → ℝ)) = A_pt.card := by
    have hEquiv : (A_pt : Type _) ≃ ((t • S) ∩ Set.range intCast : Set (ι → ℝ)) :=
      { toFun := fun ν => ⟨intCast ν.1, (Finset.mem_filter.mp ν.2).2, ⟨ν.1, rfl⟩⟩
        invFun := fun x =>
          let ν := Classical.choose x.2.2
          have hν_eq : intCast ν = x.1 := Classical.choose_spec x.2.2
          have hν_in : intCast ν ∈ t • S := hν_eq.symm ▸ x.2.1
          ⟨ν, Finset.mem_filter.mpr ⟨hmem_box ν ⟨intCast ν, hQ_mem_self ν, hν_in⟩, hν_in⟩⟩
        left_inv := fun ν => by
          apply Subtype.ext
          exact hint_inj (Classical.choose_spec (⟨ν.1, rfl⟩ : intCast ν.1 ∈ Set.range intCast))
        right_inv := fun x => by
          apply Subtype.ext
          exact Classical.choose_spec x.2.2 }
    simpa [Nat.card_eq_fintype_card] using (Nat.card_congr hEquiv).symm
  -- Volume sandwiches `A_in.card ≤ vol.real (t • S) ≤ A_hit.card`
  have hvol_in : (A_in.card : ℝ) ≤ MeasureTheory.volume.real (t • S) := by
    have hsub : (⋃ ν ∈ (A_in : Set (ι → ℤ)), Q ν) ⊆ t • S := by
      rintro x ⟨_, ⟨ν, rfl⟩, ⟨_, ⟨hν, rfl⟩, hx⟩⟩
      exact (Finset.mem_filter.mp hν).2 hx
    have hvol_union : MeasureTheory.volume (⋃ ν ∈ (A_in : Set (ι → ℤ)), Q ν) = (A_in.card : ENNReal) := by
      simpa only [Finset.mem_coe, hQ_vol, Finset.sum_const, nsmul_one] using
        (MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) (s := A_in)
          (fun ν₁ _ ν₂ _ hne => hQ_disj (Set.mem_univ ν₁) (Set.mem_univ ν₂) hne)
          (fun ν _ => hQ_meas ν))
    have hlt_top : MeasureTheory.volume (t • S) ≠ ⊤ := by
      have hcov : t • S ⊆ ⋃ ν ∈ (A_hit : Set (ι → ℤ)), Q ν := by
        intro x hx
        let ν : ι → ℤ := fun i => ⌊x i⌋
        have hxQ : x ∈ Q ν := fun i _ => ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
        have hνhit : ν ∈ A_hit := Finset.mem_filter.mpr ⟨hmem_box ν ⟨x, hxQ, hx⟩, ⟨x, hxQ, hx⟩⟩
        exact Set.mem_biUnion hνhit hxQ
      have hvol_hit : MeasureTheory.volume (⋃ ν ∈ (A_hit : Set (ι → ℤ)), Q ν) = (A_hit.card : ENNReal) := by
        simpa only [Finset.mem_coe, hQ_vol, Finset.sum_const, nsmul_one] using
          (MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) (s := A_hit)
            (fun ν₁ _ ν₂ _ hne => hQ_disj (Set.mem_univ ν₁) (Set.mem_univ ν₂) hne)
            (fun ν _ => hQ_meas ν))
      exact ne_top_of_le_ne_top (by rw [hvol_hit]; exact ENNReal.natCast_ne_top _)
        (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hcov)
    have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rw [hvol_union] at hle
    rw [MeasureTheory.measureReal_def]
    simpa using ENNReal.toReal_mono hlt_top hle
  have hvol_hit : MeasureTheory.volume.real (t • S) ≤ (A_hit.card : ℝ) := by
    have hcov : t • S ⊆ ⋃ ν ∈ (A_hit : Set (ι → ℤ)), Q ν := by
      intro x hx
      let ν : ι → ℤ := fun i => ⌊x i⌋
      have hxQ : x ∈ Q ν := fun i _ => ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
      have hνhit : ν ∈ A_hit := Finset.mem_filter.mpr ⟨hmem_box ν ⟨x, hxQ, hx⟩, ⟨x, hxQ, hx⟩⟩
      exact Set.mem_biUnion hνhit hxQ
    have hvol_hit : MeasureTheory.volume (⋃ ν ∈ (A_hit : Set (ι → ℤ)), Q ν) = (A_hit.card : ENNReal) := by
      simpa only [Finset.mem_coe, hQ_vol, Finset.sum_const, nsmul_one] using
        (MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) (s := A_hit)
          (fun ν₁ _ ν₂ _ hne => hQ_disj (Set.mem_univ ν₁) (Set.mem_univ ν₂) hne)
          (fun ν _ => hQ_meas ν))
    have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hcov
    rw [hvol_hit] at hle
    rw [MeasureTheory.measureReal_def]
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle
  have hvol_scale : MeasureTheory.volume.real (t • S) = t ^ d * MeasureTheory.volume.real S := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume ht0.le S,
      Module.finrank_fintype_fun_eq_card, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht0.le _)]
  have hdiff_sub : A_hit \ A_in ⊆ A_bd := by
    intro ν hν
    rw [Finset.mem_sdiff] at hν
    have hhit := Finset.mem_filter.mp hν.1
    have hnotin : ¬ (Q ν ⊆ t • S) := fun hsub =>
      hν.2 (Finset.mem_filter.mpr ⟨hhit.1, hsub⟩)
    obtain ⟨x, hxQ, hxtS⟩ := hhit.2
    obtain ⟨y, hyQ, hytS⟩ := Set.not_subset.mp hnotin
    exact Finset.mem_filter.mpr ⟨hhit.1,
      preconnected_inter_frontier_nonempty (hQ_preconn ν) hxQ hxtS hyQ hytS⟩
  have hcard_in_le_pt : (A_in.card : ℝ) ≤ (A_pt.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub_in_pt)
  have hcard_pt_le_hit : (A_pt.card : ℝ) ≤ (A_hit.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub_pt_hit)
  have herr_le_bd : |(A_pt.card : ℝ) - t ^ d * MeasureTheory.volume.real S| ≤ (A_bd.card : ℝ) := by
    have hsdiff_card : (A_hit.card : ℝ) - (A_in.card : ℝ) = ((A_hit \ A_in).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub_in_hit, Nat.cast_sub (Finset.card_le_card hsub_in_hit)]
    have hbd_ge : ((A_hit \ A_in).card : ℝ) ≤ (A_bd.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hdiff_sub)
    rw [← hvol_scale, abs_le]
    constructor <;> linarith
  -- Bound `A_bd.card` by covering `Cube` with `N^k` subcubes
  let N : ℕ := ⌈t * (L : ℝ)⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ge : t * (L : ℝ) ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hN_le : (N : ℝ) ≤ ((L : ℝ) + 2) * t := by
    have hceil_lt : (⌈t * (L : ℝ)⌉₊ : ℝ) < t * (L : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hNcast : (N : ℝ) = (⌈t * (L : ℝ)⌉₊ : ℝ) + 1 := by simp [N]
    nlinarith
  let center : (Fin k → Fin N) → (Fin k → ℝ) := fun q r => ((q r : ℕ) : ℝ) / (N : ℝ)
  have hcenter_mem : ∀ q, center q ∈ Cube := fun q r _ => by
    refine ⟨by positivity, ?_⟩
    exact (div_le_one hN_real_pos).mpr (by exact_mod_cast (q r).isLt.le)
  let Cand : J × (Fin k → Fin N) → Finset (ι → ℤ) := fun jq =>
    Fintype.piFinset fun i : ι =>
      Finset.Icc (⌊(t • f jq.1 (center jq.2)) i⌋ - 1) (⌊(t • f jq.1 (center jq.2)) i⌋ + 1)
  have hCand_card : ∀ jq, (Cand jq).card = 3 ^ d := fun jq => by
    simp only [Cand, Fintype.card_piFinset]
    have h3 : ∀ i : ι, (Finset.Icc (⌊(t • f jq.1 (center jq.2)) i⌋ - 1)
        (⌊(t • f jq.1 (center jq.2)) i⌋ + 1)).card = 3 := fun i => by
      rw [Int.card_Icc]; omega
    simp_rw [h3]
    simp [d]
  have hbd_cov : A_bd ⊆ (Finset.univ : Finset (J × (Fin k → Fin N))).biUnion Cand := by
    intro ν hν
    obtain ⟨x, hxQ, hxf⟩ := (Finset.mem_filter.mp hν).2
    have hfront_smul : frontier (t • S) = t • frontier S := by
      let h : (ι → ℝ) ≃ₜ (ι → ℝ) := Homeomorph.smulOfNeZero t ht0.ne'
      have h1 : h '' frontier S = frontier (h '' S) := h.image_frontier S
      simpa [h, Set.image_smul] using h1.symm
    rw [hfront_smul] at hxf
    obtain ⟨y, hyf, rfl⟩ := hxf
    have hyu := hfront hyf
    rw [Set.mem_iUnion] at hyu
    obtain ⟨j, u, huCube, rfl⟩ := hyu
    let q : Fin k → Fin N := fun r =>
      ⟨min (N - 1) ⌊u r * (N : ℝ)⌋₊, by omega⟩
    have hdist_u : dist u (center q) ≤ 1 / (N : ℝ) := by
      rw [dist_pi_le_iff (by positivity)]
      intro r
      rw [Real.dist_eq]
      have hur := huCube r (Set.mem_univ r)
      by_cases hlt : u r < 1
      · have hfl_lt : ⌊u r * (N : ℝ)⌋₊ < N := by
          rw [Nat.floor_lt (mul_nonneg hur.1 hN_real_pos.le)]
          nlinarith
        have hqr : (q r : ℕ) = ⌊u r * (N : ℝ)⌋₊ := min_eq_right (by omega)
        have h1 : ((q r : ℕ) : ℝ) ≤ u r * (N : ℝ) := by
          rw [hqr]; exact Nat.floor_le (mul_nonneg hur.1 hN_real_pos.le)
        have h2 : u r * (N : ℝ) < ((q r : ℕ) : ℝ) + 1 := by
          rw [hqr]; exact Nat.lt_floor_add_one _
        rw [abs_le]
        constructor
        · have : ((q r : ℕ) : ℝ) / (N : ℝ) ≤ u r := (div_le_iff₀ hN_real_pos).mpr h1
          linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
        · have : u r - ((q r : ℕ) : ℝ) / (N : ℝ) = (u r * (N : ℝ) - ((q r : ℕ) : ℝ)) / (N : ℝ) := by
            field_simp [hN_real_pos.ne']
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) hN_real_pos.le
      · have hur1 : u r = 1 := le_antisymm hur.2 (not_lt.mp hlt)
        have hfl_eq : ⌊u r * (N : ℝ)⌋₊ = N := by
          rw [hur1, one_mul, Nat.floor_natCast]
        have hqr : (q r : ℕ) = N - 1 := by simp [q, hfl_eq]
        have hcast : ((q r : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [hqr, Nat.cast_sub hN_pos, Nat.cast_one]
        have hsub : u r - center q r = 1 / (N : ℝ) := by
          simp only [center, hur1, hcast]
          field_simp [hN_real_pos.ne']; ring
        rw [hsub, abs_of_pos (one_div_pos.mpr hN_real_pos)]
    have hdist_f : dist (f j u) (f j (center q)) ≤ (L : ℝ) / (N : ℝ) := by
      have hlip := (lipschitzOnWith_iff_dist_le_mul.mp (hf_lip j)) u huCube (center q) (hcenter_mem q)
      calc dist (f j u) (f j (center q))
          ≤ (L : ℝ) * dist u (center q) := hlip
        _ ≤ (L : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist_u L.coe_nonneg
        _ = (L : ℝ) / (N : ℝ) := by ring
    have hdist_smul : dist (t • f j u) (t • f j (center q)) ≤ 1 := by
      rw [dist_smul₀, Real.norm_of_nonneg ht0.le]
      calc t * dist (f j u) (f j (center q))
          ≤ t * ((L : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist_f ht0.le
        _ = (t * (L : ℝ)) / (N : ℝ) := by ring
        _ ≤ 1 := (div_le_one hN_real_pos).mpr hN_ge
    refine Finset.mem_biUnion.mpr ⟨(j, q), Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hQi := hxQ i (Set.mem_univ i)
    have hdi : |(t • f j u) i - (t • f j (center q)) i| ≤ 1 := by
      have := (dist_pi_le_iff zero_le_one).mp hdist_smul i
      rwa [Real.dist_eq] at this
    have hfl1 := Int.floor_le ((t • f j (center q)) i)
    have hfl2 := Int.lt_floor_add_one ((t • f j (center q)) i)
    have hlo : ((⌊(t • f j (center q)) i⌋ - 1 : ℤ) : ℝ) < (ν i : ℝ) + 1 := by
      push_cast; linarith [(abs_le.mp hdi).1, hQi.2]
    have hhi : (ν i : ℝ) < ((⌊(t • f j (center q)) i⌋ + 2 : ℤ) : ℝ) := by
      push_cast; linarith [(abs_le.mp hdi).2, hQi.1]
    have hloZ : ⌊(t • f j (center q)) i⌋ - 1 < ν i + 1 := by exact_mod_cast hlo
    have hhiZ : ν i < ⌊(t • f j (center q)) i⌋ + 2 := by exact_mod_cast hhi
    dsimp only
    omega
  have hbd_card_le : (A_bd.card : ℝ) ≤
      ((Fintype.card J : ℝ) * (3 : ℝ) ^ d * ((L : ℝ) + 2) ^ k) * t ^ k := by
    have h1 : A_bd.card ≤ ∑ jq : J × (Fin k → Fin N), (Cand jq).card :=
      (Finset.card_le_card hbd_cov).trans Finset.card_biUnion_le
    have h2 : ∑ jq : J × (Fin k → Fin N), (Cand jq).card =
        Fintype.card J * N ^ k * 3 ^ d := by
      simp only [hCand_card, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    have h3 : (A_bd.card : ℝ) ≤ (Fintype.card J : ℝ) * (N : ℝ) ^ k * (3 : ℝ) ^ d := by
      exact_mod_cast h1.trans_eq h2
    calc (A_bd.card : ℝ)
        ≤ (Fintype.card J : ℝ) * (N : ℝ) ^ k * (3 : ℝ) ^ d := h3
      _ ≤ (Fintype.card J : ℝ) * (((L : ℝ) + 2) * t) ^ k * (3 : ℝ) ^ d := by
          gcongr
      _ = ((Fintype.card J : ℝ) * (3 : ℝ) ^ d * ((L : ℝ) + 2) ^ k) * t ^ k := by
          rw [mul_pow]; ring
  rw [hcard_pt]
  exact herr_le_bd.trans hbd_card_le

/-! ### Section 5: Weber Ideal Counting Error Bound `O(m^{1 - 1/d})` for Number Fields -/

section WeberError

open scoped nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units dirichletUnitTheorem

private lemma lipschitzOnWith_mul_real {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f g : α → ℝ} {Kf Kg Mf Mg : ℝ≥0}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hMg : ∀ x ∈ s, |g x| ≤ Mg) :
    LipschitzOnWith (Kf * Mg + Mf * Kg) (fun x => f x * g x) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq]
  have h1 : |f x - f y| ≤ Kf * dist x y := by
    simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hf) x hx y hy
  have h2 : |g x - g y| ≤ Kg * dist x y := by
    simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hg) x hx y hy
  have heq : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  rw [heq]
  calc |(f x - f y) * g x + f y * (g x - g y)|
      ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ = |f x - f y| * |g x| + |f y| * |g x - g y| := by rw [abs_mul, abs_mul]
    _ ≤ (Kf * dist x y) * Mg + Mf * (Kg * dist x y) := by
        gcongr
        · exact hMg x hx
        · exact hMf y hy
    _ = ((Kf * Mg + Mf * Kg : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma lipschitzOnWith_mul_complex {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f g : α → ℂ} {Kf Kg Mf Mg : ℝ≥0}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hMf : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hMg : ∀ x ∈ s, ‖g x‖ ≤ Mg) :
    LipschitzOnWith (Kf * Mg + Mf * Kg) (fun x => f x * g x) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [dist_eq_norm]
  have h1 : ‖f x - f y‖ ≤ Kf * dist x y := by
    simpa [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hf) x hx y hy
  have h2 : ‖g x - g y‖ ≤ Kg * dist x y := by
    simpa [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hg) x hx y hy
  have heq : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  rw [heq]
  calc ‖(f x - f y) * g x + f y * (g x - g y)‖
      ≤ ‖(f x - f y) * g x‖ + ‖f y * (g x - g y)‖ := norm_add_le _ _
    _ = ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ := by rw [norm_mul, norm_mul]
    _ ≤ (Kf * dist x y) * Mg + Mf * (Kg * dist x y) := by
        gcongr
        · exact hMg x hx
        · exact hMf y hy
    _ = ((Kf * Mg + Mf * Kg : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma lipschitzWith_complex_exp_mul_I :
    LipschitzWith 2 (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, Complex.exp_mul_I, Complex.exp_mul_I]
  have heq : (Complex.cos x + Complex.sin x * Complex.I) -
      (Complex.cos y + Complex.sin y * Complex.I) =
      (((Real.cos x - Real.cos y : ℝ) : ℂ)) +
      (((Real.sin x - Real.sin y : ℝ) : ℂ)) * Complex.I := by
    simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [heq]
  have hc : |Real.cos x - Real.cos y| ≤ dist x y := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y
  have hs : |Real.sin x - Real.sin y| ≤ dist x y := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y
  calc ‖(((Real.cos x - Real.cos y : ℝ) : ℂ)) +
          (((Real.sin x - Real.sin y : ℝ) : ℂ)) * Complex.I‖
      ≤ ‖(((Real.cos x - Real.cos y : ℝ) : ℂ))‖ +
        ‖(((Real.sin x - Real.sin y : ℝ) : ℂ)) * Complex.I‖ := norm_add_le _ _
    _ = |Real.cos x - Real.cos y| + |Real.sin x - Real.sin y| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ dist x y + dist x y := add_le_add hc hs
    _ = ((2 : ℝ≥0) : ℝ) * dist x y := by norm_num; ring

private lemma lipschitzOnWith_real_exp_Icc (B : ℝ) :
    LipschitzOnWith ⟨Real.exp B, (Real.exp_pos B).le⟩ Real.exp (Set.Icc (-B) B) := by
  refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := Real.exp) (convex_Icc (-B) B)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => ?_)
  change ‖Real.exp x‖ ≤ Real.exp B
  rw [Real.norm_of_nonneg (Real.exp_pos x).le]
  exact Real.exp_le_exp.mpr hx.2

private lemma lipschitzOnWith_expMapBasis_unitBox (K : Type*) [Field K] [NumberField K] :
    ∃ (L M : ℝ≥0),
      LipschitzOnWith L (expMapBasis : realSpace K → realSpace K)
        (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) ∧
      ∀ x ∈ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 : Set (realSpace K)),
        ∀ w : InfinitePlace K, |expMapBasis x w| ≤ M := by
  let U : Set (realSpace K) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  let A : realSpace K →L[ℝ] realSpace K := (completeBasis K).equivFunL.symm.toContinuousLinearMap
  have hA_lip : LipschitzWith ‖A‖₊ A := A.lipschitz
  have hU_bdd : ∀ x ∈ U, ‖x‖ ≤ 1 := by
    intro x hx
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro w
    have hw := hx w (Set.mem_univ w)
    rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
    exact hw.2
  let B : ℝ := ‖A‖
  have hB_nn : 0 ≤ B := norm_nonneg A
  let L_exp : ℝ≥0 := ⟨Real.exp B, (Real.exp_pos B).le⟩
  refine ⟨L_exp * ‖A‖₊, L_exp, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_pi_le_iff (by positivity)]
    intro w
    have hAx_le : |((w.mult : ℝ)⁻¹ * A x w)| ≤ B := by
      have hmult_ge : (1 : ℝ) ≤ w.mult := by
        have hpos : 0 < w.mult := by
          unfold InfinitePlace.mult; split_ifs <;> norm_num
        exact_mod_cast hpos
      have hinv_le : (w.mult : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmult_ge
      have hAxw : |A x w| ≤ B := by
        have := (norm_le_pi_norm (A x) w).trans (A.le_opNorm x)
        calc |A x w| = ‖A x w‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖A‖ * ‖x‖ := this
          _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left (hU_bdd x hx) (norm_nonneg A)
          _ = B := mul_one _
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      calc (w.mult : ℝ)⁻¹ * |A x w| ≤ 1 * B :=
            mul_le_mul hinv_le hAxw (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    have hAy_le : |((w.mult : ℝ)⁻¹ * A y w)| ≤ B := by
      have hmult_ge : (1 : ℝ) ≤ w.mult := by
        have hpos : 0 < w.mult := by
          unfold InfinitePlace.mult; split_ifs <;> norm_num
        exact_mod_cast hpos
      have hinv_le : (w.mult : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmult_ge
      have hAyw : |A y w| ≤ B := by
        have := (norm_le_pi_norm (A y) w).trans (A.le_opNorm y)
        calc |A y w| = ‖A y w‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖A‖ * ‖y‖ := this
          _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left (hU_bdd y hy) (norm_nonneg A)
          _ = B := mul_one _
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      calc (w.mult : ℝ)⁻¹ * |A y w| ≤ 1 * B :=
            mul_le_mul hinv_le hAyw (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    have hmemx : (w.mult : ℝ)⁻¹ * A x w ∈ Set.Icc (-B) B := abs_le.mp hAx_le
    have hmemy : (w.mult : ℝ)⁻¹ * A y w ∈ Set.Icc (-B) B := abs_le.mp hAy_le
    have hexp_lip := (lipschitzOnWith_iff_dist_le_mul.mp (lipschitzOnWith_real_exp_Icc B)) _ hmemx _ hmemy
    have hAxy : dist (A x w) (A y w) ≤ ‖A‖ * dist x y := by
      calc dist (A x w) (A y w) ≤ dist (A x) (A y) := dist_le_pi_dist (A x) (A y) w
        _ ≤ ‖A‖ * dist x y := by
            simpa using hA_lip.dist_le_mul x y
    have hmult_ge : (1 : ℝ) ≤ w.mult := by
      have hpos : 0 < w.mult := by unfold InfinitePlace.mult; split_ifs <;> norm_num
      exact_mod_cast hpos
    have hinv_le : (w.mult : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmult_ge
    change dist (Real.exp ((w.mult : ℝ)⁻¹ * A x w)) (Real.exp ((w.mult : ℝ)⁻¹ * A y w)) ≤ _
    calc dist (Real.exp ((w.mult : ℝ)⁻¹ * A x w)) (Real.exp ((w.mult : ℝ)⁻¹ * A y w))
        ≤ (L_exp : ℝ) * dist ((w.mult : ℝ)⁻¹ * A x w) ((w.mult : ℝ)⁻¹ * A y w) := hexp_lip
      _ = (L_exp : ℝ) * ((w.mult : ℝ)⁻¹ * dist (A x w) (A y w)) := by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      _ ≤ (L_exp : ℝ) * (1 * (‖A‖ * dist x y)) := by
          gcongr
      _ = ((L_exp * ‖A‖₊ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  · intro x hx w
    have hmult_ge : (1 : ℝ) ≤ w.mult := by
      have hpos : 0 < w.mult := by unfold InfinitePlace.mult; split_ifs <;> norm_num
      exact_mod_cast hpos
    have hinv_le : (w.mult : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmult_ge
    have hAxw : |A x w| ≤ B := by
      have := (norm_le_pi_norm (A x) w).trans (A.le_opNorm x)
      calc |A x w| = ‖A x w‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖A‖ * ‖x‖ := this
        _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left (hU_bdd x hx) (norm_nonneg A)
        _ = B := mul_one _
    have hleB : (w.mult : ℝ)⁻¹ * A x w ≤ B := by
      have := (abs_le.mp hAxw).2
      calc (w.mult : ℝ)⁻¹ * A x w ≤ (w.mult : ℝ)⁻¹ * |A x w| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ 1 * B := mul_le_mul hinv_le hAxw (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    change |Real.exp ((w.mult : ℝ)⁻¹ * A x w)| ≤ Real.exp B
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hleB

set_option maxHeartbeats 1500000 in
private lemma frontier_normLeOne_lipschitz_cover (K : Type u) [Field K] [NumberField K]
    (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ (J : Type u) (_ : Fintype J) (L : ℝ≥0)
      (g : J → (Fin (Module.finrank ℚ K - 1) → ℝ) → mixedSpace K),
      (∀ j, LipschitzOnWith L (g j) (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)) ∧
      frontier (normLeOne K) ⊆ ⋃ j : J, g j '' (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
  classical
  let d : ℕ := Module.finrank ℚ K
  let k₁ : ℕ := Fintype.card {w : InfinitePlace K // w ≠ w₀}
  have hk_sum : k₁ + nrComplexPlaces K = d - 1 := by
    have h1 : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K :=
      card_eq_nrRealPlaces_add_nrComplexPlaces K
    have h2 : nrRealPlaces K + 2 * nrComplexPlaces K = d :=
      card_add_two_mul_card_eq_rank K
    have h3 : k₁ + 1 = Fintype.card (InfinitePlace K) := by
      have hcomp : Fintype.card {w : InfinitePlace K // w ≠ w₀} =
          Fintype.card (InfinitePlace K) - Fintype.card {w : InfinitePlace K // w = w₀} :=
        Fintype.card_subtype_compl (fun w : InfinitePlace K => w = w₀)
      have hsing : Fintype.card {w : InfinitePlace K // w = w₀} = 1 :=
        Fintype.card_ofSubsingleton ⟨w₀, rfl⟩
      have hpos : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos_iff.mpr ⟨w₀⟩
      change Fintype.card {w : InfinitePlace K // w ≠ w₀} + 1 = Fintype.card (InfinitePlace K)
      omega
    omega
  let eW : Fin k₁ ≃ {w : InfinitePlace K // w ≠ w₀} := (Fintype.equivFin _).symm
  let eDom : Fin (d - 1) ≃ Fin k₁ ⊕ {w : InfinitePlace K // IsComplex w} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
      exact hk_sum.symm)
  -- Index type for faces of `compactSet K \ expMapBasis '' interior (paramSet K)`
  let FaceType := Option (Option ({w : InfinitePlace K // w ≠ w₀} × Bool))
  let J := ({w : InfinitePlace K // IsReal w} → Bool) × FaceType
  -- Define radial coordinate map for each face
  let radMap : FaceType → (Fin k₁ → ℝ) → realSpace K := fun face vR =>
    match face with
    | none => 0
    | some none => expMapBasis (fun w => if hw : w = w₀ then 0 else vR (eW.symm ⟨w, hw⟩))
    | some (some (w₁, hi)) =>
      (vR (eW.symm w₁)) •
        expMapBasis (fun w =>
          if hw : w = w₀ then 0
          else if w = w₁.1 then (if hi then 1 else 0)
          else vR (eW.symm ⟨w, hw⟩))
  let Cube : Set (Fin (d - 1) → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  let CubeR : Set (Fin k₁ → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  let g : J → (Fin (d - 1) → ℝ) → mixedSpace K := fun jf v =>
    let vR : Fin k₁ → ℝ := fun i => v (eDom.symm (Sum.inl i))
    let vC : {w : InfinitePlace K // IsComplex w} → ℝ := fun w => v (eDom.symm (Sum.inr w))
    let ρ : realSpace K := radMap jf.2 vR
    (fun w => (if jf.1 w then (1 : ℝ) else -1) * ρ w.1,
     fun w => Complex.ofReal (ρ w.1) * Complex.exp (((2 * vC w - 1) * Real.pi : ℝ) * Complex.I))
  obtain ⟨L_eb, M_eb, hL_eb, hM_eb⟩ := lipschitzOnWith_expMapBasis_unitBox K
  let K_rad : ℝ≥0 := L_eb + M_eb
  have hrad_lip : ∀ face : FaceType, ∀ w : InfinitePlace K,
      LipschitzOnWith K_rad (fun vR => radMap face vR w) CubeR ∧
      ∀ vR ∈ CubeR, |radMap face vR w| ≤ M_eb := by
    intro face w
    cases face with
    | none =>
      refine ⟨?_, fun _ _ => by simp [radMap]⟩
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x _ y _
      simp only [radMap, Pi.zero_apply, dist_self]
      positivity
    | some opt =>
      cases opt with
      | none =>
        let emb : (Fin k₁ → ℝ) → realSpace K := fun vR u =>
          if hu : u = w₀ then 0 else vR (eW.symm ⟨u, hu⟩)
        have hemb_mem : ∀ vR ∈ CubeR, emb vR ∈ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 : Set (realSpace K)) := by
          intro vR hvR u _
          simp only [emb]
          split_ifs with hu
          · exact ⟨le_rfl, zero_le_one⟩
          · exact hvR _ (Set.mem_univ _)
        have hemb_lip : LipschitzOnWith 1 emb CubeR := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro x _ y _
          rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
          intro u
          simp only [emb]
          split_ifs with hu
          · simp
          · exact dist_le_pi_dist x y _
        have hcomp : LipschitzOnWith L_eb (fun vR => expMapBasis (emb vR) w) CubeR := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro x hx y hy
          have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hL_eb) (emb x) (hemb_mem x hx) (emb y) (hemb_mem y hy)
          have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hemb_lip) x hx y hy
          rw [NNReal.coe_one, one_mul] at h2
          exact (dist_le_pi_dist _ _ w).trans (h1.trans (mul_le_mul_of_nonneg_left h2 L_eb.coe_nonneg))
        exact ⟨hcomp.weaken (le_self_add), fun vR hvR => hM_eb (emb vR) (hemb_mem vR hvR) w⟩
      | some p =>
        rcases p with ⟨w₁, hi⟩
        let emb : (Fin k₁ → ℝ) → realSpace K := fun vR u =>
          if hu : u = w₀ then 0
          else if u = w₁.1 then (if hi then 1 else 0)
          else vR (eW.symm ⟨u, hu⟩)
        have hemb_mem : ∀ vR ∈ CubeR, emb vR ∈ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 : Set (realSpace K)) := by
          intro vR hvR u _
          simp only [emb]
          split_ifs with hu hw₁ hhi
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨zero_le_one, le_rfl⟩
          · exact ⟨le_rfl, zero_le_one⟩
          · exact hvR _ (Set.mem_univ _)
        have hemb_lip : LipschitzOnWith 1 emb CubeR := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro x _ y _
          rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
          intro u
          simp only [emb]
          split_ifs <;> first
          | simpa using (dist_nonneg : (0 : ℝ) ≤ dist x y)
          | exact dist_le_pi_dist x y _
        have h2_lip : LipschitzOnWith L_eb (fun vR => expMapBasis (emb vR) w) CubeR := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro x hx y hy
          have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hL_eb) (emb x) (hemb_mem x hx) (emb y) (hemb_mem y hy)
          have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hemb_lip) x hx y hy
          rw [NNReal.coe_one, one_mul] at h2
          exact (dist_le_pi_dist _ _ w).trans (h1.trans (mul_le_mul_of_nonneg_left h2 L_eb.coe_nonneg))
        have h1_lip : LipschitzOnWith 1 (fun vR : Fin k₁ → ℝ => vR (eW.symm w₁)) CubeR := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro x _ y _
          rw [NNReal.coe_one, one_mul]
          exact dist_le_pi_dist x y _
        have h1_bdd : ∀ vR ∈ CubeR, |vR (eW.symm w₁)| ≤ (1 : ℝ≥0) := fun vR hvR => by
          have hmem := hvR (eW.symm w₁) (Set.mem_univ _)
          rw [abs_of_nonneg hmem.1]; exact hmem.2
        have hmul_lip := lipschitzOnWith_mul_real h1_lip h2_lip h1_bdd
          (fun vR hvR => hM_eb (emb vR) (hemb_mem vR hvR) w)
        have hKeq : (1 : ℝ≥0) * M_eb + (1 : ℝ≥0) * L_eb = K_rad := by
          simp [K_rad, add_comm]
        rw [hKeq] at hmul_lip
        refine ⟨hmul_lip, fun vR hvR => ?_⟩
        change |vR (eW.symm w₁) * expMapBasis (emb vR) w| ≤ M_eb
        rw [abs_mul]
        calc |vR (eW.symm w₁)| * |expMapBasis (emb vR) w|
            ≤ 1 * M_eb := mul_le_mul (h1_bdd vR hvR) (hM_eb _ (hemb_mem vR hvR) w) (abs_nonneg _) zero_le_one
          _ = M_eb := one_mul _
  let K_ang : ℝ≥0 := ⟨4 * Real.pi, by positivity⟩
  let L_all : ℝ≥0 := K_rad + M_eb * K_ang
  refine ⟨J, inferInstance, L_all, g, ?_, ?_⟩
  · -- Prove `LipschitzOnWith L_all (g jf) Cube`
    intro jf
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hvR_x : (fun i => x (eDom.symm (Sum.inl i))) ∈ CubeR := fun i _ => hx _ (Set.mem_univ _)
    have hvR_y : (fun i => y (eDom.symm (Sum.inl i))) ∈ CubeR := fun i _ => hy _ (Set.mem_univ _)
    have hdist_R : dist (fun i => x (eDom.symm (Sum.inl i))) (fun i => y (eDom.symm (Sum.inl i))) ≤
        dist x y := by
      rw [dist_pi_le_iff dist_nonneg]
      intro i
      exact dist_le_pi_dist x y _
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [dist_pi_le_iff (by positivity)]
      intro w
      have hrw := (hrad_lip jf.2 w.1).1
      have hstep := (lipschitzOnWith_iff_dist_le_mul.mp hrw) _ hvR_x _ hvR_y
      have hsign : |(if jf.1 w then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
      change dist ((if jf.1 w then (1 : ℝ) else -1) *
          radMap jf.2 (fun i => x (eDom.symm (Sum.inl i))) w.1)
        ((if jf.1 w then (1 : ℝ) else -1) *
          radMap jf.2 (fun i => y (eDom.symm (Sum.inl i))) w.1) ≤ _
      rw [Real.dist_eq, ← mul_sub, abs_mul, hsign, one_mul, ← Real.dist_eq]
      calc dist (radMap jf.2 (fun i => x (eDom.symm (Sum.inl i))) w.1) (radMap jf.2 (fun i => y (eDom.symm (Sum.inl i))) w.1)
          ≤ (K_rad : ℝ) * dist (fun i => x (eDom.symm (Sum.inl i)))
              (fun i => y (eDom.symm (Sum.inl i))) := hstep
        _ ≤ (K_rad : ℝ) * dist x y := mul_le_mul_of_nonneg_left hdist_R K_rad.coe_nonneg
        _ ≤ (L_all : ℝ) * dist x y :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast le_self_add (a := K_rad) (b := M_eb * K_ang))
              dist_nonneg
    · rw [dist_pi_le_iff (by positivity)]
      intro w
      have hrw := hrad_lip jf.2 w.1
      have h1_lip : LipschitzOnWith K_rad (fun v : Fin (d - 1) → ℝ =>
          (radMap jf.2 (fun i => v (eDom.symm (Sum.inl i))) w.1 : ℂ)) Cube := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro a ha b hb
        rw [Complex.isometry_ofReal.dist_eq]
        have haR : (fun i => a (eDom.symm (Sum.inl i))) ∈ CubeR := fun i _ => ha _ (Set.mem_univ _)
        have hbR : (fun i => b (eDom.symm (Sum.inl i))) ∈ CubeR := fun i _ => hb _ (Set.mem_univ _)
        have hstep := (lipschitzOnWith_iff_dist_le_mul.mp hrw.1) _ haR _ hbR
        have hda : dist (fun i => a (eDom.symm (Sum.inl i))) (fun i => b (eDom.symm (Sum.inl i))) ≤
            dist a b := by
          rw [dist_pi_le_iff dist_nonneg]; intro i; exact dist_le_pi_dist a b _
        exact hstep.trans (mul_le_mul_of_nonneg_left hda K_rad.coe_nonneg)
      have h1_bdd : ∀ v ∈ Cube, ‖(radMap jf.2 (fun i => v (eDom.symm (Sum.inl i))) w.1 : ℂ)‖ ≤ M_eb := by
        intro v hv
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hrw.2 (fun i => v (eDom.symm (Sum.inl i))) (fun i _ => hv _ (Set.mem_univ _))
      have h2_lip : LipschitzOnWith K_ang (fun v : Fin (d - 1) → ℝ =>
          Complex.exp (((2 * v (eDom.symm (Sum.inr w)) - 1) * Real.pi : ℝ) * Complex.I)) Cube := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro a _ b _
        have h1 := lipschitzWith_complex_exp_mul_I.dist_le_mul
          ((2 * a (eDom.symm (Sum.inr w)) - 1) * Real.pi)
          ((2 * b (eDom.symm (Sum.inr w)) - 1) * Real.pi)
        have hdiff : dist ((2 * a (eDom.symm (Sum.inr w)) - 1) * Real.pi)
            ((2 * b (eDom.symm (Sum.inr w)) - 1) * Real.pi) =
            (2 * Real.pi) * dist (a (eDom.symm (Sum.inr w))) (b (eDom.symm (Sum.inr w))) := by
          rw [Real.dist_eq, Real.dist_eq]
          have : (2 * a (eDom.symm (Sum.inr w)) - 1) * Real.pi -
              (2 * b (eDom.symm (Sum.inr w)) - 1) * Real.pi =
              (2 * Real.pi) * (a (eDom.symm (Sum.inr w)) - b (eDom.symm (Sum.inr w))) := by ring
          rw [this, abs_mul, abs_of_pos (by positivity)]
        calc dist (Complex.exp (((2 * a (eDom.symm (Sum.inr w)) - 1) * Real.pi : ℝ) * Complex.I))
                  (Complex.exp (((2 * b (eDom.symm (Sum.inr w)) - 1) * Real.pi : ℝ) * Complex.I))
            ≤ ((2 : ℝ≥0) : ℝ) * ((2 * Real.pi) * dist (a (eDom.symm (Sum.inr w))) (b (eDom.symm (Sum.inr w)))) := by
              rwa [hdiff] at h1
          _ ≤ (K_ang : ℝ) * dist a b := by
              have hle : dist (a (eDom.symm (Sum.inr w))) (b (eDom.symm (Sum.inr w))) ≤ dist a b :=
                dist_le_pi_dist a b _
              have hK : (K_ang : ℝ) = ((2 : ℝ≥0) : ℝ) * (2 * Real.pi) := by
                change 4 * Real.pi = 2 * (2 * Real.pi)
                ring
              rw [hK]
              simpa only [mul_assoc, NNReal.coe_ofNat] using
                mul_le_mul_of_nonneg_left hle (show 0 ≤ (2 : ℝ) * (2 * Real.pi) by positivity)
      have h2_bdd : ∀ v ∈ Cube,
          ‖Complex.exp (((2 * v (eDom.symm (Sum.inr w)) - 1) * Real.pi : ℝ) * Complex.I)‖ ≤ (1 : ℝ≥0) := by
        intro v _
        rw [Complex.norm_exp_ofReal_mul_I]
        norm_num
      have hmul := lipschitzOnWith_mul_complex h1_lip h2_lip h1_bdd h2_bdd
      have hmul_step := (lipschitzOnWith_iff_dist_le_mul.mp hmul) x hx y hy
      have hK_eq : K_rad * (1 : ℝ≥0) + M_eb * K_ang = L_all := by simp [L_all]
      rw [hK_eq] at hmul_step
      exact hmul_step
  · -- Prove coverage of `frontier (normLeOne K)`
    intro z hz
    have hcl : normAtAllPlaces z ∈ compactSet K := closure_normLeOne_subset K hz.1
    have hnot_int : normAtAllPlaces z ∉ expMapBasis '' interior (paramSet K) := fun h =>
      hz.2 (subset_interior_normLeOne K h)
    obtain ⟨r, hr, _, ⟨u, hu, rfl⟩, hzeq⟩ := hcl
    change r • expMapBasis u = normAtAllPlaces z at hzeq
    -- Find which radial face contains `normAtAllPlaces z = r • expMapBasis u`
    have hface : ∃ (face : FaceType) (vR : Fin k₁ → ℝ), vR ∈ CubeR ∧ radMap face vR = normAtAllPlaces z := by
      by_cases hr0 : r = 0
      · refine ⟨none, 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [← hzeq, hr0, zero_smul]
      by_cases hr1 : r = 1
      · let vR : Fin k₁ → ℝ := fun i => u (eW i).1
        refine ⟨some none, vR, fun i _ => ?_, ?_⟩
        · have hmem := hu (eW i).1 (Set.mem_univ _)
          simpa [(eW i).2] using hmem
        · rw [← hzeq, hr1, one_smul]
          change expMapBasis (fun w => if hw : w = w₀ then 0 else vR (eW.symm ⟨w, hw⟩)) = expMapBasis u
          congr 1; funext w
          split_ifs with hw
          · have hmem := hu w (Set.mem_univ _)
            exact (show u w = 0 by simpa [hw] using hmem).symm
          · simp [vR]
      by_cases hex : ∃ w₁ : {w : InfinitePlace K // w ≠ w₀}, u w₁.1 = 0 ∨ u w₁.1 = 1
      · obtain ⟨w₁, hw₁⟩ := hex
        let hi : Bool := decide (u w₁.1 = 1)
        let vR : Fin k₁ → ℝ := fun i => if i = eW.symm w₁ then r else u (eW i).1
        refine ⟨some (some (w₁, hi)), vR, fun i _ => ?_, ?_⟩
        · simp only [vR]
          split_ifs with h
          · exact hr
          · have hmem := hu (eW i).1 (Set.mem_univ _)
            simpa [(eW i).2] using hmem
        · rw [← hzeq]
          change (vR (eW.symm w₁)) • expMapBasis
            (fun w => if hw : w = w₀ then 0 else if w = w₁.1 then (if hi then 1 else 0)
              else vR (eW.symm ⟨w, hw⟩)) = r • expMapBasis u
          have hv1 : vR (eW.symm w₁) = r := by simp [vR]
          rw [hv1]
          congr 2; funext w
          by_cases hw : w = w₀
          · simp only [dif_pos hw]
            exact (show u w = 0 by simpa [hw] using hu w (Set.mem_univ _)).symm
          · simp only [dif_neg hw]
            by_cases hww₁ : w = w₁.1
            · simp only [if_pos hww₁]
              rw [hww₁]
              rcases hw₁ with h0 | h1
              · simp [hi, h0]
              · simp [hi, h1]
            · simp only [if_neg hww₁]
              have hne : eW.symm ⟨w, hw⟩ ≠ eW.symm w₁ := fun heq =>
                hww₁ (congr_arg Subtype.val (eW.symm.injective heq))
              simp [vR, hne]
      · exfalso
        push_neg at hex
        have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
        have hr_lt : r < 1 := lt_of_le_of_ne hr.2 hr1
        let u' : realSpace K := fun w => if w = w₀ then Real.log r else u w
        have hu'_int : u' ∈ interior (paramSet K) := by
          rw [interior_paramSet]
          intro w _
          simp only [u']
          split_ifs with hw
          · exact Real.log_neg hr_pos hr_lt
          · have hmem := hu w (Set.mem_univ _)
            simp only [hw, if_false] at hmem
            have hne := hex ⟨w, hw⟩
            exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne.1), lt_of_le_of_ne hmem.2 hne.2⟩
        apply hnot_int
        refine ⟨u', hu'_int, ?_⟩
        rw [← hzeq, expMapBasis_apply'']
        have h1 : Real.exp (u' w₀) = r := by simp [u', Real.exp_log hr_pos]
        rw [h1]
        congr 2; funext w
        simp only [u']
        split_ifs with hw
        · have hmem := hu w (Set.mem_univ _)
          exact (show u w = 0 by simpa [hw] using hmem).symm
        · rfl
    obtain ⟨face, vR, hvR, hrad_eq⟩ := hface
    let signs : {w : InfinitePlace K // IsReal w} → Bool := fun w => decide (0 ≤ z.1 w)
    let vC : {w : InfinitePlace K // IsComplex w} → ℝ := fun w =>
      (Complex.arg (z.2 w) / Real.pi + 1) / 2
    let v : Fin (d - 1) → ℝ := fun idx =>
      match eDom idx with
      | Sum.inl i => vR i
      | Sum.inr w => vC w
    have hvCube : v ∈ Cube := by
      intro idx _
      simp only [v]
      cases hdom : eDom idx with
      | inl i => exact hvR i (Set.mem_univ i)
      | inr w =>
        change (Complex.arg (z.2 w) / Real.pi + 1) / 2 ∈ Set.Icc (0 : ℝ) 1
        have harg := Complex.arg_mem_Ioc (z.2 w)
        have hpi : 0 < Real.pi := Real.pi_pos
        have h1 : -1 ≤ Complex.arg (z.2 w) / Real.pi := by
          rw [le_div_iff₀ hpi]; linarith [harg.1]
        have h2 : Complex.arg (z.2 w) / Real.pi ≤ 1 := by
          rw [div_le_iff₀ hpi]; linarith [harg.2]
        exact ⟨by linarith, by linarith⟩
    refine Set.mem_iUnion.mpr ⟨(signs, face), v, hvCube, ?_⟩
    have hvR_eq : (fun i => v (eDom.symm (Sum.inl i))) = vR := by
      funext i; simp [v]
    have hvC_eq : (fun w => v (eDom.symm (Sum.inr w))) = vC := by
      funext w; simp [v]
    apply Prod.ext
    · funext w
      change (if signs w then (1 : ℝ) else -1) * radMap face (fun i => v (eDom.symm (Sum.inl i))) w.1 = z.1 w
      rw [hvR_eq, hrad_eq, normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
      by_cases h0 : 0 ≤ z.1 w
      · simp [signs, h0, abs_of_nonneg h0]
      · simp [signs, h0, abs_of_neg (not_le.mp h0)]
    · funext w
      change ((radMap face (fun i => v (eDom.symm (Sum.inl i))) w.1 : ℝ) : ℂ) *
        Complex.exp (((2 * v (eDom.symm (Sum.inr w)) - 1) * Real.pi : ℝ) * Complex.I) = z.2 w
      rw [hvR_eq, congr_fun hvC_eq w, hrad_eq, normAtAllPlaces_apply, normAtPlace_apply_of_isComplex w.2]
      have hangle : (2 * vC w - 1) * Real.pi = Complex.arg (z.2 w) := by
        simp only [vC]
        field_simp [Real.pi_pos.ne']; ring
      rw [hangle]
      exact Complex.norm_mul_exp_arg_mul_I (z.2 w)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
private lemma weber_class_counting_error (K : Type*) [Field K] [NumberField K]
    (hd : 2 ≤ Module.finrank ℚ K) (C_cls : ClassGroup (𝓞 K)) :
    ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ m : ℕ, 1 ≤ m →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ //
          Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (m : ℝ) ∧ ClassGroup.mk0 I = C_cls} : ℝ) -
        ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K) /
          (torsionOrder K * Real.sqrt |discr K|)) * (m : ℝ)| ≤
        C_b * (m : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
  classical
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := by omega
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  obtain ⟨J_f, hJf, L_f, g_f, hg_lip, hg_cov⟩ := frontier_normLeOne_lipschitz_cover K hd
  letI : Fintype J_f := hJf
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C_cls⁻¹
  let L_lat : Submodule ℤ (euclidean.mixedSpace K) :=
    ZLattice.comap ℝ (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) (euclidean.toMixed K).toLinearMap
  let b := Module.Free.chooseBasis ℤ L_lat
  let ι := Module.Free.ChooseBasisIndex ℤ L_lat
  have hcard_ι : Fintype.card ι = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L_lat, euclidean.finrank]
  let eCL : euclidean.mixedSpace K ≃L[ℝ] (ι → ℝ) := (b.ofZLatticeBasis ℝ L_lat).equivFunL
  let S₀ : Set (euclidean.mixedSpace K) := (euclidean.toMixed K) ⁻¹' normLeOne K
  let S : Set (ι → ℝ) := eCL '' S₀
  have hS₀_bdd : Bornology.IsBounded S₀ :=
    (euclidean.toMixed K).antilipschitz.isBounded_preimage (isBounded_normLeOne K)
  have hS₀_meas : MeasurableSet S₀ :=
    (euclidean.toMixed K).continuous.measurable (measurableSet_normLeOne K)
  have hS_bdd : Bornology.IsBounded S := by
    simpa [S] using eCL.toContinuousLinearMap.lipschitz.isBounded_image hS₀_bdd
  have hS_meas : MeasurableSet S :=
    eCL.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS₀_meas
  -- Transfer Lipschitz covering of `frontier (normLeOne K)` to `frontier S`
  let Ψ : mixedSpace K →L[ℝ] (ι → ℝ) :=
    eCL.toContinuousLinearMap.comp (euclidean.toMixed K).symm.toContinuousLinearMap
  let eFin : Fin (Fintype.card ι - 1) ≃ Fin (d - 1) := finCongr (by omega)
  let f_S : J_f → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) := fun j v =>
    Ψ (g_f j (v ∘ eFin.symm))
  have hf_S_lip : ∀ j, LipschitzOnWith (‖Ψ‖₊ * L_f) (f_S j) (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
    intro j
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx' : x ∘ eFin.symm ∈ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := fun r _ => hx _ (Set.mem_univ _)
    have hy' : y ∘ eFin.symm ∈ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := fun r _ => hy _ (Set.mem_univ _)
    have hd_comp : dist (x ∘ eFin.symm) (y ∘ eFin.symm) ≤ dist x y := by
      rw [dist_pi_le_iff dist_nonneg]; intro r; exact dist_le_pi_dist x y _
    calc dist (Ψ (g_f j (x ∘ eFin.symm))) (Ψ (g_f j (y ∘ eFin.symm)))
        ≤ ‖Ψ‖ * dist (g_f j (x ∘ eFin.symm)) (g_f j (y ∘ eFin.symm)) := by
          simpa using Ψ.lipschitz.dist_le_mul _ _
      _ ≤ ‖Ψ‖ * ((L_f : ℝ) * dist (x ∘ eFin.symm) (y ∘ eFin.symm)) :=
          mul_le_mul_of_nonneg_left ((lipschitzOnWith_iff_dist_le_mul.mp (hg_lip j)) _ hx' _ hy')
            Ψ.opNorm_nonneg
      _ ≤ ‖Ψ‖ * ((L_f : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_comp L_f.coe_nonneg) Ψ.opNorm_nonneg
      _ = ((‖Ψ‖₊ * L_f : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  have hfront_S : frontier S ⊆ ⋃ j : J_f, f_S j '' (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
    have hfront_eq : frontier S = Ψ '' frontier (normLeOne K) := by
      have h1 : frontier S = eCL '' frontier S₀ := (eCL.toHomeomorph.image_frontier S₀).symm
      have h2 : frontier S₀ = (euclidean.toMixed K) ⁻¹' frontier (normLeOne K) := by
        exact ((euclidean.toMixed K).toHomeomorph.preimage_frontier (normLeOne K)).symm
      rw [h1, h2]
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Ψ, ContinuousLinearMap.coe_comp',
        Function.comp_apply, ContinuousLinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨euclidean.toMixed K x, hx, by simp⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(euclidean.toMixed K).symm z, by simpa using hz, rfl⟩
    rw [hfront_eq]
    rintro _ ⟨z, hz, rfl⟩
    have hzcov := hg_cov hz
    rw [Set.mem_iUnion] at hzcov
    obtain ⟨j, u, hu, rfl⟩ := hzcov
    refine Set.mem_iUnion.mpr ⟨j, u ∘ eFin, fun r _ => hu _ (Set.mem_univ _), ?_⟩
    simp [f_S, Function.comp_assoc]
  obtain ⟨C_lat, hC_lat_nn, hC_lat⟩ := card_smul_inter_int_sub_volume_le (by omega) S hS_bdd hS_meas
    f_S (‖Ψ‖₊ * L_f) hf_S_lip hfront_S
  have hsqrt_ne : Real.sqrt |discr K| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  -- Compute `volume.real S`
  have hvol_S : MeasureTheory.volume.real S =
      ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K) /
        Real.sqrt |discr K|) / (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    have hvol1 : MeasureTheory.volume S =
        MeasureTheory.volume S₀ / ENNReal.ofReal (ZLattice.covolume L_lat) := by
      exact ZLattice.volume_image_eq_volume_div_covolume' L_lat b hS₀_meas.nullMeasurableSet
    have hvol0 : MeasureTheory.volume S₀ = MeasureTheory.volume (normLeOne K) :=
      (euclidean.volumePreserving_toMixed K).measure_preimage (measurableSet_normLeOne K).nullMeasurableSet
    have hcov : ZLattice.covolume L_lat =
        ZLattice.covolume (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) :=
      ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed K)
    have hJ_ne : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)
    have hcov_nn : 0 ≤ (FractionalIdeal.absNorm (FractionalIdeal.mk0 K J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |discr K| :=
      mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)) (by positivity))
        (Real.sqrt_nonneg _)
    rw [MeasureTheory.measureReal_def, hvol1, hvol0, hcov, volume_normLeOne, covolume_idealLattice,
      ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.coe_toReal, NNReal.coe_real_pi,
      ENNReal.toReal_ofReal (regulator_pos K).le, ENNReal.toReal_ofReal hcov_nn,
      FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have h2_ne : (2 : ℝ) ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [one_div, inv_pow, mul_pow]
    field_simp [hJ_ne, hsqrt_ne, h2_ne]
  -- Cardinality relation for each `m ≥ 1`
  let Jnorm : ℝ := (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ)
  have hJnorm_pos : 0 < Jnorm := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  have hJnorm_ge1 : 1 ≤ Jnorm := by
    change (1 : ℝ) ≤ (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors J)
  have hw_pos : (0 : ℝ) < torsionOrder K := Nat.cast_pos.mpr (torsionOrder_pos K)
  refine ⟨C_lat * Jnorm ^ (1 - 1 / (d : ℝ)) / (torsionOrder K : ℝ),
    div_nonneg (mul_nonneg hC_lat_nn (Real.rpow_nonneg hJnorm_pos.le _)) hw_pos.le, fun m hm1 => ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  let c : ℝ := (m : ℝ) * Jnorm
  have hc_ge1 : 1 ≤ c := by nlinarith
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge1
  let t : ℝ := c ^ (1 / (d : ℝ))
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow hc_ge1 (one_div_nonneg.mpr hd_real_pos.le)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have ht_pow_d : t ^ d = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hd_real_pos.ne',
      Real.rpow_one]
  have ht_pow_d1 : t ^ (d - 1) = c ^ (1 - 1 / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le, Nat.cast_sub hd_pos, Nat.cast_one]
    congr 1; field_simp [hd_real_pos.ne']
  -- Equate `Nat.card (t • S ∩ Set.range intCast)` with `Nat.card {I // absNorm I ≤ m ∧ mk0 I = C_cls} * torsionOrder K`
  have hcard_eq :
      Nat.card ((t • S) ∩ Set.range (fun ν : ι → ℤ => fun i => (ν i : ℝ)) : Set (ι → ℝ)) =
        Nat.card {I : (Ideal (𝓞 K))⁰ //
          Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (m : ℝ) ∧ ClassGroup.mk0 I = C_cls} * torsionOrder K := by
    -- Step A: `t • S ∩ Set.range intCast ≃ t • S₀ ∩ L_lat`
    have heq1 : Nat.card ((t • S) ∩ Set.range (fun ν : ι → ℤ => fun i => (ν i : ℝ)) : Set (ι → ℝ)) =
        Nat.card ((t • S₀) ∩ (L_lat : Set (euclidean.mixedSpace K)) : Set (euclidean.mixedSpace K)) := by
      refine (Nat.card_congr (eCL.toEquiv.subtypeEquiv fun x => ?_)).symm
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨y, hyS₀, rfl⟩, hxL⟩
        refine ⟨⟨eCL y, Set.mem_image_of_mem eCL hyS₀, (map_smul eCL t y).symm⟩, ?_⟩
        refine ⟨fun i => (b.repr ⟨t • y, hxL⟩) i, ?_⟩
        funext i
        change (((b.repr ⟨t • y, hxL⟩) i : ℤ) : ℝ) = (b.ofZLatticeBasis ℝ L_lat).repr (t • y) i
        exact (b.ofZLatticeBasis_repr_apply ℝ L_lat ⟨t • y, hxL⟩ i).symm
      · rintro ⟨⟨z, ⟨y, hyS₀, rfl⟩, hzeq⟩, ⟨ν, hνeq⟩⟩
        have hx_smul : x ∈ t • S₀ := by
          refine ⟨y, hyS₀, ?_⟩
          exact eCL.injective (by rw [map_smul]; exact hzeq)
        have hx_lat : x ∈ (L_lat : Set (euclidean.mixedSpace K)) := by
          have hspan := b.ofZLatticeBasis_span ℝ L_lat
          rw [SetLike.mem_coe, ← hspan, Module.Basis.mem_span_iff_repr_mem]
          intro i
          have hi := congr_fun hνeq i
          change (b.ofZLatticeBasis ℝ L_lat).repr x i ∈ Set.range ((↑) : ℤ → ℝ)
          exact ⟨ν i, hi⟩
        exact ⟨hx_smul, hx_lat⟩
    -- Step B: `t • S₀ = {x | euclidean.toMixed K x ∈ fundamentalCone K ∧ norm (euclidean.toMixed K x) ≤ c}`
    have htS₀_eq : t • S₀ =
        {x : euclidean.mixedSpace K |
          euclidean.toMixed K x ∈ fundamentalCone K ∧ mixedEmbedding.norm (euclidean.toMixed K x) ≤ c} := by
      ext x
      simp only [Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne', S₀, Set.mem_preimage,
        mem_normLeOne, Set.mem_setOf_eq, map_smul, mixedEmbedding.norm_smul,
        abs_of_pos (inv_pos.mpr ht_pos), inv_pow]
      rw [smul_mem_iff_mem (inv_ne_zero ht_pos.ne')]
      change ((euclidean.toMixed K) x ∈ fundamentalCone K ∧
        (t ^ d)⁻¹ * mixedEmbedding.norm ((euclidean.toMixed K) x) ≤ 1) ↔ _
      rw [ht_pow_d, inv_mul_le_iff₀ hc_pos, mul_one]
    -- Step C: `{x ∈ t • S₀ ∩ L_lat} ≃ {a : idealSet K J // norm a ≤ c}`
    have heq2 : Nat.card ((t • S₀) ∩ (L_lat : Set (euclidean.mixedSpace K)) : Set (euclidean.mixedSpace K)) =
        Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ c} := by
      rw [htS₀_eq]
      have hEquiv : ↑({x : euclidean.mixedSpace K |
          euclidean.toMixed K x ∈ fundamentalCone K ∧ mixedEmbedding.norm (euclidean.toMixed K x) ≤ c} ∩
          (L_lat : Set (euclidean.mixedSpace K))) ≃
          {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ c} := by
        have hL : (L_lat : Set (euclidean.mixedSpace K)) =
            (euclidean.toMixed K) ⁻¹' (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K)) := by
          simp [L_lat, ZLattice.coe_comap]
        rw [hL]
        refine (((euclidean.toMixed K).toEquiv.image _).trans (Equiv.subtypeEquivProp ?_)).trans
          (Equiv.subtypeSubtypeEquivSubtypeInter _ (mixedEmbedding.norm · ≤ c)).symm
        ext z
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage,
          SetLike.mem_coe, mem_idealSet, mem_idealLattice, FractionalIdeal.coe_mk0]
        constructor
        · rintro ⟨x, ⟨⟨h1, h2⟩, _, ⟨y, hy, rfl⟩, hyx⟩, rfl⟩
          exact ⟨⟨h1, y, hy, hyx⟩, h2⟩
        · rintro ⟨⟨h1, y, hy, rfl⟩, h2⟩
          exact ⟨(euclidean.toMixed K).symm (mixedEmbedding K y),
            ⟨⟨by simpa using h1, by simpa using h2⟩, ⟨(y : K), by simp [hy], by simp⟩⟩, by simp⟩
      exact Nat.card_congr hEquiv
    -- Step D: `{a : idealSet K J // norm a ≤ c}` = `{I // J ∣ I ∧ IsPrincipal I ∧ absNorm I ≤ c} * torsionOrder K`
    have heq3 : Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ c} =
        Nat.card {I : (Ideal (𝓞 K))⁰ //
          Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (m : ℝ) ∧ ClassGroup.mk0 I = C_cls} * torsionOrder K := by
      rw [← card_isPrincipal_dvd_norm_le K J c]
      congr 1
      symm
      simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
      refine Nat.card_congr ?_
      refine ((Equiv.dvd J).subtypeEquiv fun I => ?_).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ => J ∣ I) _)
      rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
      simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ,
        inv_mul_eq_one, Nat.cast_mul, c, mul_comm (m : ℝ), eq_comm, and_comm, and_congr_left_iff]
      exact fun _ => (mul_le_mul_iff_of_pos_left hJnorm_pos).symm
    rw [heq1, heq2, heq3]
  have hlat := hC_lat t ht_ge1
  rw [hcard_eq, Nat.cast_mul, hcard_ι, ht_pow_d, ht_pow_d1, hvol_S] at hlat
  have hmain_eq : c * (((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K) /
      Real.sqrt |discr K|) / Jnorm) =
      ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K) /
        (torsionOrder K * Real.sqrt |discr K|)) * (m : ℝ) * (torsionOrder K : ℝ) := by
    simp only [c]
    field_simp [hJnorm_pos.ne', hw_pos.ne', hsqrt_ne]
  rw [hmain_eq, ← sub_mul, abs_mul, abs_of_pos hw_pos] at hlat
  have hpow_mul : c ^ (1 - 1 / (d : ℝ)) = Jnorm ^ (1 - 1 / (d : ℝ)) * (m : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    rw [show c = Jnorm * (m : ℝ) by ring, Real.mul_rpow hJnorm_pos.le (Nat.cast_nonneg m)]
  rw [hpow_mul] at hlat
  calc |(Nat.card {I : (Ideal (𝓞 K))⁰ //
          Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (m : ℝ) ∧ ClassGroup.mk0 I = C_cls} : ℝ) -
        ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K) /
          (torsionOrder K * Real.sqrt |discr K|)) * (m : ℝ)|
      ≤ (C_lat * (Jnorm ^ (1 - 1 / (d : ℝ)) * (m : ℝ) ^ (1 - 1 / (d : ℝ)))) / (torsionOrder K : ℝ) :=
        (le_div_iff₀ hw_pos).mpr hlat
    _ = (C_lat * Jnorm ^ (1 - 1 / (d : ℝ)) / (torsionOrder K : ℝ)) * (m : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        ring

/-- **Weber Ideal Counting Error Bound**: for any number field `K` of degree `d ≥ 2`,
`#{I ≠ 0 : absNorm I ≤ m} = dedekindZeta_residue K * m + O(m^{1 - 1/d})`. -/
theorem weber_ideal_counting_error (K : Type*) [Field K] [NumberField K]
    (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ m} : ℝ) -
        NumberField.dedekindZeta_residue K * (m : ℝ)| ≤
        C * (m : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
  classical
  let d : ℕ := Module.finrank ℚ K
  have hclass_err := weber_class_counting_error K hd
  choose C_cls hC_cls using hclass_err
  refine ⟨∑ C : ClassGroup (𝓞 K), C_cls C, Finset.sum_nonneg fun C _ => (hC_cls C).1, fun m => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : IsEmpty {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 0} :=
      ⟨fun I => by have := Ideal.absNorm_pos_of_nonZeroDivisors I.1; have := I.2; omega⟩
    let : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 0} := @Fintype.ofIsEmpty _ hemp
    have hcard0 : Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 0} = 0 := by
      rw [Nat.card_eq_fintype_card]
      exact @Fintype.card_eq_zero _ _ hemp
    rw [hcard0]
    simp only [Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun C _ => (hC_cls C).1) (Real.rpow_nonneg le_rfl _)
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hcard_sum :
        (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ m} : ℝ) =
          ∑ C : ClassGroup (𝓞 K),
            (Nat.card {I : (Ideal (𝓞 K))⁰ //
              Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (m : ℝ) ∧ ClassGroup.mk0 I = C} : ℝ) := by
      let : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ m} :=
        @Fintype.ofFinite _ (Ideal.finite_setOfPred_absNorm_le₀ m)
      have hcast_le : ∀ I : (Ideal (𝓞 K))⁰,
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (m : ℝ) ↔ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ m :=
        fun _ => Nat.cast_le
      simp_rw [hcast_le]
      let e := fun C : ClassGroup (𝓞 K) => Equiv.subtypeSubtypeEquivSubtypeInter
        (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm I.1 ≤ m) (fun I => ClassGroup.mk0 I = C)
      simp_rw [← Nat.card_congr (e _), Nat.card_eq_fintype_card, Fintype.subtype_card]
      rw [Fintype.card, Finset.card_eq_sum_card_fiberwise (f := fun I => ClassGroup.mk0 I.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Nat.cast_sum]
    have hres_sum : NumberField.dedekindZeta_residue K * (m : ℝ) =
        ∑ _C : ClassGroup (𝓞 K),
          ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K) /
            (torsionOrder K * Real.sqrt |discr K|)) * (m : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NumberField.dedekindZeta_residue_def]
      change ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K *
          (Fintype.card (ClassGroup (𝓞 K)) : ℝ)) /
        (torsionOrder K * Real.sqrt |discr K|)) * (m : ℝ) = _
      ring
    rw [hcard_sum, hres_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    calc |∑ C : ClassGroup (𝓞 K),
            ((Nat.card {I : (Ideal (𝓞 K))⁰ //
                Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (m : ℝ) ∧ ClassGroup.mk0 I = C} : ℝ) -
              ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K) /
                (torsionOrder K * Real.sqrt |discr K|)) * (m : ℝ))|
        ≤ ∑ C : ClassGroup (𝓞 K),
            |(Nat.card {I : (Ideal (𝓞 K))⁰ //
                Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (m : ℝ) ∧ ClassGroup.mk0 I = C} : ℝ) -
              ((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K) /
                (torsionOrder K * Real.sqrt |discr K|)) * (m : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ C : ClassGroup (𝓞 K), C_cls C * (m : ℝ) ^ (1 - 1 / (d : ℝ)) :=
          Finset.sum_le_sum fun C _ => (hC_cls C).2 m hm1

end WeberError

/-! ### Section 6: Number Field Mertens & Kummer-Dedekind Bridge -/

section NumberFieldBridge

open scoped nonZeroDivisors
open NumberField Ideal UniqueFactorizationMonoid

/-- Number of nonzero prime ideals of `𝓞 K` with absolute norm equal to `n`. -/
noncomputable def primeIdealNormCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = n}

/-- Number of nonzero integral ideals of `𝓞 K` with absolute norm at most `m`. -/
noncomputable def idealNormCount (K : Type*) [Field K] [NumberField K] (m : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ m}

private lemma liesOver_span_of_prime_mem {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) {p : ℕ} (hp : p.Prime) (hpP : (p : 𝓞 K) ∈ P) :
    P.LiesOver (Ideal.span {(p : ℤ)}) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.ne_zero])
  have hle : Ideal.span {(p : ℤ)} ≤ P.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change (p : ℤ) ∈ P.under ℤ
    rw [Ideal.mem_under]
    simpa using hpP
  have hne : P.under ℤ ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℤ) ∈ P.under ℤ := htop ▸ Submodule.mem_top
    rw [Ideal.mem_under, map_one] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  exact ⟨hmax.eq_of_le hne hle⟩

private lemma primeIdealNormCount_props (K : Type*) [Field K] [NumberField K] :
    primeIdealNormCount K 0 = 0 ∧
    primeIdealNormCount K 1 = 0 ∧
    (∀ n : ℕ, primeIdealNormCount K n ≤ Module.finrank ℚ K) ∧
    (∀ n : ℕ, primeIdealNormCount K n ≠ 0 →
      ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ f ≤ Module.finrank ℚ K ∧ n = p ^ f) := by
  classical
  have h0 : primeIdealNormCount K 0 = 0 := by
    unfold primeIdealNormCount
    have hemp : IsEmpty {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = 0} :=
      ⟨fun P => P.2.2.1 (Ideal.absNorm_eq_zero_iff.mp P.2.2.2)⟩
    exact @Nat.card_of_isEmpty _ hemp
  have h1 : primeIdealNormCount K 1 = 0 := by
    unfold primeIdealNormCount
    have hemp : IsEmpty {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = 1} :=
      ⟨fun P => P.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp P.2.2.2)⟩
    exact @Nat.card_of_isEmpty _ hemp
  have hover_card : ∀ p : ℕ, p.Prime →
      Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) ≤ Module.finrank ℚ K ∧
      ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.1.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)).isMaximal (by simp [hp.ne_zero])
    have hfin : Finite ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
      have hp0 : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by simp [hp.ne_zero]
      have hsub : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K) : Set (Ideal (𝓞 K))) ⊆
          {P : Ideal (𝓞 K) | Ideal.absNorm P ≤ p ^ Module.finrank ℚ K} := by
        intro P hP
        haveI : P.IsPrime := hP.1
        haveI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
        have hdvd : Ideal.span {(p : 𝓞 K)} ≤ P := by
          rw [Ideal.span_le, Set.singleton_subset_iff]
          have hmem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
          have : (p : ℤ) ∈ P.under ℤ := hP.2.over ▸ hmem
          simpa [Ideal.mem_under] using this
        have habs_dvd : Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
          Ideal.absNorm_dvd_absNorm_of_le hdvd
        have hspan_norm : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
          rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
        rw [Set.mem_setOf_eq, ← hspan_norm]
        exact Nat.le_of_dvd (by rw [hspan_norm]; exact pow_pos hp.pos _) habs_dvd
      exact (Ideal.finite_setOfPred_absNorm_le (p ^ Module.finrank ℚ K)).subset hsub
    letI : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := Fintype.ofFinite _
    have hsum : ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = Module.finrank ℚ K := by
      rw [← NumberField.RingOfIntegers.rank]
      exact Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (p := Ideal.span {(p : ℤ)})
    have hterm_pos : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        1 ≤ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := fun q => by
      haveI : q.1.IsPrime := q.2.1
      have h1 := Ideal.ramificationIdx_pos (R := ℤ) (q := q.1)
      have h2 := Ideal.inertiaDeg_pos (R := ℤ) (q := q.1)
      exact Nat.mul_pos h1 h2
    refine ⟨?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, ← hsum, ← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun q _ => hterm_pos q
    · intro q
      haveI : q.1.IsPrime := q.2.1
      have h1 : 1 ≤ q.1.ramificationIdx ℤ := Ideal.ramificationIdx_pos (R := ℤ) (q := q.1)
      have hle1 : q.1.inertiaDeg ℤ ≤ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
        Nat.le_mul_of_pos_left _ h1
      have hle2 : q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ ≤
          ∑ r : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
            r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ :=
        Finset.single_le_sum
          (f := fun r : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
            r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      omega
  have hmain : ∀ n : ℕ, primeIdealNormCount K n ≠ 0 →
      primeIdealNormCount K n ≤ Module.finrank ℚ K ∧
      ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ f ≤ Module.finrank ℚ K ∧ n = p ^ f := by
    intro n hn
    have hne : Nonempty {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = n} :=
      Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hn) |>.1
    obtain ⟨⟨P₀, hP₀_pr, hP₀_ne, hP₀_norm⟩⟩ := hne
    haveI : P₀.IsMaximal := hP₀_pr.isMaximal hP₀_ne
    obtain ⟨p, f, hf_pos, hpP₀, hp_pr, hP₀_eq⟩ := Ideal.exists_prime_and_absNorm_eq_pow P₀
    have hn_eq : n = p ^ f := hP₀_norm.symm.trans hP₀_eq
    haveI : P₀.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_span_of_prime_mem hP₀_pr hp_pr hpP₀
    have hf_eq : f = P₀.inertiaDeg ℤ := by
      have h1 : (p : ℤ).natAbs ^ P₀.inertiaDeg ℤ = Ideal.absNorm P₀ :=
        Ideal.natAbs_pow_inertiaDeg (p : ℤ) P₀
      simp only [Int.natAbs_natCast] at h1
      rw [hP₀_eq] at h1
      exact (Nat.pow_right_injective hp_pr.two_le h1).symm
    obtain ⟨hcard_le, hdeg_le⟩ := hover_card p hp_pr
    have hf_le : f ≤ Module.finrank ℚ K := by
      rw [hf_eq]
      exact hdeg_le ⟨P₀, hP₀_pr, inferInstance⟩
    -- Embed `{P // P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P = n}` into `(span {p}).primesOver (𝓞 K)`
    have hinj : Function.Injective (fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = n} =>
        (⟨P.1, P.2.1, liesOver_span_of_prime_mem P.2.1 hp_pr (by
          have hmem : ((p ^ f : ℕ) : 𝓞 K) ∈ P.1 := by
            simpa only [P.2.2.2, hn_eq] using Ideal.absNorm_mem P.1
          rw [Nat.cast_pow] at hmem
          exact P.2.1.mem_of_pow_mem f hmem)⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))) := by
      intro P₁ P₂ heq
      apply Subtype.ext
      exact congr_arg (fun Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) => Q.1) heq
    have hfin_over : Finite ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
      haveI : Fact p.Prime := ⟨hp_pr⟩
      have hsub : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K) : Set (Ideal (𝓞 K))) ⊆
          {P : Ideal (𝓞 K) | Ideal.absNorm P ≤ p ^ Module.finrank ℚ K} := by
        intro P hP
        have hdvd : Ideal.span {(p : 𝓞 K)} ≤ P := by
          rw [Ideal.span_le, Set.singleton_subset_iff]
          have hmem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
          have : (p : ℤ) ∈ P.under ℤ := hP.2.over ▸ hmem
          simpa [Ideal.mem_under] using this
        have habs_dvd : Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
          Ideal.absNorm_dvd_absNorm_of_le hdvd
        have hspan_norm : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
          rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
        rw [Set.mem_setOf_eq, ← hspan_norm]
        exact Nat.le_of_dvd (by rw [hspan_norm]; exact pow_pos hp_pr.pos _) habs_dvd
      exact (Ideal.finite_setOfPred_absNorm_le (p ^ Module.finrank ℚ K)).subset hsub
    have hcard : primeIdealNormCount K n ≤ Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
      Nat.card_le_card_of_injective _ hinj
    exact ⟨hcard.trans hcard_le, p, f, hp_pr, hf_pos, hf_le, hn_eq⟩
  refine ⟨h0, h1, fun n => ?_, fun n hn => (hmain n hn).2⟩
  by_cases hn : primeIdealNormCount K n = 0
  · rw [hn]; exact Nat.zero_le _
  · exact (hmain n hn).1

set_option maxHeartbeats 2000000 in
private lemma ideal_log_norm_identity (K : Type*) [Field K] [NumberField K] (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, ((idealNormCount K m : ℝ) - (idealNormCount K (m - 1) : ℝ)) * Real.log (m : ℝ) =
      ∑ n ∈ Finset.Icc 2 N, (primeIdealNormCount K n : ℝ) * Real.log (n : ℝ) *
        (∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (idealNormCount K (N / n ^ k) : ℝ)) := by
  classical
  have hfin_I : ∀ B : ℕ, ({I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) ≤ B}).Finite :=
    Ideal.finite_setOfPred_absNorm_le₀
  let IdealsN : Finset (Ideal (𝓞 K))⁰ := (hfin_I N).toFinset
  have hmem_IdealsN : ∀ I : (Ideal (𝓞 K))⁰, I ∈ IdealsN ↔ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N := by
    intro I; simp only [IdealsN, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have hfin_P : ({P : Ideal (𝓞 K) | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ N}).Finite :=
    (Ideal.finite_setOfPred_absNorm_le N).subset fun P hP => hP.2.2
  let PrimesN : Finset (Ideal (𝓞 K)) := hfin_P.toFinset
  -- Step 1: LHS = `∑ I ∈ IdealsN, Real.log (I.1.absNorm)`
  have hlhs : ∑ m ∈ Finset.Icc 1 N,
      ((idealNormCount K m : ℝ) - (idealNormCount K (m - 1) : ℝ)) * Real.log (m : ℝ) =
      ∑ I ∈ IdealsN, Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
    have hdiff_eq : ∀ m ∈ Finset.Icc 1 N,
        (idealNormCount K m : ℝ) - (idealNormCount K (m - 1) : ℝ) =
          ((IdealsN.filter (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = m)).card : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      let Sm := (hfin_I m).toFinset
      let Sm1 := (hfin_I (m - 1)).toFinset
      let Fm := IdealsN.filter (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = m)
      have hcard_m : idealNormCount K m = Sm.card := by
        unfold idealNormCount
        have hEq : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ m} ≃ (Sm : Type _) :=
          { toFun := fun I => ⟨I.1, (hfin_I m).mem_toFinset.mpr I.2⟩
            invFun := fun I => ⟨I.1, (hfin_I m).mem_toFinset.mp I.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr hEq, Nat.card_eq_fintype_card, Fintype.card_coe]
      have hcard_m1 : idealNormCount K (m - 1) = Sm1.card := by
        unfold idealNormCount
        have hEq : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ m - 1} ≃ (Sm1 : Type _) :=
          { toFun := fun I => ⟨I.1, (hfin_I (m - 1)).mem_toFinset.mpr I.2⟩
            invFun := fun I => ⟨I.1, (hfin_I (m - 1)).mem_toFinset.mp I.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr hEq, Nat.card_eq_fintype_card, Fintype.card_coe]
      have hunion : Sm = Sm1 ∪ Fm := by
        ext I
        simp only [Sm, Sm1, Fm, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_union,
          Finset.mem_filter, hmem_IdealsN]
        omega
      have hdisj : Disjoint Sm1 Fm := by
        rw [Finset.disjoint_left]
        intro I h1 h2
        simp only [Sm1, Fm, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter,
          hmem_IdealsN] at h1 h2
        omega
      have hnat : Sm.card = Sm1.card + Fm.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      change (idealNormCount K m : ℝ) - (idealNormCount K (m - 1) : ℝ) = (Fm.card : ℝ)
      rw [hcard_m, hcard_m1, hnat, Nat.cast_add]
      ring
    calc ∑ m ∈ Finset.Icc 1 N,
            ((idealNormCount K m : ℝ) - (idealNormCount K (m - 1) : ℝ)) * Real.log (m : ℝ)
        = ∑ m ∈ Finset.Icc 1 N,
            ((IdealsN.filter (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = m)).card : ℝ) *
              Real.log (m : ℝ) :=
          Finset.sum_congr rfl fun m hm => by rw [hdiff_eq m hm]
      _ = ∑ m ∈ Finset.Icc 1 N,
            ∑ I ∈ IdealsN.filter (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = m),
              Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]]
          simp
      _ = ∑ I ∈ IdealsN, Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := IdealsN) (t := Finset.Icc 1 N)
            (g := fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)))
            (fun I hI => Finset.mem_Icc.mpr ⟨Ideal.absNorm_pos_of_nonZeroDivisors I, (hmem_IdealsN I).mp hI⟩)]
  rw [hlhs]
  -- Step 2: Factor each `I ∈ IdealsN` via `normalizedFactors`
  have hlog_I : ∀ I ∈ IdealsN,
      Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) =
        ∑ P ∈ PrimesN, Real.log (Ideal.absNorm P : ℝ) *
          (((Finset.Icc 1 N).filter (fun k => P ^ k ∣ (I : Ideal (𝓞 K)))).card : ℝ) := by
    intro I hI
    have hI_le : Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N := (hmem_IdealsN I).mp hI
    have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    have hprod : (normalizedFactors (I : Ideal (𝓞 K))).prod = (I : Ideal (𝓞 K)) :=
      Ideal.prod_normalizedFactors_eq_self hI_ne
    have hnorm_prod : Ideal.absNorm (I : Ideal (𝓞 K)) =
        ∏ P ∈ (normalizedFactors (I : Ideal (𝓞 K))).toFinset,
          (Ideal.absNorm P) ^ ((normalizedFactors (I : Ideal (𝓞 K))).count P) := by
      have h1 : (I : Ideal (𝓞 K)) =
          ∏ P ∈ (normalizedFactors (I : Ideal (𝓞 K))).toFinset,
            P ^ ((normalizedFactors (I : Ideal (𝓞 K))).count P) :=
        hprod.symm.trans (Finset.prod_multiset_count _)
      conv_lhs => rw [h1]
      rw [map_prod]
      refine Finset.prod_congr rfl fun P _ => map_pow Ideal.absNorm P _
    have hlog_finset : Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) =
        ∑ P ∈ (normalizedFactors (I : Ideal (𝓞 K))).toFinset,
          ((normalizedFactors (I : Ideal (𝓞 K))).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      rw [hnorm_prod, Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun P _ => by rw [Nat.cast_pow, Real.log_pow]
      · intro P hP
        rw [Multiset.mem_toFinset] at hP
        have hP_ne : P ≠ ⊥ := (prime_of_normalized_factor P hP).ne_zero
        exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.mpr hP_ne))
    rw [hlog_finset]
    have hsub : (normalizedFactors (I : Ideal (𝓞 K))).toFinset ⊆ PrimesN := by
      intro P hP
      rw [Multiset.mem_toFinset] at hP
      have hP_prime : Prime P := prime_of_normalized_factor P hP
      have hP_ne : P ≠ ⊥ := hP_prime.ne_zero
      have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP_prime
      have hP_dvd : P ∣ (I : Ideal (𝓞 K)) := dvd_of_mem_normalizedFactors hP
      have hP_norm_dvd : Ideal.absNorm P ∣ Ideal.absNorm (I : Ideal (𝓞 K)) :=
        map_dvd Ideal.absNorm hP_dvd
      have hP_le : Ideal.absNorm P ≤ N :=
        (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) hP_norm_dvd).trans hI_le
      exact hfin_P.mem_toFinset.mpr ⟨hP_isPrime, hP_ne, hP_le⟩
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun P hP => ?_
      have hP_mem := hfin_P.mem_toFinset.mp hP
      have hP_prime : Prime P := Ideal.prime_of_isPrime hP_mem.2.1 hP_mem.1
      have hP_irr : Irreducible P := hP_prime.irreducible
      have hP_norm_ge2 : 2 ≤ Ideal.absNorm P := by
        have hpos : 0 < Ideal.absNorm P := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP_mem.2.1)
        have hne1 : Ideal.absNorm P ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr hP_mem.1.ne_top
        omega
      have hcard : ((Finset.Icc 1 N).filter (fun k => P ^ k ∣ (I : Ideal (𝓞 K)))).card =
          (normalizedFactors (I : Ideal (𝓞 K))).count P := by
        have hset : (Finset.Icc 1 N).filter (fun k => P ^ k ∣ (I : Ideal (𝓞 K))) =
            Finset.Icc 1 ((normalizedFactors (I : Ideal (𝓞 K))).count P) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hdvd_iff : P ^ k ∣ (I : Ideal (𝓞 K)) ↔ k ≤ (normalizedFactors (I : Ideal (𝓞 K))).count P := by
            rw [pow_dvd_iff_le_emultiplicity,
              emultiplicity_eq_count_normalizedFactors hP_irr hI_ne,
              normalize_eq P, Nat.cast_le]
          rw [hdvd_iff]
          constructor
          · rintro ⟨⟨hk1, _⟩, hkle⟩; exact ⟨hk1, hkle⟩
          · rintro ⟨hk1, hkle⟩
            refine ⟨⟨hk1, ?_⟩, hkle⟩
            have hPk_dvd : P ^ k ∣ (I : Ideal (𝓞 K)) := hdvd_iff.mpr hkle
            have hnorm_dvd : (Ideal.absNorm P) ^ k ∣ Ideal.absNorm (I : Ideal (𝓞 K)) := by
              rw [← map_pow]; exact map_dvd Ideal.absNorm hPk_dvd
            have hpow_le : (Ideal.absNorm P) ^ k ≤ N :=
              (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) hnorm_dvd).trans hI_le
            have hk_le : k ≤ (Ideal.absNorm P) ^ k :=
              le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hP_norm_ge2 k)
            omega
        rw [hset, Nat.card_Icc]; omega
      rw [hcard, mul_comm]
    · intro P _ hnot
      rw [Multiset.mem_toFinset] at hnot
      rw [Multiset.count_eq_zero.mpr hnot]
      simp
  -- Step 3: Swap sums and count multiples of `P^k` via `Equiv.dvd`
  calc ∑ I ∈ IdealsN, Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)
      = ∑ I ∈ IdealsN, ∑ P ∈ PrimesN, Real.log (Ideal.absNorm P : ℝ) *
          (((Finset.Icc 1 N).filter (fun k => P ^ k ∣ (I : Ideal (𝓞 K)))).card : ℝ) :=
        Finset.sum_congr rfl hlog_I
    _ = ∑ P ∈ PrimesN, Real.log (Ideal.absNorm P : ℝ) *
          ∑ I ∈ IdealsN, (((Finset.Icc 1 N).filter (fun k => P ^ k ∣ (I : Ideal (𝓞 K)))).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ P ∈ PrimesN, Real.log (Ideal.absNorm P : ℝ) *
          ∑ k ∈ (Finset.Icc 1 N).filter (fun k => (Ideal.absNorm P) ^ k ≤ N),
            (idealNormCount K (N / (Ideal.absNorm P) ^ k) : ℝ) := by
        refine Finset.sum_congr rfl fun P hP => ?_
        congr 1
        have hP_mem := hfin_P.mem_toFinset.mp hP
        have hswap : ∑ I ∈ IdealsN, (((Finset.Icc 1 N).filter (fun k => P ^ k ∣ (I : Ideal (𝓞 K)))).card : ℝ) =
            ∑ k ∈ Finset.Icc 1 N, (((IdealsN.filter (fun I : (Ideal (𝓞 K))⁰ => P ^ k ∣ (I : Ideal (𝓞 K)))).card : ℝ)) := by
          have hl : ∀ I ∈ IdealsN,
              (((Finset.Icc 1 N).filter (fun k => P ^ k ∣ (I : Ideal (𝓞 K)))).card : ℝ) =
                ∑ k ∈ Finset.Icc 1 N, if P ^ k ∣ (I : Ideal (𝓞 K)) then (1 : ℝ) else 0 := by
            intro I _
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
          have hr : ∀ k ∈ Finset.Icc 1 N,
              ((IdealsN.filter (fun I : (Ideal (𝓞 K))⁰ => P ^ k ∣ (I : Ideal (𝓞 K)))).card : ℝ) =
                ∑ I ∈ IdealsN, if P ^ k ∣ (I : Ideal (𝓞 K)) then (1 : ℝ) else 0 := by
            intro k _
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp
          rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, Finset.sum_comm]
        rw [hswap]
        have hzero : ∀ k ∈ Finset.Icc 1 N, ¬ (Ideal.absNorm P) ^ k ≤ N →
            ((IdealsN.filter (fun I : (Ideal (𝓞 K))⁰ => P ^ k ∣ (I : Ideal (𝓞 K)))).card : ℝ) = 0 := by
          intro k _ hnot
          have hemp : IdealsN.filter (fun I : (Ideal (𝓞 K))⁰ => P ^ k ∣ (I : Ideal (𝓞 K))) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro I hI hdvd
            have hI_le : Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N := (hmem_IdealsN I).mp hI
            have hnorm_dvd : (Ideal.absNorm P) ^ k ∣ Ideal.absNorm (I : Ideal (𝓞 K)) := by
              rw [← map_pow]; exact map_dvd Ideal.absNorm hdvd
            exact hnot ((Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) hnorm_dvd).trans hI_le)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hnk =>
          hzero k hk (by simp only [Finset.mem_filter, hk, true_and] at hnk; exact hnk))]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have hPk_ne : P ^ k ≠ ⊥ := pow_ne_zero k hP_mem.2.1
        let Pk : (Ideal (𝓞 K))⁰ := ⟨P ^ k, mem_nonZeroDivisors_iff_ne_zero.mpr hPk_ne⟩
        have hPk_norm_pos : 0 < (Ideal.absNorm P) ^ k :=
          pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP_mem.2.1)) k
        have hEquiv : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N / (Ideal.absNorm P) ^ k} ≃
            (IdealsN.filter (fun I : (Ideal (𝓞 K))⁰ => P ^ k ∣ (I : Ideal (𝓞 K))) : Type _) :=
          { toFun := fun J =>
              ⟨Pk * J.1, Finset.mem_filter.mpr ⟨(hmem_IdealsN _).mpr (by
                show Ideal.absNorm ((Pk : Ideal (𝓞 K)) * (J.1 : Ideal (𝓞 K))) ≤ N
                rw [map_mul, show Ideal.absNorm (Pk : Ideal (𝓞 K)) = (Ideal.absNorm P) ^ k by
                  simp [Pk, map_pow]]
                simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hPk_norm_pos).mp J.2),
                ⟨(J.1 : Ideal (𝓞 K)), rfl⟩⟩⟩
            invFun := fun I =>
              let J0 : (Ideal (𝓞 K))⁰ := (Equiv.dvd Pk).symm
                ⟨I.1, nonZeroDivisors_dvd_iff_dvd_coe.mpr (Finset.mem_filter.mp I.2).2⟩
              ⟨J0, by
                have hmul : Pk * J0 = I.1 := by
                  have := (Equiv.dvd Pk).apply_symm_apply
                    ⟨I.1, nonZeroDivisors_dvd_iff_dvd_coe.mpr (Finset.mem_filter.mp I.2).2⟩
                  exact congr_arg Subtype.val this
                have hI_le : Ideal.absNorm (I.1 : Ideal (𝓞 K)) ≤ N :=
                  (hmem_IdealsN _).mp (Finset.mem_filter.mp I.2).1
                rw [Nat.le_div_iff_mul_le hPk_norm_pos, mul_comm]
                calc (Ideal.absNorm P) ^ k * Ideal.absNorm (J0 : Ideal (𝓞 K))
                    = Ideal.absNorm ((Pk : Ideal (𝓞 K)) * (J0 : Ideal (𝓞 K))) := by
                        rw [map_mul]; simp [Pk, map_pow]
                  _ = Ideal.absNorm (I.1 : Ideal (𝓞 K)) := by rw [← Submonoid.coe_mul, hmul]
                  _ ≤ N := hI_le⟩
            left_inv := fun J => by
              apply Subtype.ext
              exact (Equiv.dvd Pk).symm_apply_apply J.1
            right_inv := fun I => by
              apply Subtype.ext
              have := (Equiv.dvd Pk).apply_symm_apply
                ⟨I.1, nonZeroDivisors_dvd_iff_dvd_coe.mpr (Finset.mem_filter.mp I.2).2⟩
              exact congr_arg (fun J : {J : (Ideal (𝓞 K))⁰ // Pk ∣ J} => J.1) this }
        unfold idealNormCount
        simpa only [Nat.card_eq_finsetCard] using (Nat.card_congr hEquiv).symm
    _ = ∑ n ∈ Finset.Icc 2 N, (primeIdealNormCount K n : ℝ) * Real.log (n : ℝ) *
          ∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (idealNormCount K (N / n ^ k) : ℝ) := by
        symm
        calc ∑ n ∈ Finset.Icc 2 N, (primeIdealNormCount K n : ℝ) * Real.log (n : ℝ) *
                ∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ^ k ≤ N), (idealNormCount K (N / n ^ k) : ℝ)
            = ∑ n ∈ Finset.Icc 2 N,
                ∑ P ∈ PrimesN.filter (fun P => Ideal.absNorm P = n),
                  Real.log (Ideal.absNorm P : ℝ) *
                    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => (Ideal.absNorm P) ^ k ≤ N),
                      (idealNormCount K (N / (Ideal.absNorm P) ^ k) : ℝ) := by
                refine Finset.sum_congr rfl fun n hn => ?_
                have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
                have hcard_eq : (PrimesN.filter (fun P => Ideal.absNorm P = n)).card =
                    primeIdealNormCount K n := by
                  unfold primeIdealNormCount
                  have hEquiv : (PrimesN.filter (fun P => Ideal.absNorm P = n) : Type _) ≃
                      {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = n} :=
                    { toFun := fun P =>
                        let h := Finset.mem_filter.mp P.2
                        let hp := hfin_P.mem_toFinset.mp h.1
                        ⟨P.1, hp.1, hp.2.1, h.2⟩
                      invFun := fun P =>
                        ⟨P.1, Finset.mem_filter.mpr ⟨hfin_P.mem_toFinset.mpr
                          ⟨P.2.1, P.2.2.1, le_of_eq_of_le P.2.2.2 hnN⟩, P.2.2.2⟩⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
                  simpa only [Nat.card_eq_finsetCard] using Nat.card_congr hEquiv
                conv_rhs =>
                  rw [Finset.sum_congr rfl fun (P : Ideal (𝓞 K)) hP => by rw [(Finset.mem_filter.mp hP).2]]
                simp only [Finset.sum_const, nsmul_eq_mul]
                rw [hcard_eq]
                ring
          _ = ∑ P ∈ PrimesN, Real.log (Ideal.absNorm P : ℝ) *
                ∑ k ∈ (Finset.Icc 1 N).filter (fun k => (Ideal.absNorm P) ^ k ≤ N),
                  (idealNormCount K (N / (Ideal.absNorm P) ^ k) : ℝ) := by
                rw [← Finset.sum_fiberwise_of_maps_to (s := PrimesN) (t := Finset.Icc 2 N)
                  (g := fun P : Ideal (𝓞 K) => Ideal.absNorm P) (fun P hP => by
                    have hp := hfin_P.mem_toFinset.mp hP
                    have hpos : 0 < Ideal.absNorm P :=
                      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp.2.1)
                    have hne1 : Ideal.absNorm P ≠ 1 :=
                      Ideal.absNorm_eq_one_iff.not.mpr hp.1.ne_top
                    exact Finset.mem_Icc.mpr ⟨by omega, hp.2.2⟩)]

/-- For any number field `K` of degree `d ≥ 2`, `∑_{p ≤ x} (a_K(p) - 1) / p` converges. -/
theorem number_field_prime_sum_converges (K : Type*) [Field K] [NumberField K]
    (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ L : ℝ, Tendsto (fun x : ℕ =>
      ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        ((primeIdealNormCount K p : ℝ) - 1) / (p : ℝ)) atTop (𝓝 L) := by
  let d : ℕ := Module.finrank ℚ K
  have hd1 : 1 ≤ d := by omega
  obtain ⟨ha0, ha1, ha_le, ha_supp⟩ := primeIdealNormCount_props K
  obtain ⟨C_w, hC_w_nn, hC_w⟩ := weber_ideal_counting_error K hd
  let δ : ℝ := min (1 / (d : ℝ)) (1 / 3)
  have hδ0 : 0 < δ := lt_min (one_div_pos.mpr (by positivity)) (by norm_num)
  have hδ1 : δ ≤ 1 / 3 := min_le_right _ _
  have hI0 : idealNormCount K 0 = 0 := by
    have hemp : IsEmpty {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 0} :=
      ⟨fun I => by have := Ideal.absNorm_pos_of_nonZeroDivisors I.1; have := I.2; omega⟩
    exact @Nat.card_of_isEmpty _ hemp
  have hweber : ∀ m : ℕ,
      |(idealNormCount K m : ℝ) - NumberField.dedekindZeta_residue K * (m : ℝ)| ≤
        C_w * (m : ℝ) ^ (1 - δ) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      rw [hI0]
      simp [Real.zero_rpow (by linarith : (1 : ℝ) - δ ≠ 0)]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      have hpow : (m : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (m : ℝ) ^ (1 - δ) :=
        Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [min_le_left (1 / (d : ℝ)) (1 / 3)])
      exact (hC_w m).trans (mul_le_mul_of_nonneg_left hpow hC_w_nn)
  have hres_pos : 0 < NumberField.dedekindZeta_residue K := by
    rw [NumberField.dedekindZeta_residue_def]
    have hreg : 0 < NumberField.Units.regulator K := NumberField.Units.regulator_pos K
    have htors : (0 : ℝ) < NumberField.Units.torsionOrder K :=
      Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K)
    have hdisc : 0 < Real.sqrt |(discr K : ℝ)| :=
      Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
    have hcls : (0 : ℝ) < classNumber K := Nat.cast_pos.mpr (classNumber_pos K)
    have hcard : (0 : ℝ) < Fintype.card (ClassGroup (𝓞 K)) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  obtain ⟨M_K, hM_K⟩ := abstract_mertens_first (primeIdealNormCount K) (idealNormCount K)
    d (NumberField.dedekindZeta_residue K) C_w δ hd1 hres_pos
    hC_w_nn hδ0 hδ1 hI0 ha0 ha1 ha_le ha_supp hweber (ideal_log_norm_identity K)
  obtain ⟨M_Q, hM_Q⟩ := mertens_first_rat
  let b : ℕ → ℝ := fun n =>
    ((primeIdealNormCount K n : ℝ) - ((if n.Prime then (1 : ℕ) else 0 : ℕ) : ℝ)) *
      Real.log (n : ℝ) / (n : ℝ)
  have hb_bound : ∀ N : ℕ, 2 ≤ N → |∑ n ∈ Finset.Icc 2 N, b n| ≤ max (M_K + M_Q) 0 := by
    intro N hN
    have h1 := hM_K N (by omega)
    have h2 := hM_Q N (by omega)
    have hsub : ∑ n ∈ Finset.Icc 2 N, b n =
        (∑ n ∈ Finset.Icc 2 N, (primeIdealNormCount K n : ℝ) * Real.log (n : ℝ) / (n : ℝ) -
          Real.log (N : ℝ)) -
        (∑ n ∈ Finset.Icc 2 N,
          ((if n.Prime then (1 : ℕ) else 0 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) -
          Real.log (N : ℝ)) := by
      have : ∑ n ∈ Finset.Icc 2 N, b n =
          ∑ n ∈ Finset.Icc 2 N, (primeIdealNormCount K n : ℝ) * Real.log (n : ℝ) / (n : ℝ) -
          ∑ n ∈ Finset.Icc 2 N,
            ((if n.Prime then (1 : ℕ) else 0 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by simp only [b]; ring
      linarith
    rw [hsub]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ M_K + M_Q := add_le_add h1 h2
      _ ≤ max (M_K + M_Q) 0 := le_max_left _ _
  obtain ⟨L₁, hL₁⟩ := tendsto_div_log_of_bounded_partial_sums b (max (M_K + M_Q) 0)
    (le_max_right _ _) hb_bound
  -- Rewrite `b n / log n` as `(a_K n - 1_{prime}) / n`
  have hL₁' : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 2 N,
        ((primeIdealNormCount K n : ℝ) - ((if n.Prime then (1 : ℕ) else 0 : ℕ) : ℝ)) / (n : ℝ))
      atTop (𝓝 L₁) := by
    refine hL₁.congr fun N => Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    simp only [b]
    field_simp [hlog_ne]
  -- Non-prime terms are summable: `∑_{n not prime} a_K(n) / n < ∞`
  let npTerm : ℕ → ℝ := fun n => if ¬ n.Prime then (primeIdealNormCount K n : ℝ) / (n : ℝ) else 0
  have hnp_summable : Summable npTerm := by
    have hS2 : Summable (fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    refine summable_of_sum_range_le (c := (d : ℝ) ^ 2 * ∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹)
      (fun n => by simp only [npTerm]; split_ifs <;> positivity) (fun M => ?_)
    let S_np := (Finset.range M).filter (fun n => ¬ n.Prime ∧ primeIdealNormCount K n ≠ 0)
    have heq1 : ∑ n ∈ Finset.range M, npTerm n =
        ∑ n ∈ S_np, (primeIdealNormCount K n : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_filter (s := Finset.range M) (p := fun n => ¬ n.Prime)]
      symm
      refine Finset.sum_subset (fun n hn => by
        simp only [S_np, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩) (fun n hn hns => ?_)
      simp only [S_np, Finset.mem_filter] at hn hns
      have h0 : primeIdealNormCount K n = 0 := by tauto
      simp [h0]
    rw [heq1]
    have hsub : S_np ⊆ (Finset.range M ×ˢ Finset.Icc 2 d).image (fun pf => pf.1 ^ pf.2) := by
      intro n hn
      simp only [S_np, Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨p, f, hp, hf1, hfd, rfl⟩ := ha_supp n hn.2.2
      have hf2 : 2 ≤ f := by
        by_contra hlt
        have hf_eq : f = 1 := by omega
        subst hf_eq; simp at hn; exact hn.2.1 hp
      have hpM : p < M := lt_of_le_of_lt (Nat.le_self_pow (by omega) p) hn.1
      exact Finset.mem_image.mpr ⟨(p, f), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hpM, Finset.mem_Icc.mpr ⟨hf2, hfd⟩⟩, rfl⟩
    calc ∑ n ∈ S_np, (primeIdealNormCount K n : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ (Finset.range M ×ˢ Finset.Icc 2 d).image (fun pf => pf.1 ^ pf.2),
            (primeIdealNormCount K n : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ pf ∈ Finset.range M ×ˢ Finset.Icc 2 d,
            (primeIdealNormCount K (pf.1 ^ pf.2) : ℝ) / ((pf.1 ^ pf.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ ≤ ∑ pf ∈ Finset.range M ×ˢ Finset.Icc 2 d, (d : ℝ) * ((pf.1 : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun pf hpf => ?_
          simp only [Finset.mem_product, Finset.mem_Icc] at hpf
          by_cases hp0 : pf.1 = 0
          · rw [hp0, zero_pow (by omega), Nat.cast_zero, div_zero]
            positivity
          · have hp1 : (1 : ℝ) ≤ pf.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0
            have hpow_ge : (pf.1 : ℝ) ^ 2 ≤ ((pf.1 ^ pf.2 : ℕ) : ℝ) := by
              rw [Nat.cast_pow]; exact pow_le_pow_right₀ hp1 hpf.2.1
            have ha_d : (primeIdealNormCount K (pf.1 ^ pf.2) : ℝ) ≤ d := by
              exact_mod_cast ha_le _
            rw [← div_eq_mul_inv]
            exact div_le_div₀ (Nat.cast_nonneg d) ha_d (by positivity) hpow_ge
      _ = ∑ _f ∈ Finset.Icc 2 d, (d : ℝ) * ∑ p ∈ Finset.range M, ((p : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_product_right]
          refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ _f ∈ Finset.Icc 2 d, (d : ℝ) * ∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun _ _ =>
            mul_le_mul_of_nonneg_left (hS2.sum_le_tsum _ fun _ _ => by positivity) (Nat.cast_nonneg d)
      _ ≤ (d : ℝ) ^ 2 * ∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.Icc 2 d).card : ℝ) ≤ d := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : d + 1 - 2 ≤ d)
          have htsum_nn : 0 ≤ ∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹ := tsum_nonneg fun _ => by positivity
          nlinarith [mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg d) htsum_nn)]
  -- Subtract the summable non-prime sum from `hL₁'`
  refine ⟨L₁ - ∑' n, npTerm n, ?_⟩
  have hsub_t := hL₁'.sub (tendsto_sum_range_add_one_of_summable hnp_summable)
  refine hsub_t.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hsplit : ∑ n ∈ Finset.Icc 2 x,
      ((primeIdealNormCount K n : ℝ) - ((if n.Prime then (1 : ℕ) else 0 : ℕ) : ℝ)) / (n : ℝ) =
      ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, ((primeIdealNormCount K p : ℝ) - 1) / (p : ℝ) +
      ∑ n ∈ Finset.range (x + 1), npTerm n := by
    have hrange_eq : ∑ n ∈ Finset.range (x + 1), npTerm n =
        ∑ n ∈ (Finset.Icc 2 x).filter (fun n => ¬ n.Prime), (primeIdealNormCount K n : ℝ) / (n : ℝ) := by
      have h0 : ∑ n ∈ Finset.range (x + 1), npTerm n =
          ∑ n ∈ (Finset.range (x + 1)).filter (fun n => ¬ n.Prime),
            (primeIdealNormCount K n : ℝ) / (n : ℝ) := by
        rw [Finset.sum_filter]
      rw [h0]
      symm
      refine Finset.sum_subset (fun n hn => by
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
        exact ⟨by omega, hn.2⟩)
        (fun n hn hni => ?_)
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn hni
      have hlt2 : n < 2 := by
        by_contra hge
        exact hni ⟨⟨by omega, by omega⟩, hn.2⟩
      interval_cases n <;> simp [ha0, ha1]
    have hprime_eq : (Finset.range (x + 1)).filter Nat.Prime = (Finset.Icc 2 x).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2.two_le, by omega⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨by omega, h2⟩⟩
    rw [hrange_eq, hprime_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 x) Nat.Prime]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
    · refine Finset.sum_congr rfl fun n hn => by simp [(Finset.mem_filter.mp hn).2]
  linarith

private lemma single_poly_deg_one (f : ℤ[X]) (hdeg : f.natDegree = 1) (hlc : 0 < f.leadingCoeff) :
    ∃ L : ℝ, Tendsto (fun x : ℕ =>
      ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, ((rootCount1 f p : ℝ) - 1) / (p : ℝ))
      atTop (𝓝 L) := by
  let a : ℤ := f.leadingCoeff
  let P₀ : ℕ := a.toNat
  have hrc1 : ∀ p : ℕ, p.Prime → P₀ < p → rootCount1 f p = 1 := by
    intro p hp hpP₀
    haveI : Fact p.Prime := ⟨hp⟩
    have ha_ndvd : ¬ (p : ℤ) ∣ a := by
      intro hdvd
      have ha_eq : (P₀ : ℤ) = a := Int.toNat_of_nonneg hlc.le
      rw [← ha_eq] at hdvd
      have hnat : p ∣ P₀ := Int.natCast_dvd_natCast.mp hdvd
      have hpos : 0 < P₀ := by omega
      exact absurd (Nat.le_of_dvd hpos hnat) (by omega)
    have ha_ne : (a : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hf_eq : f = C (f.coeff 0) + C a * X := by
      apply Polynomial.ext
      intro k
      rcases k with _ | _ | k
      · simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_X]
        simp [a, Polynomial.leadingCoeff, hdeg]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_X]
        simp
    let r0 : ZMod p := -(f.coeff 0 : ZMod p) * (a : ZMod p)⁻¹
    have hfilt : (Finset.range p).filter (fun n : ℕ => (p : ℤ) ∣ f.eval (n : ℤ)) = {r0.val} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      have hdvd_iff : (p : ℤ) ∣ f.eval (n : ℤ) ↔ (n : ZMod p) = r0 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hf_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Int.cast_add, Int.cast_mul, Int.cast_natCast]
        constructor
        · intro h
          have h1 : (a : ZMod p) * (n : ZMod p) = -(f.coeff 0 : ZMod p) := eq_neg_of_add_eq_zero_right h
          calc (n : ZMod p) = (a : ZMod p) * (n : ZMod p) * (a : ZMod p)⁻¹ := by
                rw [mul_right_comm, mul_inv_cancel₀ ha_ne, one_mul]
            _ = r0 := by rw [h1]
        · intro h
          rw [h]; simp only [r0]
          rw [mul_left_comm, mul_inv_cancel₀ ha_ne, mul_one, add_neg_cancel]
      rw [hdvd_iff]
      constructor
      · rintro ⟨hn, heq⟩
        rw [← ZMod.val_natCast_of_lt hn, heq]
      · rintro rfl
        exact ⟨r0.val_lt, ZMod.natCast_zmod_val r0⟩
    unfold rootCount1
    rw [hfilt, Finset.card_singleton]
  refine ⟨∑ p ∈ (Finset.range (P₀ + 1)).filter Nat.Prime, ((rootCount1 f p : ℝ) - 1) / (p : ℝ), ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop P₀] with x hx
  refine Finset.sum_subset (fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩)
    (fun p hp hp0 => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hp hp0
  have hgt : P₀ < p := by
    by_contra hle
    exact hp0 ⟨by omega, hp.2⟩
  rw [hrc1 p hp.2 hgt]
  simp

private lemma exponent_ne_zero_of_basis {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (bOK : Module.Basis ι ℤ (𝓞 K))
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (hθ : (θ : K) = pb.gen) :
    RingOfIntegers.exponent θ ≠ 0 := by
  let S : Subalgebra ℤ (𝓞 K) := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  have hθ_mem : θ ∈ S := Algebra.self_mem_adjoin_singleton ℤ θ
  have hclear : ∀ (M : ℕ),
      (∀ (j : ι) (i : Fin pb.dim), (pb.basis.repr (bOK j : K) i).den ∣ M) →
      ∀ j : ι, (M : 𝓞 K) * bOK j ∈ S := by
    intro M hdiv j
    let coeffZ : Fin pb.dim → ℤ := fun i =>
      (pb.basis.repr (bOK j : K) i).num * ((M / (pb.basis.repr (bOK j : K) i).den : ℕ) : ℤ)
    let elt : 𝓞 K := ∑ i : Fin pb.dim, ((coeffZ i : ℤ) : 𝓞 K) * θ ^ (i : ℕ)
    have helt_mem : elt ∈ S := by
      refine S.sum_mem fun i _ => S.mul_mem ?_ ?_
      · exact S.intCast_mem (coeffZ i)
      · exact S.pow_mem hθ_mem (i : ℕ)
    have helt_eq : elt = (M : 𝓞 K) * bOK j := by
      apply Subtype.ext
      have hrepr : (bOK j : K) = ∑ i : Fin pb.dim, pb.basis.repr (bOK j : K) i • pb.basis i :=
        (pb.basis.sum_repr (bOK j : K)).symm
      have hcoeZ : ∀ z : ℤ, (((z : 𝓞 K) : K)) = (z : K) := fun z =>
        map_intCast (algebraMap (𝓞 K) K) z
      have hcoeN : ∀ n : ℕ, (((n : 𝓞 K) : K)) = (n : K) := fun n =>
        map_natCast (algebraMap (𝓞 K) K) n
      calc (elt : K)
          = ∑ i : Fin pb.dim, ((coeffZ i : ℚ) • pb.basis i) := by
              simp only [elt, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul,
                map_pow, map_intCast, Algebra.smul_def]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [pb.basis_eq_pow, ← hθ]
        _ = ∑ i : Fin pb.dim, ((M : ℚ) * pb.basis.repr (bOK j : K) i) • pb.basis i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              have hdvd : (pb.basis.repr (bOK j : K) i).den ∣ M := hdiv j i
              have hden_ne : ((pb.basis.repr (bOK j : K) i).den : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Rat.pos _).ne'
              simp only [coeffZ, Int.cast_mul, Int.cast_natCast]
              rw [Nat.cast_div hdvd hden_ne]
              have hrat := Rat.num_div_den (pb.basis.repr (bOK j : K) i)
              calc ((pb.basis.repr (bOK j : K) i).num : ℚ) *
                      ((M : ℚ) / ((pb.basis.repr (bOK j : K) i).den : ℚ))
                  = (M : ℚ) * (((pb.basis.repr (bOK j : K) i).num : ℚ) /
                      ((pb.basis.repr (bOK j : K) i).den : ℚ)) := by ring
                _ = (M : ℚ) * pb.basis.repr (bOK j : K) i := by rw [hrat]
        _ = (M : ℚ) • (bOK j : K) := by
              conv_rhs => rw [hrepr, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => mul_smul _ _ _
        _ = (((M : 𝓞 K) * bOK j : 𝓞 K) : K) := by
              simp only [Algebra.smul_def, RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast]
    rwa [← helt_eq]
  have hM_exists : ∃ M : ℕ, 0 < M ∧ ∀ j : ι, (M : 𝓞 K) * bOK j ∈ S := by
    let M₀ : ℕ := ∏ j : ι, ∏ i : Fin pb.dim, (pb.basis.repr (bOK j : K) i).den
    refine ⟨M₀, Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.pos _, hclear M₀ fun j i => ?_⟩
    have h1 : (pb.basis.repr (bOK j : K) i).den ∣
        ∏ i' : Fin pb.dim, (pb.basis.repr (bOK j : K) i').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact h1.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  obtain ⟨M, hM_pos, hM_mem_basis⟩ := hM_exists
  have hM_cond : (M : 𝓞 K) ∈ conductor ℤ θ := by
    rw [mem_conductor_iff]
    intro x
    rw [← bOK.sum_repr x, Finset.mul_sum]
    refine S.sum_mem fun j _ => ?_
    rw [mul_smul_comm]
    exact S.smul_mem (hM_mem_basis j) _
  have hunder_ne : Ideal.under ℤ (conductor ℤ θ) ≠ ⊥ := by
    intro hbot
    have hmem : (M : ℤ) ∈ Ideal.under ℤ (conductor ℤ θ) := by
      rw [Ideal.mem_under]; simpa using hM_cond
    rw [hbot, Ideal.mem_bot] at hmem
    omega
  exact Ideal.absNorm_eq_zero_iff.not.mpr hunder_ne

private lemma single_poly_deg_ge_two (f : ℤ[X]) (hf : Irreducible f)
    (hdeg : 2 ≤ f.natDegree) (hlc : 0 < f.leadingCoeff) :
    ∃ L : ℝ, Tendsto (fun x : ℕ =>
      ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, ((rootCount1 f p : ℝ) - 1) / (p : ℝ))
      atTop (𝓝 L) := by
  classical
  let d : ℕ := f.natDegree
  let a : ℤ := f.leadingCoeff
  have ha_ne : a ≠ 0 := hlc.ne'
  have haQ_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
  -- Construct monic polynomial `g ∈ ℤ[X]` with `g(a X) = a^{d-1} f(X)`
  let g : ℤ[X] := ∑ k ∈ Finset.range d, C (a ^ (d - 1 - k) * f.coeff k) * X ^ k + X ^ d
  have hg_coeff : ∀ k : ℕ, g.coeff k =
      if k < d then a ^ (d - 1 - k) * f.coeff k else if k = d then 1 else 0 := by
    intro k
    rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have hsum : ∑ x ∈ Finset.range d, (C (a ^ (d - 1 - x) * f.coeff x) * X ^ x).coeff k =
        if k < d then a ^ (d - 1 - k) * f.coeff k else 0 := by
      by_cases hk : k < d
      · rw [if_pos hk, Finset.sum_eq_single k]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
        · intro b _ hbk
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hbk), mul_zero]
        · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
      · rw [if_neg hk, Finset.sum_eq_zero]
        intro b hb
        have hne : k ≠ b := by have := Finset.mem_range.mp hb; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    rw [hsum, Polynomial.coeff_X_pow]
    split_ifs <;> first | omega | ring
  have hg_natDegree : g.natDegree = d := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [hg_coeff]; split_ifs <;> omega
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hg_coeff]; simp
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_natDegree, hg_coeff]
    simp
  have hg_comp : ∀ (R : Type) [CommRing R] (φ : ℤ →+* R) (t : R),
      (g.map φ).eval (φ a * t) = φ a ^ (d - 1) * (f.map φ).eval t := by
    intro R _ φ t
    have hf_sum : f = ∑ k ∈ Finset.range (d + 1), C (f.coeff k) * X ^ k :=
      Polynomial.as_sum_range_C_mul_X_pow' f (by omega : f.natDegree < d + 1)
    have hf_split : f = ∑ k ∈ Finset.range d, C (f.coeff k) * X ^ k + C a * X ^ d := by
      conv_lhs => rw [hf_sum, Finset.sum_range_succ]
      rfl
    have heval_g : (g.map φ).eval (φ a * t) =
        ∑ k ∈ Finset.range d, φ a ^ (d - 1 - k) * φ (f.coeff k) * (φ a * t) ^ k + (φ a * t) ^ d := by
      rw [Polynomial.eval_map]
      simp only [g, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      simp only [map_mul, map_pow]
    have heval_f : (f.map φ).eval t =
        ∑ k ∈ Finset.range d, φ (f.coeff k) * t ^ k + φ a * t ^ d := by
      conv_lhs => rw [hf_split]
      rw [Polynomial.eval_map]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [heval_g, heval_f, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k < d := Finset.mem_range.mp hk
      have hexp : d - 1 - k + k = d - 1 := by omega
      rw [mul_pow]
      calc φ a ^ (d - 1 - k) * φ (f.coeff k) * (φ a ^ k * t ^ k)
          = (φ a ^ (d - 1 - k) * φ a ^ k) * (φ (f.coeff k) * t ^ k) := by ring
        _ = φ a ^ (d - 1) * (φ (f.coeff k) * t ^ k) := by rw [← pow_add, hexp]
    · have hexp : d - 1 + 1 = d := by omega
      rw [mul_pow]
      calc φ a ^ d * t ^ d = φ a ^ (d - 1 + 1) * t ^ d := by rw [hexp]
        _ = φ a ^ (d - 1) * (φ a * t ^ d) := by rw [pow_succ]; ring
  -- `g_ℚ` is irreducible in `ℚ[X]`
  let gQ : ℚ[X] := g.map (Int.castRingHom ℚ)
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hfQ_irr : Irreducible fQ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (isPrimitive_of_irreducible_pos_natDegree hf (by omega))).mp hf
  have hgQ_comp : gQ.comp (C (a : ℚ) * X) = C ((a : ℚ) ^ (d - 1)) * fQ := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    simpa [gQ, fQ] using hg_comp ℚ (Int.castRingHom ℚ) t
  have hgQ_irr : Irreducible gQ := by
    let eQ : ℚ[X] ≃+* ℚ[X] :=
      { toFun := fun p => p.comp (C (a : ℚ) * X)
        invFun := fun p => p.comp (C (a : ℚ)⁻¹ * X)
        left_inv := fun p => by
          dsimp only
          rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
            ← mul_assoc, ← map_mul, mul_inv_cancel₀ haQ_ne, map_one, one_mul, Polynomial.comp_X]
        right_inv := fun p => by
          dsimp only
          rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
            ← mul_assoc, ← map_mul, inv_mul_cancel₀ haQ_ne, map_one, one_mul, Polynomial.comp_X]
        map_mul' := fun p q => Polynomial.mul_comp p q _
        map_add' := fun _ _ => Polynomial.add_comp }
    have hirr_img : Irreducible (eQ gQ) := by
      change Irreducible (gQ.comp (C (a : ℚ) * X))
      rw [hgQ_comp]
      have hu : IsUnit (C ((a : ℚ) ^ (d - 1))) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ haQ_ne))
      rw [mul_comm]
      exact (Associated.irreducible_iff (associated_mul_unit_left fQ _ hu)).mpr hfQ_irr
    refine ⟨fun hu => hirr_img.1 (hu.map (eQ : ℚ[X] →+* ℚ[X])), fun x y hxy => ?_⟩
    rcases hirr_img.2 (by rw [hxy, map_mul]) with hx | hy
    · exact Or.inl (by simpa using hx.map (eQ.symm : ℚ[X] →+* ℚ[X]))
    · exact Or.inr (by simpa using hy.map (eQ.symm : ℚ[X] →+* ℚ[X]))
  have hgQ_monic : gQ.Monic := hg_monic.map (Int.castRingHom ℚ)
  have hgQ_ne : gQ ≠ 0 := hgQ_monic.ne_zero
  have hgQ_deg : gQ.natDegree = d := by
    rw [hg_monic.natDegree_map, hg_natDegree]
  -- Define number field `K = AdjoinRoot gQ` and integral generator `θ : 𝓞 K`
  have : Fact (Irreducible gQ) := ⟨hgQ_irr⟩
  let K := AdjoinRoot gQ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : Module.Finite ℚ K := Module.Finite.of_basis (AdjoinRoot.powerBasis hgQ_ne).basis
  have : NumberField K := ⟨⟩
  have hfinrank : Module.finrank ℚ K = d := by
    rw [(AdjoinRoot.powerBasis hgQ_ne).finrank, AdjoinRoot.powerBasis_dim, hgQ_deg]
  have hdK : 2 ≤ Module.finrank ℚ K := hfinrank.symm ▸ hdeg
  let α : K := AdjoinRoot.root gQ
  have hα_aeval : Polynomial.aeval α g = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ α g]
    change Polynomial.aeval α gQ = 0
    have h := (AdjoinRoot.isAdjoinRoot gQ).aeval_root_self
    rwa [AdjoinRoot.isAdjoinRoot_root_eq_root] at h
  have hα_int : IsIntegral ℤ α := ⟨g, hg_monic, hα_aeval⟩
  let θ : 𝓞 K := ⟨α, hα_int⟩
  have hθ_minpoly : minpoly ℤ θ = g := by
    have hθ_aeval : Polynomial.aeval θ g = 0 := by
      apply Subtype.ext
      change algebraMap (𝓞 K) K (Polynomial.aeval θ g) = 0
      rw [← Polynomial.aeval_algebraMap_apply]
      exact hα_aeval
    have hg_irr : Irreducible g :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg_monic.isPrimitive).mpr hgQ_irr
    have hdvd : minpoly ℤ θ ∣ g := minpoly.isIntegrallyClosed_dvd θ.isIntegral hθ_aeval
    rcases hdvd with ⟨u, hu⟩
    rcases hg_irr.isUnit_or_isUnit hu with hmU | huU
    · exfalso
      have hdeg0 : (minpoly ℤ θ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hmU
      have hpos : 0 < (minpoly ℤ θ).natDegree := minpoly.natDegree_pos θ.isIntegral
      omega
    · exact Polynomial.eq_of_monic_of_associated (minpoly.monic θ.isIntegral) hg_monic
        ⟨huU.unit, by rw [IsUnit.unit_spec]; exact hu.symm⟩
  -- Prove `RingOfIntegers.exponent θ ≠ 0` using the power basis of `K = AdjoinRoot gQ`
  have hexp_ne : RingOfIntegers.exponent θ ≠ 0 := by
    let bOK : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ (𝓞 K) :=
      Module.Free.chooseBasis ℤ (𝓞 K)
    let pbK : PowerBasis ℚ K := AdjoinRoot.powerBasis' hgQ_monic
    exact exponent_ne_zero_of_basis (K := K) (ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K))
      bOK pbK θ rfl
  -- For every prime `p > max a.toNat (exponent θ)`, `primeIdealNormCount K p = rootCount1 f p`
  let P₀ : ℕ := max a.toNat (RingOfIntegers.exponent θ)
  have hcount_eq : ∀ p : ℕ, p.Prime → P₀ < p → primeIdealNormCount K p = rootCount1 f p := by
    intro p hp hpP₀
    haveI : Fact p.Prime := ⟨hp⟩
    have hndvd_exp : ¬ p ∣ RingOfIntegers.exponent θ := by
      intro hdvd
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hexp_ne) hdvd
      have : RingOfIntegers.exponent θ ≤ P₀ := le_max_right _ _
      omega
    have ha_ne_p : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hdvd
      have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hlc.le
      rw [← ha_eq] at hdvd
      have hle := Nat.le_of_dvd (by omega : 0 < a.toNat) (Int.natCast_dvd_natCast.mp hdvd)
      have : a.toNat ≤ P₀ := le_max_left _ _
      omega
    -- Step 1: `{P // P.IsPrime ∧ P ≠ ⊥ ∧ absNorm P = p} ≃ {P : (span {p}).primesOver (𝓞 K) // P.1.inertiaDeg ℤ = 1}`
    let e1 : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = p} ≃
        {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) // P.1.inertiaDeg ℤ = 1} :=
      { toFun := fun P =>
          have hp_mem : (p : 𝓞 K) ∈ P.1 :=
            (congrArg (fun n : ℕ => (n : 𝓞 K) ∈ P.1) P.2.2.2).mp (Ideal.absNorm_mem P.1)
          have hlo : P.1.LiesOver (Ideal.span {(p : ℤ)}) :=
            liesOver_span_of_prime_mem P.2.1 hp hp_mem
          have hdeg1 : P.1.inertiaDeg ℤ = 1 := by
            haveI : P.1.IsPrime := P.2.1
            haveI : P.1.LiesOver (Ideal.span {(p : ℤ)}) := hlo
            have h1 : (p : ℤ).natAbs ^ P.1.inertiaDeg ℤ = Ideal.absNorm P.1 :=
              Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.1
            simp only [Int.natAbs_natCast, P.2.2.2] at h1
            have h2 : p ^ P.1.inertiaDeg ℤ = p ^ 1 := by simpa using h1
            exact Nat.pow_right_injective hp.two_le h2
          ⟨⟨P.1, P.2.1, hlo⟩, hdeg1⟩
        invFun := fun P =>
          haveI : P.1.1.IsPrime := P.1.2.1
          haveI : P.1.1.LiesOver (Ideal.span {(p : ℤ)}) := P.1.2.2
          have hnorm : Ideal.absNorm P.1.1 = p := by
            have h1 : (p : ℤ).natAbs ^ P.1.1.inertiaDeg ℤ = Ideal.absNorm P.1.1 :=
              Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.1.1
            simp only [Int.natAbs_natCast, P.2, pow_one] at h1
            exact h1.symm
          have hne_bot : P.1.1 ≠ ⊥ :=
            Ideal.absNorm_eq_zero_iff.not.mp (by rw [hnorm]; exact hp.ne_zero)
          ⟨P.1.1, P.1.2.1, hne_bot, hnorm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    -- Step 2: via Kummer-Dedekind `primesOverSpanEquivMonicFactorsMod`
    let eKD := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hndvd_exp
    let e2 : {P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) // P.1.inertiaDeg ℤ = 1} ≃
        {Q : RingOfIntegers.monicFactorsMod θ p // Q.1.natDegree = 1} :=
      eKD.subtypeEquiv fun P => by
        have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
          hndvd_exp (eKD P).2
        have heq : (eKD.symm (eKD P) : Ideal (𝓞 K)) = P.1 := congr_arg Subtype.val (eKD.symm_apply_apply P)
        rw [heq] at h
        rw [h]
    -- Step 3: linear monic factors of `g mod p` ≃ roots of `g mod p` in `ZMod p`
    let gp : (ZMod p)[X] := g.map (Int.castRingHom (ZMod p))
    have hgp_eq : (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) = gp := by rw [hθ_minpoly]
    have hgp_ne : gp ≠ 0 := Polynomial.map_monic_ne_zero hg_monic
    let e3 : {Q : RingOfIntegers.monicFactorsMod θ p // Q.1.natDegree = 1} ≃
        {r : ZMod p // gp.IsRoot r} :=
      { toFun := fun Q =>
          have hQmem : Q.1.1 ∈ normalizedFactors gp := by
            have := Q.1.2
            simp only [RingOfIntegers.monicFactorsMod, Multiset.mem_toFinset, hgp_eq] at this
            exact this
          have hQprops := (Polynomial.mem_normalizedFactors_iff hgp_ne).mp hQmem
          have hQlin : Q.1.1 = X - C (-Q.1.1.coeff 0) := by
            apply Polynomial.ext; intro k
            rcases k with _ | _ | k
            · simp
            · have hlc1 : Q.1.1.coeff 1 = 1 := by
                have := hQprops.2.1.leadingCoeff
                rwa [Polynomial.leadingCoeff, Q.2] at this
              simp [Polynomial.coeff_C, Polynomial.coeff_X, hlc1]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.1.1.natDegree < k + 2)]
              simp [Polynomial.coeff_C, Polynomial.coeff_X]
          ⟨-Q.1.1.coeff 0, Polynomial.dvd_iff_isRoot.mp (hQlin ▸ hQprops.2.2)⟩
        invFun := fun r =>
          have hmem : X - C r.1 ∈ RingOfIntegers.monicFactorsMod θ p := by
            simp only [RingOfIntegers.monicFactorsMod, Multiset.mem_toFinset, hgp_eq]
            exact (Polynomial.mem_normalizedFactors_iff hgp_ne).mpr
              ⟨Polynomial.irreducible_X_sub_C r.1, Polynomial.monic_X_sub_C r.1,
                Polynomial.dvd_iff_isRoot.mpr r.2⟩
          ⟨⟨X - C r.1, hmem⟩, Polynomial.natDegree_X_sub_C r.1⟩
        left_inv := fun Q => by
          apply Subtype.ext; apply Subtype.ext
          have hQmem : Q.1.1 ∈ normalizedFactors gp := by
            have := Q.1.2
            simp only [RingOfIntegers.monicFactorsMod, Multiset.mem_toFinset, hgp_eq] at this
            exact this
          have hQprops := (Polynomial.mem_normalizedFactors_iff hgp_ne).mp hQmem
          apply Polynomial.ext; intro k
          rcases k with _ | _ | k
          · simp
          · have hlc1 : Q.1.1.coeff 1 = 1 := by
              have := hQprops.2.1.leadingCoeff
              rwa [Polynomial.leadingCoeff, Q.2] at this
            simp [Polynomial.coeff_C, Polynomial.coeff_X, hlc1]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.1.1.natDegree < k + 2)]
            simp [Polynomial.coeff_C, Polynomial.coeff_X]
        right_inv := fun r => by
          apply Subtype.ext
          simp }
    -- Step 4: roots of `g mod p` ≃ roots of `f mod p` ≃ `{n ∈ range p | p ∣ f(n)}`
    let fp : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
    let e4 : {r : ZMod p // gp.IsRoot r} ≃ {r : ZMod p // fp.IsRoot r} :=
      { toFun := fun r =>
          ⟨(a : ZMod p)⁻¹ * r.1, by
            rw [Polynomial.IsRoot.def]
            have hcomp := hg_comp (ZMod p) (Int.castRingHom (ZMod p)) ((a : ZMod p)⁻¹ * r.1)
            have hmul : (Int.castRingHom (ZMod p) a) * ((a : ZMod p)⁻¹ * r.1) = r.1 := by
              simp [← mul_assoc, mul_inv_cancel₀ ha_ne_p]
            rw [hmul] at hcomp
            have h0 : (a : ZMod p) ^ (d - 1) * fp.eval ((a : ZMod p)⁻¹ * r.1) = 0 := by
              simpa [gp, fp, Polynomial.IsRoot.def.mp r.2] using hcomp.symm
            exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ ha_ne_p)⟩
        invFun := fun r =>
          ⟨(a : ZMod p) * r.1, by
            rw [Polynomial.IsRoot.def]
            have hcomp := hg_comp (ZMod p) (Int.castRingHom (ZMod p)) r.1
            simpa [gp, fp, Polynomial.IsRoot.def.mp r.2] using hcomp⟩
        left_inv := fun r => by
          apply Subtype.ext; simp [← mul_assoc, mul_inv_cancel₀ ha_ne_p]
        right_inv := fun r => by
          apply Subtype.ext; simp [← mul_assoc, inv_mul_cancel₀ ha_ne_p] }
    let e5 : {r : ZMod p // fp.IsRoot r} ≃
        ((Finset.range p).filter (fun n : ℕ => (p : ℤ) ∣ f.eval (n : ℤ)) : Type _) :=
      { toFun := fun r =>
          ⟨r.1.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.1.val_lt, by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have heval : fp.eval (r.1.val : ZMod p) = ((f.eval (r.1.val : ℤ) : ℤ) : ZMod p) := by
              simpa [fp] using Polynomial.eval_map_apply (Int.castRingHom (ZMod p)) (r.1.val : ℤ)
            rw [← heval, ZMod.natCast_zmod_val, Polynomial.IsRoot.def.mp r.2]⟩⟩
        invFun := fun n =>
          ⟨(n.1 : ZMod p), by
            rw [Polynomial.IsRoot.def]
            have heval : fp.eval (n.1 : ZMod p) = ((f.eval (n.1 : ℤ) : ℤ) : ZMod p) := by
              simpa [fp] using (Polynomial.eval_map_apply (Int.castRingHom (ZMod p)) (n.1 : ℤ)).symm
            rw [heval]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Finset.mem_filter.mp n.2).2⟩
        left_inv := fun r => by apply Subtype.ext; exact ZMod.natCast_zmod_val r.1
        right_inv := fun n => by
          apply Subtype.ext
          exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp n.2).1) }
    have hEquiv := (((e1.trans e2).trans e3).trans e4).trans e5
    unfold primeIdealNormCount rootCount1
    rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  -- Transfer convergence from `primeIdealNormCount K p` to `rootCount1 f p`
  obtain ⟨L_K, hL_K⟩ := number_field_prime_sum_converges K hdK
  let diffConst : ℝ := ∑ p ∈ (Finset.range (P₀ + 1)).filter Nat.Prime,
    (((rootCount1 f p : ℝ) - 1) / (p : ℝ) - ((primeIdealNormCount K p : ℝ) - 1) / (p : ℝ))
  refine ⟨L_K + diffConst, ?_⟩
  refine (hL_K.add tendsto_const_nhds).congr' ?_
  filter_upwards [eventually_ge_atTop P₀] with x hx
  have hsub : (Finset.range (P₀ + 1)).filter Nat.Prime ⊆ (Finset.range (x + 1)).filter Nat.Prime := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
  have hdiff_eq : ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
      (((rootCount1 f p : ℝ) - 1) / (p : ℝ) - ((primeIdealNormCount K p : ℝ) - 1) / (p : ℝ)) =
      diffConst := by
    symm
    refine Finset.sum_subset hsub fun p hp hp0 => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hp hp0
    have hgt : P₀ < p := by
      by_contra hle
      exact hp0 ⟨by omega, hp.2⟩
    rw [hcount_eq p hp.2 hgt, sub_self]
  rw [← hdiff_eq, Finset.sum_sub_distrib]
  ring

theorem single_poly_sum_converges (f : ℤ[X]) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) (hlc : 0 < f.leadingCoeff) :
    ∃ L : ℝ, Tendsto (fun x : ℕ =>
      ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, ((rootCount1 f p : ℝ) - 1) / (p : ℝ))
      atTop (𝓝 L) := by
  by_cases h1 : f.natDegree = 1
  · exact single_poly_deg_one f h1 hlc
  · exact single_poly_deg_ge_two f hf (by omega) hlc

end NumberFieldBridge

end OMA.MO214873

theorem OMA.solution : type_of% @OMA.S_mo_214873.main :=
  OMA.MO214873.reduction_to_single_poly OMA.MO214873.single_poly_sum_converges
