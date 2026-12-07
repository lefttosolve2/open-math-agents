import OMAStatements.S_mo_321695

/-!
# Disproof of MathOverflow 321695

We refute the equality $\dim_{\mathbb{C}} V^{K_0} = [K : K_0]$ for the irreducible, unitarizable,
admissible unitary spherical principal series representation $\pi_{s_0}$ of
$\mathrm{SL}(2, \mathbb{Q}_2)$ at $s_0 = i\pi / (2\log 2)$ and the principal congruence subgroup
$K_0 = K(2) = \ker(\mathrm{SL}(2, \mathbb{Z}_2) \to \mathrm{SL}(2, \mathbb{Z}/2\mathbb{Z}))$,
where $\dim_{\mathbb{C}} V_{s_0}^{K(2)} = |\mathbb{P}^1(\mathbb{Z}/2\mathbb{Z})| = 3$ while
$[K : K(2)] = |\mathrm{SL}(2, \mathbb{Z}/2\mathbb{Z})| = 6$.
-/

namespace OMA.P_mo_321695

open scoped Padic BigOperators
open OMA.S_mo_321695

noncomputable section

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev G2 : Type := SL2Qp 2
abbrev K2 : Subgroup G2 := maxCompact 2
abbrev Kn (n : ℕ) : Subgroup G2 := principalCongruenceSubgroup 2 n
abbrev Vs (s : ℂ) : Submodule ℂ (G2 → ℂ) := sphericalSeriesSpace 2 s
abbrev πs (s : ℂ) : Representation ℂ G2 (Vs s) := sphericalSeriesRep 2 s

@[local simp] lemma sl2_mk_mul_mk (A B : Matrix (Fin 2) (Fin 2) ℚ_[2])
    (hA : A.det = 1) (hB : B.det = 1) :
    @HMul.hMul (Matrix.SpecialLinearGroup (Fin 2) ℚ_[2])
      (Matrix.SpecialLinearGroup (Fin 2) ℚ_[2])
      (Matrix.SpecialLinearGroup (Fin 2) ℚ_[2]) instHMul ⟨A, hA⟩ ⟨B, hB⟩ =
      (⟨A * B, by rw [Matrix.det_mul, hA, hB, mul_one]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) ℚ_[2]) := rfl

@[local simp] lemma sl2_mk_mul_g (A : Matrix (Fin 2) (Fin 2) ℚ_[2]) (hA : A.det = 1)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℚ_[2]) (i j : Fin 2) :
    ((⟨A, hA⟩ * g : Matrix.SpecialLinearGroup (Fin 2) ℚ_[2]).1) i j =
      A i 0 * g.1 0 j + A i 1 * g.1 1 j := by
  change (A * g.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

@[local simp] lemma mat2_mul_ij (A B : Matrix (Fin 2) (Fin 2) ℚ_[2]) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma qp_norm_natCast_le_one (k : ℕ) : ‖(k : ℚ_[2])‖ ≤ 1 := by
  simpa using (k : ℤ_[2]).2

lemma sl2_det_eq (g : G2) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have h := g.2
  rwa [Matrix.det_fin_two] at h

/-! ### Section 1: 2-adic norms, congruence subgroups, and elementary matrices -/

lemma norm_two_qp : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 2))

lemma norm_two_zpow (k : ℤ) : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ) ^ (-k) := by
  rw [norm_zpow, norm_two_qp, inv_zpow, zpow_neg]

lemma norm_two_pow (n : ℕ) : ‖(2 : ℚ_[2]) ^ n‖ = (2 : ℝ) ^ (-(n : ℤ)) := by
  simpa using norm_two_zpow (n : ℤ)

lemma norm_two_zp : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using (PadicInt.norm_p (p := 2))

lemma norm_two_zp_pow (n : ℕ) : ‖(2 : ℤ_[2]) ^ n‖ = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [norm_pow, norm_two_zp, inv_pow, zpow_neg, zpow_natCast]

lemma qp_nonarch (x y : ℚ_[2]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_le_max x y

lemma qp_norm_sub_le (x y : ℚ_[2]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using qp_nonarch x (-y)

lemma qp_norm_add_eq_left {x y : ℚ_[2]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ :=
  IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h) |>.trans (max_eq_left h.le)

lemma qp_norm_eq_two_zpow {x : ℚ_[2]} (hx : x ≠ 0) :
    ‖x‖ = (2 : ℝ) ^ (-x.valuation) := by
  rw [Padic.norm_eq_zpow_neg_valuation hx]
  norm_cast

lemma qp_eq_two_zpow_mul_unit {x : ℚ_[2]} (hx : x ≠ 0) :
    ∃ (k : ℤ) (u : ℤ_[2]ˣ), x = (2 : ℚ_[2]) ^ k * ((u : ℤ_[2]) : ℚ_[2]) := by
  refine ⟨x.valuation, ?_⟩
  set y : ℚ_[2] := (2 : ℚ_[2]) ^ (-x.valuation) * x
  have hy_norm : ‖y‖ = 1 := by
    simp only [y, norm_mul, norm_two_zpow, neg_neg, qp_norm_eq_two_zpow hx]
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  let z : ℤ_[2] := ⟨y, hy_norm.le⟩
  have hz_norm : ‖z‖ = 1 := hy_norm
  refine ⟨PadicInt.isUnit_iff.mpr hz_norm |>.unit, ?_⟩
  have hzu : (((PadicInt.isUnit_iff.mpr hz_norm).unit : ℤ_[2]) : ℚ_[2]) = y := rfl
  rw [hzu]
  simp only [y, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), add_neg_cancel,
    zpow_zero, one_mul]

lemma qp_norm_lt_one_iff (x : ℚ_[2]) : ‖x‖ < 1 ↔ ‖x‖ ≤ (2 : ℝ)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [qp_norm_eq_two_zpow hx]
    constructor
    · intro h
      have hv : 0 < x.valuation := by
        by_contra hle
        push Not at hle
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (-x.valuation) :=
          one_le_zpow₀ (by norm_num) (by omega)
        linarith
      have h1 : -x.valuation ≤ -1 := by omega
      calc (2 : ℝ) ^ (-x.valuation) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) h1
        _ = (2 : ℝ)⁻¹ := by norm_num
    · intro h
      exact lt_of_le_of_lt h (by norm_num)

lemma zp_toZModPow_zero_iff (n : ℕ) (x : ℤ_[2]) :
    PadicInt.toZModPow n x = 0 ↔ ‖x‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simp

lemma zp_toZModPow_eq_iff (n : ℕ) (x y : ℤ_[2]) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔
      ‖(x : ℚ_[2]) - (y : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [← sub_eq_zero, ← map_sub, zp_toZModPow_zero_iff]
  rfl

lemma coe_ringHom_apply (x : ℤ_[2]) : PadicInt.Coe.ringHom x = (x : ℚ_[2]) := rfl

lemma coe_ringHom_injective : Function.Injective (PadicInt.Coe.ringHom (p := 2)) :=
  Subtype.val_injective

lemma mem_K2_iff (g : G2) :
    g ∈ K2 ↔ ∀ i j : Fin 2, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ ≤ 1 := by
  constructor
  · rintro ⟨k, rfl⟩ i j
    exact (k.1 i j).2
  · intro h
    let M : Matrix (Fin 2) (Fin 2) ℤ_[2] := fun i j => ⟨g.1 i j, h i j⟩
    have hdet : M.det = 1 := by
      apply Subtype.ext
      have hM : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
      change ((M.det : ℤ_[2]) : ℚ_[2]) = 1
      rw [hM]; push_cast; exact sl2_det_eq g
    refine ⟨⟨M, hdet⟩, ?_⟩
    ext i j
    rfl

lemma mem_Kn_iff (n : ℕ) (g : G2) :
    g ∈ Kn n ↔
      (∀ i j : Fin 2, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j -
        (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ ≤ (2 : ℝ) ^ (-(n : ℤ))) := by
  have hpow_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  constructor
  · rintro ⟨k, hk, rfl⟩ i j
    have hkij : PadicInt.toZModPow n (k.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n))) i j :=
      congr_fun (congr_fun (congr_arg Subtype.val hk) i) j
    have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n))) i j =
        PadicInt.toZModPow n ((1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j) := by
      fin_cases i <;> fin_cases j <;> simp
    rw [h1, zp_toZModPow_eq_iff] at hkij
    have h1q : (((1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j : ℤ_[2]) : ℚ_[2]) =
        (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j := by
      fin_cases i <;> fin_cases j <;> simp
    simpa [h1q, coe_ringHom_apply] using hkij
  · intro h
    have hint : ∀ i j : Fin 2, ‖g.1 i j‖ ≤ 1 := by
      intro i j
      have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp
      calc ‖g.1 i j‖ = ‖(g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j) +
              (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ := by ring_nf
        _ ≤ max ‖g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖
              ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ := qp_nonarch _ _
        _ ≤ 1 := max_le ((h i j).trans hpow_le) h1
    obtain ⟨k, rfl⟩ := (mem_K2_iff g).mpr hint
    refine ⟨k, ?_, rfl⟩
    ext i j
    have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n))) i j =
        PadicInt.toZModPow n ((1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j) := by
      fin_cases i <;> fin_cases j <;> simp
    change PadicInt.toZModPow n (k.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n))) i j
    rw [h1, zp_toZModPow_eq_iff]
    have h1q : (((1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j : ℤ_[2]) : ℚ_[2]) =
        (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j := by
      fin_cases i <;> fin_cases j <;> simp
    simpa [h1q, coe_ringHom_apply] using h i j

lemma Kn_le_K2 (n : ℕ) : Kn n ≤ K2 := by
  rintro _ ⟨k, _, rfl⟩
  exact ⟨k, rfl⟩

lemma Kn_anti {m n : ℕ} (h : m ≤ n) : Kn n ≤ Kn m := by
  intro g hg
  rw [mem_Kn_iff] at hg ⊢
  intro i j
  exact (hg i j).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))

lemma Kn_isOpen (n : ℕ) : IsOpen (Kn n : Set G2) := by
  have heq : (Kn n : Set G2) =
      ⋂ i : Fin 2, ⋂ j : Fin 2,
        {g : G2 | ‖g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖ <
          (2 : ℝ) ^ (-(n : ℤ)) + (2 : ℝ) ^ (-(n : ℤ) - 1)} := by
    ext g
    simp only [SetLike.mem_coe, mem_Kn_iff, Set.mem_iInter]
    refine forall_congr' fun i => forall_congr' fun j => ⟨fun h => show ‖_‖ < _ from ?_, fun (h : ‖_‖ < _) => ?_⟩
    · have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ) - 1) := by positivity
      linarith
    · by_cases h0 : g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j = 0
      · simp only [h0, norm_zero]; positivity
      · rw [qp_norm_eq_two_zpow h0] at h ⊢
        set v := (g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j).valuation
        have hlt : -v < -(n : ℤ) + 1 := by
          by_contra hge
          push Not at hge
          have hbig : (2 : ℝ) ^ (-(n : ℤ) + 1) ≤ (2 : ℝ) ^ (-v) :=
            zpow_le_zpow_right₀ (by norm_num) hge
          have heq1 : (2 : ℝ) ^ (-(n : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
            rw [zpow_add₀ (by norm_num), zpow_one]; ring
          have heq2 : (2 : ℝ) ^ (-(n : ℤ) - 1) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(n : ℤ)) := by
            rw [zpow_sub₀ (by norm_num), zpow_one]; ring
          have hp : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
          linarith
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [heq]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  have hcont : Continuous (fun g : G2 =>
      ‖g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j‖) := by
    fun_prop
  exact isOpen_lt hcont continuous_const

lemma open_contains_Kn {U : Set G2} (hU : IsOpen U) (h1 : (1 : G2) ∈ U) :
    ∃ n : ℕ, 1 ≤ n ∧ (Kn n : Set G2) ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, u, hu, hsubV⟩ := isOpen_pi_iff.mp hV (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) h1
  have hex : ∀ i j : Fin 2, ∃ ε : ℝ, 0 < ε ∧
      (i ∈ I → ∀ row : Fin 2 → ℚ_[2],
        (∀ k : Fin 2, dist (row k) ((1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) i k) < ε) → row ∈ u i) := by
    intro i _
    by_cases hi : i ∈ I
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hu i hi).1 _ (hu i hi).2
      exact ⟨ε, hε, fun _ row hrow => hb ((dist_pi_lt_iff hε).mpr hrow)⟩
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  let εf : Fin 2 → ℝ := fun i => (hex i 0).choose
  let ε : ℝ := min (εf 0) (εf 1)
  have hε : 0 < ε := lt_min (hex 0 0).choose_spec.1 (hex 1 0).choose_spec.1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨max n 1, le_max_right n 1, fun g hg => hsubV fun i hi => ?_⟩
  refine (hex i 0).choose_spec.2 hi (g.1 i) fun k => ?_
  have hεi : ε ≤ εf i := by fin_cases i; exact min_le_left _ _; exact min_le_right _ _
  rw [dist_eq_norm]
  have hle := (mem_Kn_iff (max n 1) g).mp hg i k
  have hpow : (2 : ℝ) ^ (-((max n 1 : ℕ) : ℤ)) ≤ ((2 : ℝ)⁻¹) ^ n := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by have := le_max_left n 1; omega)
  exact lt_of_le_of_lt (hle.trans hpow) (lt_of_lt_of_le hn hεi)

lemma vec_smooth_Kn {s : ℂ} (f : Vs s) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ k ∈ Kn n, ∀ g : G2, f.1 (g * k) = f.1 g := by
  obtain ⟨U, hU, h1, hfU⟩ := f.2.2
  obtain ⟨n, hn, hsub⟩ := open_contains_Kn hU h1
  exact ⟨n, hn, fun k hk g => hfU k (hsub hk) g⟩

def lowerMat (x : ℚ_[2]) : G2 :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩

def upperMat (x : ℚ_[2]) : G2 :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

def diagMat (a : ℚ_[2]ˣ) : G2 :=
  borelMatrix 2 a 0

def weylMat : G2 :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

def infMat (y : ℚ_[2]) : G2 :=
  ⟨!![0, 1; -1, -y], by simp [Matrix.det_fin_two]⟩

lemma lowerMat_add (x y : ℚ_[2]) : lowerMat (x + y) = lowerMat x * lowerMat y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat]

lemma upperMat_add (x y : ℚ_[2]) : upperMat (x + y) = upperMat x * upperMat y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat]; ring

lemma infMat_eq (y : ℚ_[2]) : infMat y = weylMat * upperMat y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [infMat, weylMat, upperMat]

lemma infMat_add (y z : ℚ_[2]) : infMat (y + z) = infMat y * upperMat z := by
  rw [infMat_eq, upperMat_add, ← mul_assoc, ← infMat_eq]

lemma upperMat_eq_borel (x : ℚ_[2]) : upperMat x = borelMatrix 2 1 x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat, borelMatrix]

lemma lowerMat_mem_K2 {x : ℚ_[2]} (hx : ‖x‖ ≤ 1) : lowerMat x ∈ K2 := by
  rw [mem_K2_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [lowerMat, hx]

lemma infMat_mem_K2 {y : ℚ_[2]} (hy : ‖y‖ ≤ 1) : infMat y ∈ K2 := by
  rw [mem_K2_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [infMat, hy]

lemma lowerMat_mem_Kn {n : ℕ} {x : ℚ_[2]} (hx : ‖x‖ ≤ (2 : ℝ) ^ (-(n : ℤ))) :
    lowerMat x ∈ Kn n := by
  rw [mem_Kn_iff]; intro i j
  have hx' : ‖x‖ ≤ ((2 : ℝ) ^ n)⁻¹ := by simpa [zpow_neg] using hx
  fin_cases i <;> fin_cases j <;> simp [lowerMat, hx']

lemma upperMat_mem_Kn {n : ℕ} {x : ℚ_[2]} (hx : ‖x‖ ≤ (2 : ℝ) ^ (-(n : ℤ))) :
    upperMat x ∈ Kn n := by
  rw [mem_Kn_iff]; intro i j
  have hx' : ‖x‖ ≤ ((2 : ℝ) ^ n)⁻¹ := by simpa [zpow_neg] using hx
  fin_cases i <;> fin_cases j <;> simp [upperMat, hx']

/-! ### Section 2: Iwasawa two-chart decomposition of $V_s$ -/

lemma cpow_pos_mul {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (z : ℂ) :
    (((r₁ * r₂ : ℝ) : ℂ)) ^ z = (r₁ : ℂ) ^ z * (r₂ : ℂ) ^ z := by
  have hc₁ : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁.ne'
  have hc₂ : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₂.ne'
  have hc₁₂ : ((r₁ * r₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos h₁ h₂).ne'
  rw [Complex.cpow_def_of_ne_zero hc₁₂, Complex.cpow_def_of_ne_zero hc₁,
    Complex.cpow_def_of_ne_zero hc₂, ← Complex.ofReal_log (mul_pos h₁ h₂).le,
    ← Complex.ofReal_log h₁.le, ← Complex.ofReal_log h₂.le,
    Real.log_mul h₁.ne' h₂.ne', Complex.ofReal_add, add_mul, Complex.exp_add]

lemma cpow_pos_inv {r : ℝ} (h : 0 < r) (z : ℂ) :
    (((r⁻¹ : ℝ) : ℂ)) ^ z = ((r : ℂ) ^ z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cpow_pos_mul (inv_pos.mpr h) h, inv_mul_cancel₀ h.ne', Complex.ofReal_one,
    Complex.one_cpow]

lemma cpow_norm_eq_of_re_zero {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : s.re = 0) :
    starRingEnd ℂ ((r : ℂ) ^ (1 + s)) * (r : ℂ) ^ (1 + s) = ((r ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  congr 1; congr 1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
  have hre : (1 + s).re = 1 := by simp [hs]
  rw [hre, Real.rpow_one]

lemma sl2_bottom_not_both_zero (g : G2) : ¬ (g.1 1 0 = 0 ∧ g.1 1 1 = 0) := by
  rintro ⟨h0, h1⟩
  have hd := g.2
  rw [Matrix.det_fin_two, h0, h1] at hd
  norm_num at hd

lemma iwasawa_chart0 (g : G2) (h : ‖g.1 1 0‖ ≤ ‖g.1 1 1‖) :
    ∃ h1 : g.1 1 1 ≠ 0,
      g = borelMatrix 2 (Units.mk0 (g.1 1 1)⁻¹ (inv_ne_zero h1)) (g.1 0 1) *
        lowerMat (g.1 1 0 / g.1 1 1) := by
  have h1 : g.1 1 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h
    exact sl2_bottom_not_both_zero g ⟨norm_le_zero_iff.mp h, h0⟩
  refine ⟨h1, ?_⟩
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := sl2_det_eq g
  ext i j
  fin_cases i <;> fin_cases j <;> simp [borelMatrix, lowerMat]
  · apply mul_right_cancel₀ h1
    calc g.1 0 0 * g.1 1 1 = 1 + g.1 0 1 * g.1 1 0 := by linear_combination hdet
      _ = (g.1 1 1)⁻¹ * g.1 1 1 + g.1 0 1 * (g.1 1 0 / g.1 1 1 * g.1 1 1) := by
          rw [inv_mul_cancel₀ h1, div_mul_cancel₀ _ h1]
      _ = _ := by ring
  · exact (mul_div_cancel₀ _ h1).symm

lemma iwasawa_chartInf (g : G2) (h : ‖g.1 1 1‖ < ‖g.1 1 0‖) :
    ∃ h0 : g.1 1 0 ≠ 0,
      g = borelMatrix 2 (Units.mk0 (-g.1 1 0)⁻¹ (inv_ne_zero (neg_ne_zero.mpr h0))) (-g.1 0 0) *
        infMat (g.1 1 1 / g.1 1 0) := by
  have h0 : g.1 1 0 ≠ 0 := by
    intro hz; rw [hz, norm_zero] at h; linarith [norm_nonneg (g.1 1 1)]
  refine ⟨h0, ?_⟩
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := sl2_det_eq g
  ext i j
  fin_cases i <;> fin_cases j <;> simp [borelMatrix, infMat]
  · apply mul_right_cancel₀ h0
    have hneg : (-g.1 1 0)⁻¹ * g.1 1 0 = -1 := by
      have : -g.1 1 0 ≠ 0 := neg_ne_zero.mpr h0
      calc (-g.1 1 0)⁻¹ * g.1 1 0 = -((-g.1 1 0)⁻¹ * (-g.1 1 0)) := by ring
        _ = -1 := by rw [inv_mul_cancel₀ this]
    have hd : g.1 1 1 / g.1 1 0 * g.1 1 0 = g.1 1 1 := div_mul_cancel₀ _ h0
    linear_combination -hdet - hneg - g.1 0 0 * hd
  · have hd : g.1 1 1 / g.1 1 0 * g.1 1 0 = g.1 1 1 := div_mul_cancel₀ _ h0
    linear_combination -hd

lemma vec_eval_chart0 {s : ℂ} (f : Vs s) (g : G2) (h : ‖g.1 1 0‖ ≤ ‖g.1 1 1‖) :
    f.1 g = ((‖(g.1 1 1)⁻¹‖ : ℝ) : ℂ) ^ (1 + s) * f.1 (lowerMat (g.1 1 0 / g.1 1 1)) := by
  obtain ⟨h1, hg⟩ := iwasawa_chart0 g h
  conv_lhs => rw [hg]
  simpa using f.2.1 (Units.mk0 (g.1 1 1)⁻¹ (inv_ne_zero h1)) (g.1 0 1)
    (lowerMat (g.1 1 0 / g.1 1 1))

lemma vec_eval_chartInf {s : ℂ} (f : Vs s) (g : G2) (h : ‖g.1 1 1‖ < ‖g.1 1 0‖) :
    f.1 g = ((‖(g.1 1 0)⁻¹‖ : ℝ) : ℂ) ^ (1 + s) * f.1 (infMat (g.1 1 1 / g.1 1 0)) := by
  obtain ⟨h0, hg⟩ := iwasawa_chartInf g h
  conv_lhs => rw [hg]
  simpa [norm_neg] using
    f.2.1 (Units.mk0 (-g.1 1 0)⁻¹ (inv_ne_zero (neg_ne_zero.mpr h0))) (-g.1 0 0)
      (infMat (g.1 1 1 / g.1 1 0))

lemma vec_ext_charts {s : ℂ} {f₁ f₂ : Vs s}
    (h0 : ∀ x : ℤ_[2], f₁.1 (lowerMat x) = f₂.1 (lowerMat x))
    (hInf : ∀ y : ℤ_[2], ‖(y : ℚ_[2])‖ < 1 → f₁.1 (infMat y) = f₂.1 (infMat y)) :
    f₁ = f₂ := by
  ext g
  by_cases hle : ‖g.1 1 0‖ ≤ ‖g.1 1 1‖
  · obtain ⟨h1, _⟩ := iwasawa_chart0 g hle
    have hnorm : ‖g.1 1 0 / g.1 1 1‖ ≤ 1 := by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr h1)).mpr hle
    rw [vec_eval_chart0 f₁ g hle, vec_eval_chart0 f₂ g hle]
    exact congrArg _ (h0 ⟨g.1 1 0 / g.1 1 1, hnorm⟩)
  · push Not at hle
    obtain ⟨h0', _⟩ := iwasawa_chartInf g hle
    have hnorm : ‖g.1 1 1 / g.1 1 0‖ < 1 := by
      rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr h0')).mpr hle
    rw [vec_eval_chartInf f₁ g hle, vec_eval_chartInf f₂ g hle]
    exact congrArg _ (hInf ⟨g.1 1 1 / g.1 1 0, hnorm.le⟩ hnorm)

def mkVecFun (s : ℂ) (n : ℕ) (φ₀ φ₁ : ZMod (2 ^ n) → ℂ) (g : G2) : ℂ :=
  if h : ‖g.1 1 0‖ ≤ ‖g.1 1 1‖ then
    ((‖(g.1 1 1)⁻¹‖ : ℝ) : ℂ) ^ (1 + s) *
      φ₀ (PadicInt.toZModPow n ⟨g.1 1 0 / g.1 1 1, by
        by_cases h1 : g.1 1 1 = 0
        · simp [h1]
        · rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr h1)).mpr h⟩)
  else
    ((‖(g.1 1 0)⁻¹‖ : ℝ) : ℂ) ^ (1 + s) *
      φ₁ (PadicInt.toZModPow n ⟨g.1 1 1 / g.1 1 0, by
        push Not at h
        have h0 : g.1 1 0 ≠ 0 := by
          intro hz; rw [hz, norm_zero] at h; linarith [norm_nonneg (g.1 1 1)]
        rw [norm_div]; exact ((div_lt_one (norm_pos_iff.mpr h0)).mpr h).le⟩)

lemma mkVecFun_right_Kn (s : ℂ) {n : ℕ} (hn : 1 ≤ n) (φ₀ φ₁ : ZMod (2 ^ n) → ℂ)
    {k : G2} (hk : k ∈ Kn n) (g : G2) :
    mkVecFun s n φ₀ φ₁ (g * k) = mkVecFun s n φ₀ φ₁ g := by
  have hk' := (mem_Kn_iff n k).mp hk
  have hlt1 : (2 : ℝ) ^ (-(n : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  set c := g.1 1 0
  set d := g.1 1 1
  set c' := (g * k).1 1 0
  set d' := (g * k).1 1 1
  have hc'_sub : c' - c = c * (k.1 0 0 - 1) + d * k.1 1 0 := by
    simp [c', c, d]; ring
  have hd'_sub : d' - d = c * k.1 0 1 + d * (k.1 1 1 - 1) := by
    simp [d', c, d]; ring
  have hk00 : ‖k.1 0 0 - 1‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by simpa using hk' 0 0
  have hk01 : ‖k.1 0 1‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by simpa using hk' 0 1
  have hk10 : ‖k.1 1 0‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by simpa using hk' 1 0
  have hk11 : ‖k.1 1 1 - 1‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by simpa using hk' 1 1
  set M := max ‖c‖ ‖d‖
  have hMpos : 0 < M := by
    by_contra hle; push Not at hle
    exact sl2_bottom_not_both_zero g
      ⟨norm_le_zero_iff.mp ((le_max_left _ _).trans hle),
       norm_le_zero_iff.mp ((le_max_right _ _).trans hle)⟩
  have hc'_err : ‖c' - c‖ ≤ M * (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [hc'_sub]
    refine (qp_nonarch _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul (le_max_left _ _) hk00 (norm_nonneg _) hMpos.le
    · rw [norm_mul]; exact mul_le_mul (le_max_right _ _) hk10 (norm_nonneg _) hMpos.le
  have hd'_err : ‖d' - d‖ ≤ M * (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [hd'_sub]
    refine (qp_nonarch _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul (le_max_left _ _) hk01 (norm_nonneg _) hMpos.le
    · rw [norm_mul]; exact mul_le_mul (le_max_right _ _) hk11 (norm_nonneg _) hMpos.le
  have herr_lt : M * (2 : ℝ) ^ (-(n : ℤ)) < M := mul_lt_of_lt_one_right hMpos hlt1
  by_cases hcd : ‖c‖ ≤ ‖d‖
  · have hMd : M = ‖d‖ := max_eq_right hcd
    have hd_pos : 0 < ‖d‖ := hMd ▸ hMpos
    have hd_ne : d ≠ 0 := norm_pos_iff.mp hd_pos
    have hd'_norm : ‖d'‖ = ‖d‖ := by
      have : d' = d + (d' - d) := by ring
      rw [this, qp_norm_add_eq_left (lt_of_le_of_lt hd'_err (hMd ▸ herr_lt))]
    have hc'_le : ‖c'‖ ≤ ‖d'‖ := by
      rw [hd'_norm]
      have : c' = c + (c' - c) := by ring
      rw [this]
      exact (qp_nonarch _ _).trans (max_le hcd (hc'_err.trans (hMd ▸ herr_lt.le)))
    have hd'_ne : d' ≠ 0 := norm_pos_iff.mp (hd'_norm.symm ▸ hd_pos)
    change mkVecFun s n φ₀ φ₁ (g * k) = mkVecFun s n φ₀ φ₁ g
    rw [mkVecFun, mkVecFun, dif_pos hc'_le, dif_pos hcd]
    have hnorm_eq : ‖(d'⁻¹ : ℚ_[2])‖ = ‖(d⁻¹ : ℚ_[2])‖ := by rw [norm_inv, norm_inv, hd'_norm]
    refine congrArg₂ (· * ·) (congrArg (fun r : ℝ => (r : ℂ) ^ (1 + s)) hnorm_eq) (congrArg φ₀ ?_)
    refine (zp_toZModPow_eq_iff n _ _).mpr ?_
    change ‖c' / d' - c / d‖ ≤ (2 : ℝ) ^ (-(n : ℤ))
    have hdiff : c' / d' - c / d = ((c' - c) * d - c * (d' - d)) / (d' * d) := by
      field_simp [hd_ne, hd'_ne]; ring
    rw [hdiff, norm_div, norm_mul, hd'_norm]
    rw [div_le_iff₀ (mul_pos hd_pos hd_pos)]
    refine (qp_norm_sub_le _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖c' - c‖ * ‖d‖ ≤ (‖d‖ * (2 : ℝ) ^ (-(n : ℤ))) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (hMd ▸ hc'_err) hd_pos.le
        _ = (2 : ℝ) ^ (-(n : ℤ)) * (‖d‖ * ‖d‖) := by ring
    · rw [norm_mul]
      calc ‖c‖ * ‖d' - d‖ ≤ ‖d‖ * (‖d‖ * (2 : ℝ) ^ (-(n : ℤ))) :=
            mul_le_mul hcd (hMd ▸ hd'_err) (norm_nonneg _) hd_pos.le
        _ = (2 : ℝ) ^ (-(n : ℤ)) * (‖d‖ * ‖d‖) := by ring
  · push Not at hcd
    have hMc : M = ‖c‖ := max_eq_left hcd.le
    have hc_pos : 0 < ‖c‖ := hMc ▸ hMpos
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
    have hc'_norm : ‖c'‖ = ‖c‖ := by
      have : c' = c + (c' - c) := by ring
      rw [this, qp_norm_add_eq_left (lt_of_le_of_lt hc'_err (hMc ▸ herr_lt))]
    have hd'_lt : ‖d'‖ < ‖c'‖ := by
      rw [hc'_norm]
      have : d' = d + (d' - d) := by ring
      rw [this]
      exact lt_of_le_of_lt (qp_nonarch _ _)
        (max_lt hcd (lt_of_le_of_lt hd'_err (hMc ▸ herr_lt)))
    have hc'_ne : c' ≠ 0 := norm_pos_iff.mp (hc'_norm.symm ▸ hc_pos)
    change mkVecFun s n φ₀ φ₁ (g * k) = mkVecFun s n φ₀ φ₁ g
    rw [mkVecFun, mkVecFun, dif_neg (not_le.mpr hd'_lt), dif_neg (not_le.mpr hcd)]
    have hnorm_eq : ‖(c'⁻¹ : ℚ_[2])‖ = ‖(c⁻¹ : ℚ_[2])‖ := by rw [norm_inv, norm_inv, hc'_norm]
    refine congrArg₂ (· * ·) (congrArg (fun r : ℝ => (r : ℂ) ^ (1 + s)) hnorm_eq) (congrArg φ₁ ?_)
    refine (zp_toZModPow_eq_iff n _ _).mpr ?_
    change ‖d' / c' - d / c‖ ≤ (2 : ℝ) ^ (-(n : ℤ))
    have hdiff : d' / c' - d / c = ((d' - d) * c - d * (c' - c)) / (c' * c) := by
      field_simp [hc_ne, hc'_ne]; ring
    rw [hdiff, norm_div, norm_mul, hc'_norm]
    rw [div_le_iff₀ (mul_pos hc_pos hc_pos)]
    refine (qp_norm_sub_le _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖d' - d‖ * ‖c‖ ≤ (‖c‖ * (2 : ℝ) ^ (-(n : ℤ))) * ‖c‖ :=
            mul_le_mul_of_nonneg_right (hMc ▸ hd'_err) hc_pos.le
        _ = (2 : ℝ) ^ (-(n : ℤ)) * (‖c‖ * ‖c‖) := by ring
    · rw [norm_mul]
      calc ‖d‖ * ‖c' - c‖ ≤ ‖c‖ * (‖c‖ * (2 : ℝ) ^ (-(n : ℤ))) :=
            mul_le_mul hcd.le (hMc ▸ hc'_err) (norm_nonneg _) hc_pos.le
        _ = (2 : ℝ) ^ (-(n : ℤ)) * (‖c‖ * ‖c‖) := by ring

def mkVec (s : ℂ) {n : ℕ} (hn : 1 ≤ n) (φ₀ φ₁ : ZMod (2 ^ n) → ℂ) : Vs s :=
  ⟨mkVecFun s n φ₀ φ₁,
    ⟨fun a b g => by
      have ha_ne : (a : ℚ_[2]) ≠ 0 := a.ne_zero
      have ha_pos : 0 < ‖(a : ℚ_[2])‖ := norm_pos_iff.mpr ha_ne
      have hc10 : (borelMatrix 2 a b * g).1 1 0 = ((a⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) * g.1 1 0 := by
        change ((borelMatrix 2 a b).1 * g.1) 1 0 = _; simp [borelMatrix]
      have hc11 : (borelMatrix 2 a b * g).1 1 1 = ((a⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) * g.1 1 1 := by
        change ((borelMatrix 2 a b).1 * g.1) 1 1 = _; simp [borelMatrix]
      have hainv : ((a⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) = (a : ℚ_[2])⁻¹ := Units.val_inv_eq_inv_val a
      have hainv_pos : 0 < ‖(a : ℚ_[2])⁻¹‖ := by rw [norm_inv]; exact inv_pos.mpr ha_pos
      have hiff : ‖(borelMatrix 2 a b * g).1 1 0‖ ≤ ‖(borelMatrix 2 a b * g).1 1 1‖ ↔
          ‖g.1 1 0‖ ≤ ‖g.1 1 1‖ := by
        rw [hc10, hc11, hainv, norm_mul, norm_mul]
        exact mul_le_mul_iff_right₀ hainv_pos
      by_cases hle : ‖g.1 1 0‖ ≤ ‖g.1 1 1‖
      · obtain ⟨h1, _⟩ := iwasawa_chart0 g hle
        have hle' := hiff.mpr hle
        rw [mkVecFun, mkVecFun, dif_pos hle', dif_pos hle]
        have hdiv : (borelMatrix 2 a b * g).1 1 0 / (borelMatrix 2 a b * g).1 1 1 =
            g.1 1 0 / g.1 1 1 := by
          rw [hc10, hc11, hainv]; exact mul_div_mul_left _ _ (inv_ne_zero ha_ne)
        have hinv : ‖((borelMatrix 2 a b * g).1 1 1)⁻¹‖ = ‖(a : ℚ_[2])‖ * ‖(g.1 1 1)⁻¹‖ := by
          rw [hc11, hainv, mul_inv, inv_inv, norm_mul, mul_comm]
        have hsub : (⟨(borelMatrix 2 a b * g).1 1 0 / (borelMatrix 2 a b * g).1 1 1,
            by by_cases hz : (borelMatrix 2 a b * g).1 1 1 = 0; simp [hz]
               rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hz)).mpr hle'⟩ : ℤ_[2]) =
            ⟨g.1 1 0 / g.1 1 1, by by_cases hz : g.1 1 1 = 0; simp [hz]
                                   rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hz)).mpr hle⟩ :=
          Subtype.ext hdiv
        rw [hinv, cpow_pos_mul ha_pos (norm_pos_iff.mpr (inv_ne_zero h1)), mul_assoc]
        exact congrArg (((‖(a : ℚ_[2])‖ : ℝ) : ℂ) ^ (1 + s) * ·)
          (congrArg (((‖(g.1 1 1)⁻¹‖ : ℝ) : ℂ) ^ (1 + s) * ·)
            (congrArg φ₀ (congrArg (PadicInt.toZModPow n) hsub)))
      · have hle' : ¬ ‖(borelMatrix 2 a b * g).1 1 0‖ ≤ ‖(borelMatrix 2 a b * g).1 1 1‖ :=
          fun h => hle (hiff.mp h)
        have hlt : ‖g.1 1 1‖ < ‖g.1 1 0‖ := not_le.mp hle
        obtain ⟨h0, _⟩ := iwasawa_chartInf g hlt
        rw [mkVecFun, mkVecFun, dif_neg hle', dif_neg hle]
        have hdiv : (borelMatrix 2 a b * g).1 1 1 / (borelMatrix 2 a b * g).1 1 0 =
            g.1 1 1 / g.1 1 0 := by
          rw [hc10, hc11, hainv]; exact mul_div_mul_left _ _ (inv_ne_zero ha_ne)
        have hinv : ‖((borelMatrix 2 a b * g).1 1 0)⁻¹‖ = ‖(a : ℚ_[2])‖ * ‖(g.1 1 0)⁻¹‖ := by
          rw [hc10, hainv, mul_inv, inv_inv, norm_mul, mul_comm]
        rw [hinv, cpow_pos_mul ha_pos (norm_pos_iff.mpr (inv_ne_zero h0)), mul_assoc]
        exact congrArg (((‖(a : ℚ_[2])‖ : ℝ) : ℂ) ^ (1 + s) * ·)
          (congrArg (((‖(g.1 1 0)⁻¹‖ : ℝ) : ℂ) ^ (1 + s) * ·)
            (congrArg φ₁ (congrArg (PadicInt.toZModPow n) (Subtype.ext hdiv)))),
    ⟨(Kn n : Set G2), Kn_isOpen n, (Kn n).one_mem,
      fun u hu g => mkVecFun_right_Kn s hn φ₀ φ₁ hu g⟩⟩⟩

lemma mkVec_mem_fixed (s : ℂ) {n : ℕ} (hn : 1 ≤ n) (φ₀ φ₁ : ZMod (2 ^ n) → ℂ) :
    mkVec s hn φ₀ φ₁ ∈ fixedSubspace (πs s) (Kn n) := by
  intro k hk
  ext g
  exact mkVecFun_right_Kn s hn φ₀ φ₁ hk g

lemma mkVec_lower (s : ℂ) {n : ℕ} (hn : 1 ≤ n) (φ₀ φ₁ : ZMod (2 ^ n) → ℂ) (x : ℤ_[2]) :
    (mkVec s hn φ₀ φ₁).1 (lowerMat x) = φ₀ (PadicInt.toZModPow n x) := by
  have hx : ‖(lowerMat (x : ℚ_[2])).1 1 0‖ ≤ ‖(lowerMat (x : ℚ_[2])).1 1 1‖ := by
    simpa [lowerMat] using x.2
  change mkVecFun s n φ₀ φ₁ (lowerMat x) = _
  rw [mkVecFun, dif_pos hx]
  have h1 : (((‖((lowerMat (x : ℚ_[2])).1 1 1)⁻¹‖ : ℝ) : ℂ) ^ (1 + s)) = 1 := by simp [lowerMat]
  rw [h1, one_mul]
  exact congrArg φ₀ (congrArg (PadicInt.toZModPow n) (Subtype.ext (by simp [lowerMat])))

lemma mkVec_inf (s : ℂ) {n : ℕ} (hn : 1 ≤ n) (φ₀ φ₁ : ZMod (2 ^ n) → ℂ)
    (y : ℤ_[2]) (hy : ‖(y : ℚ_[2])‖ < 1) :
    (mkVec s hn φ₀ φ₁).1 (infMat y) = φ₁ (PadicInt.toZModPow n y) := by
  have hnot : ¬ ‖(infMat (y : ℚ_[2])).1 1 0‖ ≤ ‖(infMat (y : ℚ_[2])).1 1 1‖ := by
    rw [not_le]; simpa [infMat] using hy
  change mkVecFun s n φ₀ φ₁ (infMat y) = _
  rw [mkVecFun, dif_neg hnot]
  have h1 : (((‖((infMat (y : ℚ_[2])).1 1 0)⁻¹‖ : ℝ) : ℂ) ^ (1 + s)) = 1 := by simp [infMat]
  rw [h1, one_mul]
  exact congrArg φ₁ (congrArg (PadicInt.toZModPow n) (Subtype.ext (by simp [infMat])))

lemma fixed_Kn_lower_congr {s : ℂ} {n : ℕ} {f : Vs s}
    (hf : ∀ k ∈ Kn n, ∀ g : G2, f.1 (g * k) = f.1 g) {x₁ x₂ : ℤ_[2]}
    (h : PadicInt.toZModPow n x₁ = PadicInt.toZModPow n x₂) :
    f.1 (lowerMat x₁) = f.1 (lowerMat x₂) := by
  have hnorm := (zp_toZModPow_eq_iff n x₁ x₂).mp h
  have heq : lowerMat (x₁ : ℚ_[2]) = lowerMat (x₂ : ℚ_[2]) * lowerMat ((x₁ : ℚ_[2]) - x₂) := by
    rw [← lowerMat_add]; ring_nf
  rw [heq, hf _ (lowerMat_mem_Kn hnorm)]

lemma fixed_Kn_inf_congr {s : ℂ} {n : ℕ} {f : Vs s}
    (hf : ∀ k ∈ Kn n, ∀ g : G2, f.1 (g * k) = f.1 g) {y₁ y₂ : ℤ_[2]}
    (h : PadicInt.toZModPow n y₁ = PadicInt.toZModPow n y₂) :
    f.1 (infMat y₁) = f.1 (infMat y₂) := by
  have hnorm := (zp_toZModPow_eq_iff n y₁ y₂).mp h
  have heq : infMat (y₁ : ℚ_[2]) = infMat (y₂ : ℚ_[2]) * upperMat ((y₁ : ℚ_[2]) - y₂) := by
    rw [← infMat_add]; ring_nf
  rw [heq, hf _ (upperMat_mem_Kn hnorm)]

lemma toZModPow_natCast (n k : ℕ) : PadicInt.toZModPow n (k : ℤ_[2]) = (k : ZMod (2 ^ n)) :=
  map_natCast _ k

lemma toZModPow_val (n : ℕ) (r : ZMod (2 ^ n)) : PadicInt.toZModPow n (r.val : ℤ_[2]) = r := by
  rw [toZModPow_natCast, ZMod.natCast_zmod_val]

lemma even_nat_norm_lt_one {m : ℕ} (hm : m % 2 = 0) : ‖(m : ℚ_[2])‖ < 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  rw [Nat.cast_mul, Nat.cast_ofNat, norm_mul, norm_two_qp]
  have hk : ‖(k : ℚ_[2])‖ ≤ 1 := qp_norm_natCast_le_one k
  linarith

lemma zp_norm_lt_one_even_val {n : ℕ} (hn : 1 ≤ n) {y : ℤ_[2]} (hy : ‖(y : ℚ_[2])‖ < 1) :
    (PadicInt.toZModPow n y).val % 2 = 0 := by
  set r := PadicInt.toZModPow n y
  have hsub : ‖(y : ℚ_[2]) - (r.val : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ := by
    have h1 := (zp_toZModPow_eq_iff n y (r.val : ℤ_[2])).mp (toZModPow_val n r).symm
    exact (h1.trans (zpow_le_zpow_right₀ (by norm_num) (show -(n : ℤ) ≤ -1 by omega))).trans (by norm_num)
  have hr_lt : ‖(r.val : ℚ_[2])‖ < 1 := by
    have : (r.val : ℚ_[2]) = y - (y - r.val) := by ring
    rw [this]
    exact lt_of_le_of_lt (qp_norm_sub_le _ _)
      (max_lt hy (lt_of_le_of_lt hsub (by norm_num)))
  by_contra hodd
  obtain ⟨k, hk⟩ : ∃ k, r.val = 2 * k + 1 := ⟨r.val / 2, by omega⟩
  have h2k : ‖(2 : ℚ_[2]) * (k : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
    simpa using even_nat_norm_lt_one (m := 2 * k) (by omega)
  have hnorm1 : ‖(r.val : ℚ_[2])‖ = 1 := by
    rw [hk]; push_cast; rw [add_comm, qp_norm_add_eq_left h2k, norm_one]
  linarith

/-! ### Section 3: Admissibility, sphericity, $\dim V_s^{K(2)} = 3$, and $[K : K(2)] = 6$ -/

lemma admissible_and_spherical (s : ℂ) : IsAdmissibleSpherical (πs s) := by
  refine ⟨fun H hH => ?_, ?_⟩
  · obtain ⟨n, hn, hsub⟩ := open_contains_Kn hH H.one_mem
    let evalMap : fixedSubspace (πs s) H →ₗ[ℂ] (ZMod (2 ^ n) → ℂ) × (ZMod (2 ^ n) → ℂ) :=
      { toFun := fun f =>
          (fun r => f.1.1 (lowerMat (r.val : ℚ_[2])),
           fun r => f.1.1 (infMat (r.val : ℚ_[2])))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective evalMap := by
      intro f₁ f₂ heq
      have h0 : ∀ r : ZMod (2 ^ n),
          f₁.1.1 (lowerMat (r.val : ℚ_[2])) = f₂.1.1 (lowerMat (r.val : ℚ_[2])) :=
        congr_fun (congr_arg Prod.fst heq)
      have h1 : ∀ r : ZMod (2 ^ n),
          f₁.1.1 (infMat (r.val : ℚ_[2])) = f₂.1.1 (infMat (r.val : ℚ_[2])) :=
        congr_fun (congr_arg Prod.snd heq)
      have hf₁ : ∀ k ∈ Kn n, ∀ g, f₁.1.1 (g * k) = f₁.1.1 g := fun k hk g =>
        congr_fun (congr_arg Subtype.val (f₁.2 k (hsub hk))) g
      have hf₂ : ∀ k ∈ Kn n, ∀ g, f₂.1.1 (g * k) = f₂.1.1 g := fun k hk g =>
        congr_fun (congr_arg Subtype.val (f₂.2 k (hsub hk))) g
      apply Subtype.ext
      refine vec_ext_charts (fun x => ?_) (fun y _ => ?_)
      · rw [fixed_Kn_lower_congr hf₁ (toZModPow_val n _).symm,
            fixed_Kn_lower_congr hf₂ (toZModPow_val n _).symm]
        exact h0 _
      · rw [fixed_Kn_inf_congr hf₁ (toZModPow_val n _).symm,
            fixed_Kn_inf_congr hf₂ (toZModPow_val n _).symm]
        exact h1 _
    exact Module.Finite.of_injective evalMap hinj
  · let sphVec : Vs s := mkVec s (le_refl 1) (fun _ => 1) (fun _ => 1)
    have hsph_K : ∀ k ∈ K2, sphVec.1 k = 1 := by
      intro k hk
      have hk' := (mem_K2_iff k).mp hk
      have hmax : max ‖k.1 1 0‖ ‖k.1 1 1‖ = 1 := by
        apply le_antisymm (max_le (hk' 1 0) (hk' 1 1))
        have h1 : (1 : ℝ) = ‖k.1 0 0 * k.1 1 1 - k.1 0 1 * k.1 1 0‖ := by
          have hd : k.1 0 0 * k.1 1 1 - k.1 0 1 * k.1 1 0 = 1 := sl2_det_eq k
          simp [hd]
        rw [h1]
        refine (qp_norm_sub_le _ _).trans (max_le ?_ ?_)
        · rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hk' 0 0)).trans (le_max_right _ _)
        · rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hk' 0 1)).trans (le_max_left _ _)
      change mkVecFun s 1 (fun _ => 1) (fun _ => 1) k = 1
      by_cases hle : ‖k.1 1 0‖ ≤ ‖k.1 1 1‖
      · have h11 : ‖k.1 1 1‖ = 1 := (max_eq_right hle).symm.trans hmax
        rw [mkVecFun, dif_pos hle, norm_inv, h11]; simp
      · have h10 : ‖k.1 1 0‖ = 1 := (max_eq_left (not_le.mp hle).le).symm.trans hmax
        rw [mkVecFun, dif_neg hle, norm_inv, h10]; simp
    have hsph_fix : sphVec ∈ fixedSubspace (πs s) K2 := by
      intro k hk
      apply vec_ext_charts
      · intro x
        change sphVec.1 (lowerMat x * k) = sphVec.1 (lowerMat x)
        rw [hsph_K _ (K2.mul_mem (lowerMat_mem_K2 x.2) hk), hsph_K _ (lowerMat_mem_K2 x.2)]
      · intro y hy
        change sphVec.1 (infMat y * k) = sphVec.1 (infMat y)
        rw [hsph_K _ (K2.mul_mem (infMat_mem_K2 hy.le) hk), hsph_K _ (infMat_mem_K2 hy.le)]
    let e : fixedSubspace (πs s) K2 ≃ₗ[ℂ] ℂ :=
      { toFun := fun f => f.1.1 1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun c => c • ⟨sphVec, hsph_fix⟩
        left_inv := fun f => by
          apply Subtype.ext
          have hfK : ∀ k ∈ K2, f.1.1 k = f.1.1 1 := fun k hk => by
            have h1 : f.1.1 (1 * k) = f.1.1 1 := congr_fun (congr_arg Subtype.val (f.2 k hk)) 1
            rwa [one_mul] at h1
          refine vec_ext_charts (fun x => ?_) (fun y hy => ?_)
          · change f.1.1 1 * sphVec.1 (lowerMat x) = f.1.1 (lowerMat x)
            rw [hsph_K _ (lowerMat_mem_K2 x.2), mul_one, hfK _ (lowerMat_mem_K2 x.2)]
          · change f.1.1 1 * sphVec.1 (infMat y) = f.1.1 (infMat y)
            rw [hsph_K _ (infMat_mem_K2 hy.le), mul_one, hfK _ (infMat_mem_K2 hy.le)]
        right_inv := fun c => by
          change c * sphVec.1 1 = c
          rw [hsph_K 1 K2.one_mem, mul_one] }
    rw [LinearEquiv.finrank_eq e, Module.finrank_self]

lemma finrank_fixed_K1 (s : ℂ) :
    Module.finrank ℂ (fixedSubspace (πs s) (Kn 1)) = 3 := by
  let e : fixedSubspace (πs s) (Kn 1) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun f => ![f.1.1 (lowerMat 0), f.1.1 (lowerMat 1), f.1.1 (infMat 0)]
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      invFun := fun v =>
        ⟨mkVec s (le_refl 1) (fun r => if r = 0 then v 0 else v 1) (fun _ => v 2),
         mkVec_mem_fixed s (le_refl 1) _ _⟩
      left_inv := fun f => by
        have hf : ∀ k ∈ Kn 1, ∀ g, f.1.1 (g * k) = f.1.1 g := fun k hk g =>
          congr_fun (congr_arg Subtype.val (f.2 k hk)) g
        apply Subtype.ext
        refine vec_ext_charts (fun x => ?_) (fun y hy => ?_)
        · rw [mkVec_lower]
          set r := PadicInt.toZModPow 1 x
          by_cases hr : r = 0
          · simp only [if_pos hr]
            exact (fixed_Kn_lower_congr hf (x₂ := 0) (by simpa using hr)).symm
          · simp only [if_neg hr]
            have hr1 : r = 1 := by
              have hlt : r.val < 2 := r.val_lt
              have hne0 : r.val ≠ 0 := fun h0 => hr (by
                rw [← ZMod.natCast_zmod_val r, h0, Nat.cast_zero])
              have hv1 : r.val = 1 := by omega
              rw [← ZMod.natCast_zmod_val r, hv1, Nat.cast_one]
            exact (fixed_Kn_lower_congr hf (x₂ := 1) (by simpa using hr1)).symm
        · rw [mkVec_inf _ _ _ _ y hy]
          have hval := zp_norm_lt_one_even_val (le_refl 1) hy
          have hlt : (PadicInt.toZModPow 1 y).val < 2 := (PadicInt.toZModPow 1 y).val_lt
          have hv0 : (PadicInt.toZModPow 1 y).val = 0 := by omega
          have hr0 : PadicInt.toZModPow 1 y = 0 := by
            rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow 1 y), hv0, Nat.cast_zero]
          exact (fixed_Kn_inf_congr hf (y₂ := 0) (by simpa using hr0)).symm
      right_inv := fun v => by
        ext i
        have h10 : (1 : ZMod (2 ^ 1)) ≠ 0 := by decide
        have h0lt : ‖((0 : ℤ_[2]) : ℚ_[2])‖ < 1 := by simp
        fin_cases i
        · simpa using mkVec_lower s (le_refl 1)
            (fun r => if r = 0 then v 0 else v 1) (fun _ => v 2) 0
        · simpa [h10] using mkVec_lower s (le_refl 1)
            (fun r => if r = 0 then v 0 else v 1) (fun _ => v 2) 1
        · simpa using mkVec_inf s (le_refl 1)
            (fun r => if r = 0 then v 0 else v 1) (fun _ => v 2) 0 h0lt }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

lemma card_SL2_ZMod2_aux : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  decide

lemma card_SL2_ZMod2 : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ 1))) = 6 := by
  have hk : (2 ^ 1 : ℕ) = 2 := rfl
  rw [hk]
  let : NeZero (2 : ℕ) := ⟨by decide⟩
  exact Nat.card_eq_fintype_card.trans card_SL2_ZMod2_aux

lemma relIndex_K1_eq_six : (Kn 1).relIndex K2 = 6 := by
  let ι : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2] →* G2 := Matrix.SpecialLinearGroup.map (PadicInt.Coe.ringHom (p := 2))
  let π : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2] →* Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ 1)) := Matrix.SpecialLinearGroup.map (PadicInt.toZModPow (p := 2) 1)
  have hι_inj : Function.Injective ι := by
    intro a b hab
    ext i j
    exact coe_ringHom_injective (congr_fun (congr_fun (congr_arg Subtype.val hab) i) j)
  let eK : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2] ≃* K2 :=
    MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b h => hι_inj (congr_arg Subtype.val h), ι.rangeRestrict_surjective⟩
  let φ : K2 →* Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ 1)) :=
    π.comp eK.symm.toMonoidHom
  have hφ_surj : Function.Surjective φ := by
    intro M
    have liftZ : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        ∃ k : K2, φ k = Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 ^ 1))) A := by
      intro A
      let Azp := Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[2]) A
      refine ⟨eK Azp, ?_⟩
      change π (eK.symm (eK Azp)) = _
      rw [MulEquiv.symm_apply_apply]
      ext i j
      change PadicInt.toZModPow 1 (Int.castRingHom ℤ_[2] (A.1 i j)) =
        Int.castRingHom (ZMod (2 ^ 1)) (A.1 i j)
      simp
    have hcases : ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        M = Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 ^ 1))) A := by
      let L : List (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
        [⟨!![1, 0; 0, 1], by decide⟩,
         ⟨!![1, 1; 0, 1], by decide⟩,
         ⟨!![1, 0; 1, 1], by decide⟩,
         ⟨!![0, 1; -1, 0], by decide⟩,
         ⟨!![0, 1; -1, 1], by decide⟩,
         ⟨!![1, 1; -1, 0], by decide⟩]
      have hmem_aux : ∀ (k : ℕ), k = 2 → ∀ M' : Matrix.SpecialLinearGroup (Fin 2) (ZMod k),
          M' ∈ L.map (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod k))) := by
        rintro _ rfl; decide
      have hmem := hmem_aux (2 ^ 1) rfl M
      obtain ⟨A, _, hA⟩ := List.mem_map.mp hmem
      exact ⟨A, hA.symm⟩
    obtain ⟨A, rfl⟩ := hcases
    exact liftZ A
  have hker : φ.ker = (Kn 1).subgroupOf K2 := by
    ext k
    change π (eK.symm k) = 1 ↔ k.1 ∈ Kn 1
    constructor
    · intro hk
      refine ⟨eK.symm k, hk, ?_⟩
      have := eK.apply_symm_apply k
      exact congr_arg Subtype.val this
    · rintro ⟨x, hx, hxk⟩
      have : eK.symm k = x := eK.injective (by
        rw [eK.apply_symm_apply]; exact Subtype.ext hxk.symm)
      rwa [this]
  change ((Kn 1).subgroupOf K2).index = 6
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ_surj,
    Nat.card_congr Subgroup.topEquiv.toEquiv, card_SL2_ZMod2]

lemma K1_isModular : IsModularSubgroup 2 (Kn 1) :=
  ⟨Kn_le_K2 1, by rw [relIndex_K1_eq_six]; decide, ⟨1, le_rfl⟩⟩

/-! ### Section 4: Unitarizability for $\mathrm{Re}(s) = 0$ -/

def evenZMod (n : ℕ) : Finset (ZMod (2 ^ n)) :=
  Finset.univ.filter fun r : ZMod (2 ^ n) => r.val % 2 = 0

def oddZMod (n : ℕ) : Finset (ZMod (2 ^ n)) :=
  Finset.univ.filter fun r : ZMod (2 ^ n) => r.val % 2 = 1

def rawPair {s : ℂ} (n : ℕ) (f g : Vs s) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ *
    ((∑ r : ZMod (2 ^ n),
        starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]))) * g.1 (lowerMat (r.val : ℚ_[2]))) +
     (∑ r ∈ evenZMod n,
        starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]))) * g.1 (infMat (r.val : ℚ_[2]))))

lemma sum_zmod_succ_eq {n : ℕ} (F : ℕ → ℂ)
    (hper : ∀ k < 2 ^ n, F (k + 2 ^ n) = F k) :
    (∑ r : ZMod (2 ^ (n + 1)), F r.val) = 2 * ∑ r : ZMod (2 ^ n), F r.val := by
  have h1 : ∀ m : ℕ, [NeZero m] →
      (∑ r : ZMod m, F r.val) = ∑ k ∈ Finset.range m, F k := by
    intro m _
    refine Finset.sum_bij (fun (r : ZMod m) _ => r.val)
      (fun r _ => Finset.mem_range.mpr r.val_lt)
      (fun r₁ _ r₂ _ h => ZMod.val_injective m h)
      (fun k hk => ⟨(k : ZMod m), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ => rfl)
  rw [h1 (2 ^ (n + 1)), h1 (2 ^ n)]
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  rw [hpow, Finset.sum_range_add]
  have hshift : (∑ x ∈ Finset.range (2 ^ n), F (2 ^ n + x)) =
      ∑ x ∈ Finset.range (2 ^ n), F x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [add_comm]
    exact hper x (Finset.mem_range.mp hx)
  rw [hshift, two_mul]

lemma toZModPow_add_pow (n k : ℕ) :
    PadicInt.toZModPow n (((k + 2 ^ n : ℕ) : ℤ_[2])) = PadicInt.toZModPow n (k : ℤ_[2]) := by
  rw [toZModPow_natCast, toZModPow_natCast, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have : ((2 : ZMod (2 ^ n)) ^ n) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ n)
  rw [this, add_zero]

lemma rawPair_succ {s : ℂ} {n : ℕ} (hn : 1 ≤ n) {f g : Vs s}
    (hf : ∀ k ∈ Kn n, ∀ x, f.1 (x * k) = f.1 x)
    (hg : ∀ k ∈ Kn n, ∀ x, g.1 (x * k) = g.1 x) :
    rawPair (n + 1) f g = rawPair n f g := by
  have h2n_even : (2 ^ n) % 2 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [pow_succ]
  have h0 : (∑ r : ZMod (2 ^ (n + 1)),
      starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]))) * g.1 (lowerMat (r.val : ℚ_[2]))) =
      2 * ∑ r : ZMod (2 ^ n),
        starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]))) * g.1 (lowerMat (r.val : ℚ_[2])) := by
    refine sum_zmod_succ_eq (fun k =>
      starRingEnd ℂ (f.1 (lowerMat (k : ℚ_[2]))) * g.1 (lowerMat (k : ℚ_[2]))) fun k _ => ?_
    have hfk : f.1 (lowerMat (((k + 2 ^ n : ℕ) : ℚ_[2]))) = f.1 (lowerMat (k : ℚ_[2])) :=
      fixed_Kn_lower_congr hf (toZModPow_add_pow n k)
    have hgk : g.1 (lowerMat (((k + 2 ^ n : ℕ) : ℚ_[2]))) = g.1 (lowerMat (k : ℚ_[2])) :=
      fixed_Kn_lower_congr hg (toZModPow_add_pow n k)
    exact congrArg₂ (fun a b => starRingEnd ℂ a * b) hfk hgk
  have h1 : (∑ r ∈ evenZMod (n + 1),
      starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]))) * g.1 (infMat (r.val : ℚ_[2]))) =
      2 * ∑ r ∈ evenZMod n,
        starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]))) * g.1 (infMat (r.val : ℚ_[2])) := by
    simp only [evenZMod, Finset.sum_filter]
    refine sum_zmod_succ_eq (fun k =>
      if k % 2 = 0 then
        starRingEnd ℂ (f.1 (infMat (k : ℚ_[2]))) * g.1 (infMat (k : ℚ_[2]))
      else 0) fun k _ => ?_
    have hmod : (k + 2 ^ n) % 2 = k % 2 := by omega
    rw [hmod]
    split_ifs
    · have hfk : f.1 (infMat (((k + 2 ^ n : ℕ) : ℚ_[2]))) = f.1 (infMat (k : ℚ_[2])) :=
        fixed_Kn_inf_congr hf (toZModPow_add_pow n k)
      have hgk : g.1 (infMat (((k + 2 ^ n : ℕ) : ℚ_[2]))) = g.1 (infMat (k : ℚ_[2])) :=
        fixed_Kn_inf_congr hg (toZModPow_add_pow n k)
      exact congrArg₂ (fun a b => starRingEnd ℂ a * b) hfk hgk
    · rfl
  rw [rawPair, rawPair, h0, h1, pow_succ]
  ring

lemma rawPair_add_level {s : ℂ} {n : ℕ} (hn : 1 ≤ n) {f g : Vs s}
    (hf : ∀ k ∈ Kn n, ∀ x, f.1 (x * k) = f.1 x)
    (hg : ∀ k ∈ Kn n, ∀ x, g.1 (x * k) = g.1 x) :
    ∀ d : ℕ, rawPair (n + d) f g = rawPair n f g
  | 0 => rfl
  | d + 1 =>
    (rawPair_succ (by omega)
      (fun k hk => hf k (Kn_anti (Nat.le_add_right n d) hk))
      (fun k hk => hg k (Kn_anti (Nat.le_add_right n d) hk))).trans
      (rawPair_add_level hn hf hg d)

lemma rawPair_indep {s : ℂ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {f g : Vs s}
    (hfn : ∀ k ∈ Kn n, ∀ x, f.1 (x * k) = f.1 x)
    (hgn : ∀ k ∈ Kn n, ∀ x, g.1 (x * k) = g.1 x)
    (hfm : ∀ k ∈ Kn m, ∀ x, f.1 (x * k) = f.1 x)
    (hgm : ∀ k ∈ Kn m, ∀ x, g.1 (x * k) = g.1 x) :
    rawPair n f g = rawPair m f g := by
  have h1 : rawPair (max n m) f g = rawPair n f g := by
    simpa [Nat.add_sub_of_le (le_max_left n m)] using
      rawPair_add_level hn hfn hgn (max n m - n)
  have h2 : rawPair (max n m) f g = rawPair m f g := by
    simpa [Nat.add_sub_of_le (le_max_right n m)] using
      rawPair_add_level hm hfm hgm (max n m - m)
  exact h1.symm.trans h2

def levelOf {s : ℂ} (f : Vs s) : ℕ :=
  (vec_smooth_Kn f).choose

lemma levelOf_pos {s : ℂ} (f : Vs s) : 1 ≤ levelOf f :=
  (vec_smooth_Kn f).choose_spec.1

lemma levelOf_spec {s : ℂ} (f : Vs s) :
    ∀ k ∈ Kn (levelOf f), ∀ g : G2, f.1 (g * k) = f.1 g :=
  (vec_smooth_Kn f).choose_spec.2

def pairVal {s : ℂ} (f g : Vs s) : ℂ :=
  rawPair (max (levelOf f) (levelOf g)) f g

lemma pairVal_eq {s : ℂ} (f g : Vs s) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ k ∈ Kn n, ∀ x, f.1 (x * k) = f.1 x)
    (hg : ∀ k ∈ Kn n, ∀ x, g.1 (x * k) = g.1 x) :
    pairVal f g = rawPair n f g :=
  rawPair_indep (le_trans (levelOf_pos f) (le_max_left _ _)) hn
    (fun k hk => levelOf_spec f k (Kn_anti (le_max_left _ _) hk))
    (fun k hk => levelOf_spec g k (Kn_anti (le_max_right _ _) hk))
    hf hg

def sesqForm (s : ℂ) : Vs s →ₗ⋆[ℂ] Vs s →ₗ[ℂ] ℂ where
  toFun f :=
    { toFun := fun g => pairVal f g
      map_add' := fun g₁ g₂ => by
        let N := max (max (levelOf f) (levelOf g₁)) (max (levelOf g₂) (levelOf (g₁ + g₂)))
        have hN : 1 ≤ N := le_trans (levelOf_pos f) (le_trans (le_max_left _ _) (le_max_left _ _))
        have hsp : ∀ (u : Vs s), levelOf u ≤ N → ∀ k ∈ Kn N, ∀ x, u.1 (x * k) = u.1 x :=
          fun u hu k hk => levelOf_spec u k (Kn_anti hu hk)
        rw [pairVal_eq f (g₁ + g₂) hN (hsp f (by omega)) (hsp (g₁ + g₂) (by omega)),
            pairVal_eq f g₁ hN (hsp f (by omega)) (hsp g₁ (by omega)),
            pairVal_eq f g₂ hN (hsp f (by omega)) (hsp g₂ (by omega))]
        simp only [rawPair, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c g => by
        let N := max (max (levelOf f) (levelOf g)) (levelOf (c • g))
        have hN : 1 ≤ N := le_trans (levelOf_pos f) (le_trans (le_max_left _ _) (le_max_left _ _))
        have hsp : ∀ (u : Vs s), levelOf u ≤ N → ∀ k ∈ Kn N, ∀ x, u.1 (x * k) = u.1 x :=
          fun u hu k hk => levelOf_spec u k (Kn_anti hu hk)
        rw [pairVal_eq f (c • g) hN (hsp f (by omega)) (hsp (c • g) (by omega)),
            pairVal_eq f g hN (hsp f (by omega)) (hsp g (by omega))]
        simp only [rawPair, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp only [mul_left_comm _ c, ← Finset.mul_sum]
        ring }
  map_add' f₁ f₂ := by
    ext g
    let N := max (max (levelOf f₁) (levelOf f₂)) (max (levelOf (f₁ + f₂)) (levelOf g))
    have hN : 1 ≤ N := le_trans (levelOf_pos f₁) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hsp : ∀ (u : Vs s), levelOf u ≤ N → ∀ k ∈ Kn N, ∀ x, u.1 (x * k) = u.1 x :=
      fun u hu k hk => levelOf_spec u k (Kn_anti hu hk)
    change pairVal (f₁ + f₂) g = pairVal f₁ g + pairVal f₂ g
    rw [pairVal_eq (f₁ + f₂) g hN (hsp (f₁ + f₂) (by omega)) (hsp g (by omega)),
        pairVal_eq f₁ g hN (hsp f₁ (by omega)) (hsp g (by omega)),
        pairVal_eq f₂ g hN (hsp f₂ (by omega)) (hsp g (by omega))]
    simp only [rawPair, Submodule.coe_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext g
    let N := max (max (levelOf f) (levelOf (c • f))) (levelOf g)
    have hN : 1 ≤ N := le_trans (levelOf_pos f) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hsp : ∀ (u : Vs s), levelOf u ≤ N → ∀ k ∈ Kn N, ∀ x, u.1 (x * k) = u.1 x :=
      fun u hu k hk => levelOf_spec u k (Kn_anti hu hk)
    change pairVal (c • f) g = starRingEnd ℂ c * pairVal f g
    rw [pairVal_eq (c • f) g hN (hsp (c • f) (by omega)) (hsp g (by omega)),
        pairVal_eq f g hN (hsp f (by omega)) (hsp g (by omega))]
    simp only [rawPair, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      ← Finset.mul_sum]
    ring

lemma sesqForm_conj (s : ℂ) (f g : Vs s) :
    starRingEnd ℂ (sesqForm s f g) = sesqForm s g f := by
  change starRingEnd ℂ (pairVal f g) = pairVal g f
  have hmc : ∀ a b : ℂ, starRingEnd ℂ (starRingEnd ℂ a * b) = starRingEnd ℂ b * a := fun a b => by
    simp [mul_comm]
  rw [pairVal, pairVal, max_comm (levelOf g) (levelOf f), rawPair, rawPair]
  simp only [map_mul, map_inv₀, map_pow, map_ofNat, map_add, map_sum, hmc]

lemma sesqForm_pos_def (s : ℂ) (f : Vs s) :
    0 ≤ (sesqForm s f f).re ∧ (sesqForm s f f = 0 → f = 0) := by
  set n := levelOf f
  have hn : 1 ≤ n := levelOf_pos f
  have hself : sesqForm s f f = (((2 : ℝ) ^ n)⁻¹ *
      ((∑ r : ZMod (2 ^ n), Complex.normSq (f.1 (lowerMat (r.val : ℚ_[2])))) +
       (∑ r ∈ evenZMod n, Complex.normSq (f.1 (infMat (r.val : ℚ_[2]))))) : ℝ) := by
    change pairVal f f = _
    rw [pairVal_eq f f hn (levelOf_spec f) (levelOf_spec f)]
    have hmc : ∀ z : ℂ, starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := fun z => by
      rw [mul_comm, Complex.mul_conj]
    simp [rawPair, hmc]
  have h0_nn : 0 ≤ ∑ r : ZMod (2 ^ n), Complex.normSq (f.1 (lowerMat (r.val : ℚ_[2]))) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h1_nn : 0 ≤ ∑ r ∈ evenZMod n, Complex.normSq (f.1 (infMat (r.val : ℚ_[2]))) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [hself, Complex.ofReal_re]
  refine ⟨mul_nonneg hpow_pos.le (add_nonneg h0_nn h1_nn), fun hz => ?_⟩
  have hsum0 : (∑ r : ZMod (2 ^ n), Complex.normSq (f.1 (lowerMat (r.val : ℚ_[2])))) +
      (∑ r ∈ evenZMod n, Complex.normSq (f.1 (infMat (r.val : ℚ_[2])))) = 0 :=
    (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp hz)).resolve_left hpow_pos.ne'
  have hs0 : ∀ r : ZMod (2 ^ n), f.1 (lowerMat (r.val : ℚ_[2])) = 0 := by
    intro r
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
      (by linarith) r (Finset.mem_univ r)
    exact Complex.normSq_eq_zero.mp this
  have hs1 : ∀ r ∈ evenZMod n, f.1 (infMat (r.val : ℚ_[2])) = 0 := by
    intro r hr
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
      (by linarith) r hr
    exact Complex.normSq_eq_zero.mp this
  refine vec_ext_charts (fun x => ?_) (fun y hy => ?_)
  · rw [fixed_Kn_lower_congr (levelOf_spec f) (toZModPow_val n _).symm]
    exact hs0 _
  · rw [fixed_Kn_inf_congr (levelOf_spec f) (toZModPow_val n _).symm]
    exact hs1 _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, zp_norm_lt_one_even_val hn hy⟩)

lemma zmod_odd_isUnit {n : ℕ} (r : ZMod (2 ^ n)) (hr : r.val % 2 = 1) : IsUnit r := by
  rw [← ZMod.natCast_zmod_val r]
  refine (ZMod.isUnit_iff_coprime r.val (2 ^ n)).mpr ?_
  exact Nat.Coprime.pow_right n (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm

lemma zmod_unit_odd {n : ℕ} (hn : 1 ≤ n) (u : (ZMod (2 ^ n))ˣ) : (u : ZMod (2 ^ n)).val % 2 = 1 := by
  have hcop : Nat.Coprime (u : ZMod (2 ^ n)).val (2 ^ n) := by
    refine (ZMod.isUnit_iff_coprime _ _).mp ?_
    rw [ZMod.natCast_zmod_val]; exact u.isUnit
  have h2 : ¬ 2 ∣ (u : ZMod (2 ^ n)).val := by
    intro hd
    have h2d : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have := Nat.dvd_gcd hd h2d
    rw [hcop.gcd_eq_one] at this
    omega
  omega

lemma zp_odd_nat_isUnit {m : ℕ} (hm : m % 2 = 1) : ‖(m : ℚ_[2])‖ = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  have h2k : ‖(2 : ℚ_[2]) * (k : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by
    simpa using even_nat_norm_lt_one (m := 2 * k) (by omega)
  push_cast; rw [add_comm, qp_norm_add_eq_left h2k, norm_one]

lemma zp_inv_toZModPow {n : ℕ} {x : ℤ_[2]} (hx : ‖(x : ℚ_[2])‖ = 1)
    (u : (ZMod (2 ^ n))ˣ) (hu : PadicInt.toZModPow n x = (u : ZMod (2 ^ n))) :
    ∃ z : ℤ_[2], (z : ℚ_[2]) = (x : ℚ_[2])⁻¹ ∧
      PadicInt.toZModPow n z = ((u⁻¹ : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) := by
  have hx_ne : (x : ℚ_[2]) ≠ 0 := by intro h0; simp [h0] at hx
  have hinv_norm : ‖(x : ℚ_[2])⁻¹‖ ≤ 1 := by simp [hx]
  refine ⟨⟨(x : ℚ_[2])⁻¹, hinv_norm⟩, rfl, ?_⟩
  have hmul : x * ⟨(x : ℚ_[2])⁻¹, hinv_norm⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx_ne)
  have h1 : (u : ZMod (2 ^ n)) * PadicInt.toZModPow n ⟨(x : ℚ_[2])⁻¹, hinv_norm⟩ = 1 := by
    calc (u : ZMod (2 ^ n)) * PadicInt.toZModPow n ⟨(x : ℚ_[2])⁻¹, hinv_norm⟩
      _ = PadicInt.toZModPow n x * PadicInt.toZModPow n ⟨(x : ℚ_[2])⁻¹, hinv_norm⟩ := by rw [hu]
      _ = PadicInt.toZModPow n (x * ⟨(x : ℚ_[2])⁻¹, hinv_norm⟩) := (map_mul _ _ _).symm
      _ = 1 := by rw [hmul, map_one]
  have hinvu : ((u⁻¹ : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) * (u : ZMod (2 ^ n)) = 1 := u.inv_mul
  calc PadicInt.toZModPow n ⟨(x : ℚ_[2])⁻¹, hinv_norm⟩
    _ = (((u⁻¹ : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) * (u : ZMod (2 ^ n))) *
        PadicInt.toZModPow n ⟨(x : ℚ_[2])⁻¹, hinv_norm⟩ := by rw [hinvu, one_mul]
    _ = ((u⁻¹ : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) := by rw [mul_assoc, h1, mul_one]


lemma pairTerm_eq {s : ℂ} (hs : s.re = 0) (f g : Vs s) (x : G2) :
    (∀ _ : ‖x.1 1 0‖ ≤ ‖x.1 1 1‖, ∀ _ : x.1 1 1 ≠ 0,
      starRingEnd ℂ (f.1 x) * g.1 x =
        (((‖x.1 1 1‖⁻¹ ^ 2 : ℝ) : ℂ)) *
          (starRingEnd ℂ (f.1 (lowerMat (x.1 1 0 / x.1 1 1))) *
            g.1 (lowerMat (x.1 1 0 / x.1 1 1)))) ∧
    (∀ _ : ‖x.1 1 1‖ < ‖x.1 1 0‖, ∀ _ : x.1 1 0 ≠ 0,
      starRingEnd ℂ (f.1 x) * g.1 x =
        (((‖x.1 1 0‖⁻¹ ^ 2 : ℝ) : ℂ)) *
          (starRingEnd ℂ (f.1 (infMat (x.1 1 1 / x.1 1 0))) *
            g.1 (infMat (x.1 1 1 / x.1 1 0)))) := by
  refine ⟨fun h h1 => ?_, fun h h0 => ?_⟩
  · rw [vec_eval_chart0 f x h, vec_eval_chart0 g x h, map_mul, norm_inv]
    have hpos : 0 < ‖x.1 1 1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr h1)
    calc (starRingEnd ℂ (((‖x.1 1 1‖⁻¹ : ℝ) : ℂ) ^ (1 + s)) *
            starRingEnd ℂ (f.1 (lowerMat (x.1 1 0 / x.1 1 1)))) *
          ((((‖x.1 1 1‖⁻¹ : ℝ) : ℂ) ^ (1 + s)) * g.1 (lowerMat (x.1 1 0 / x.1 1 1)))
      _ = (starRingEnd ℂ (((‖x.1 1 1‖⁻¹ : ℝ) : ℂ) ^ (1 + s)) *
            (((‖x.1 1 1‖⁻¹ : ℝ) : ℂ) ^ (1 + s))) *
          (starRingEnd ℂ (f.1 (lowerMat (x.1 1 0 / x.1 1 1))) *
            g.1 (lowerMat (x.1 1 0 / x.1 1 1))) := by ring
      _ = _ := by rw [cpow_norm_eq_of_re_zero hpos hs]
  · rw [vec_eval_chartInf f x h, vec_eval_chartInf g x h, map_mul, norm_inv]
    have hpos : 0 < ‖x.1 1 0‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr h0)
    calc (starRingEnd ℂ (((‖x.1 1 0‖⁻¹ : ℝ) : ℂ) ^ (1 + s)) *
            starRingEnd ℂ (f.1 (infMat (x.1 1 1 / x.1 1 0)))) *
          ((((‖x.1 1 0‖⁻¹ : ℝ) : ℂ) ^ (1 + s)) * g.1 (infMat (x.1 1 1 / x.1 1 0)))
      _ = (starRingEnd ℂ (((‖x.1 1 0‖⁻¹ : ℝ) : ℂ) ^ (1 + s)) *
            (((‖x.1 1 0‖⁻¹ : ℝ) : ℂ) ^ (1 + s))) *
          (starRingEnd ℂ (f.1 (infMat (x.1 1 1 / x.1 1 0))) *
            g.1 (infMat (x.1 1 1 / x.1 1 0))) := by ring
      _ = _ := by rw [cpow_norm_eq_of_re_zero hpos hs]

lemma weyl_odd_term {s : ℂ} (hs : s.re = 0) (f g : Vs s) (N : ℕ)
    (hf : ∀ k ∈ Kn N, ∀ x : G2, f.1 (x * k) = f.1 x)
    (hg : ∀ k ∈ Kn N, ∀ x : G2, g.1 (x * k) = g.1 x)
    (r : ZMod (2 ^ N)) (hrodd : r.val % 2 = 1) :
    starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]) * weylMat)) *
        g.1 (lowerMat (r.val : ℚ_[2]) * weylMat) =
      starRingEnd ℂ
          (f.1 (lowerMat ((-(((zmod_odd_isUnit r hrodd).unit⁻¹ :
            (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))).val : ℚ_[2]))) *
        g.1 (lowerMat ((-(((zmod_odd_isUnit r hrodd).unit⁻¹ :
          (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))).val : ℚ_[2])) := by
  have hnorm : ‖(r.val : ℚ_[2])‖ = 1 := zp_odd_nat_isUnit hrodd
  set x := lowerMat (r.val : ℚ_[2]) * weylMat
  have hx10 : x.1 1 0 = -1 := by simp [x, lowerMat, weylMat]
  have hx11 : x.1 1 1 = (r.val : ℚ_[2]) := by simp [x, lowerMat, weylMat]
  have hle : ‖x.1 1 0‖ ≤ ‖x.1 1 1‖ := by rw [hx10, hx11, hnorm]; simp
  have h1 : x.1 1 1 ≠ 0 := by
    intro h0; rw [h0] at hx11; rw [← hx11, norm_zero] at hnorm; norm_num at hnorm
  have hpt := (pairTerm_eq hs f g x).1 hle h1
  rw [hx11, hnorm, show (((1⁻¹ ^ 2 : ℝ) : ℂ)) = 1 by norm_num, one_mul, hx10] at hpt
  refine hpt.trans ?_
  let u := (zmod_odd_isUnit r hrodd).unit
  obtain ⟨z, hz, hmod⟩ := zp_inv_toZModPow (n := N) (x := (r.val : ℤ_[2])) hnorm u
    (toZModPow_val N r)
  have hdiv : (-1 : ℚ_[2]) / (r.val : ℚ_[2]) = ((-z : ℤ_[2]) : ℚ_[2]) := by
    have hz' : (z : ℚ_[2]) = (r.val : ℚ_[2])⁻¹ := by simpa [-ZMod.natCast_val] using hz
    change (-1 : ℚ_[2]) / (r.val : ℚ_[2]) = -(z : ℚ_[2])
    rw [neg_div, one_div, hz']
  have hcong : PadicInt.toZModPow N (-z) =
      PadicInt.toZModPow N ((-((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))).val : ℤ_[2]) := by
    rw [map_neg, hmod, toZModPow_val]
  rw [hdiv]
  exact congrArg₂ (fun a b => starRingEnd ℂ a * b)
    (fixed_Kn_lower_congr hf hcong) (fixed_Kn_lower_congr hg hcong)

lemma sesqForm_weyl {s : ℂ} (hs : s.re = 0) (f g : Vs s) :
    sesqForm s (πs s weylMat f) (πs s weylMat g) = sesqForm s f g := by
  let N := max (max (levelOf f) (levelOf g))
    (max (levelOf (πs s weylMat f)) (levelOf (πs s weylMat g)))
  have hN : 1 ≤ N := le_trans (levelOf_pos f) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hsp : ∀ (u : Vs s), levelOf u ≤ N → ∀ k ∈ Kn N, ∀ x, u.1 (x * k) = u.1 x :=
    fun u hu k hk => levelOf_spec u k (Kn_anti hu hk)
  have hf := hsp f (by omega)
  have hg := hsp g (by omega)
  change pairVal (πs s weylMat f) (πs s weylMat g) = pairVal f g
  rw [pairVal_eq _ _ hN (hsp _ (by omega)) (hsp _ (by omega)), pairVal_eq f g hN hf hg]
  let A : ZMod (2 ^ N) → ℂ := fun r =>
    starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]))) * g.1 (lowerMat (r.val : ℚ_[2]))
  let B : ZMod (2 ^ N) → ℂ := fun r =>
    starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]))) * g.1 (infMat (r.val : ℚ_[2]))
  have hpart : (Finset.univ : Finset (ZMod (2 ^ N))) = evenZMod N ∪ oddZMod N := by
    ext r; simp only [Finset.mem_univ, Finset.mem_union, evenZMod, oddZMod, Finset.mem_filter,
      true_and, true_iff]; omega
  have hdisj : Disjoint (evenZMod N) (oddZMod N) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [evenZMod, oddZMod, Finset.mem_filter] at h1 h2; omega
  have hneg_even : ∀ r ∈ evenZMod N, -r ∈ evenZMod N := by
    intro r hr
    have hre : r.val % 2 = 0 := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.neg_val]
    split_ifs with h0
    · simp
    · have h2N : (2 ^ N) % 2 = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩; rw [hm, pow_succ]; omega
      have hlt := r.val_lt
      omega
  have hL_even : (∑ r ∈ evenZMod N,
      starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]) * weylMat)) *
        g.1 (lowerMat (r.val : ℚ_[2]) * weylMat)) = ∑ r ∈ evenZMod N, B r := by
    have hterm1 : ∀ r ∈ evenZMod N,
        starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]) * weylMat)) *
          g.1 (lowerMat (r.val : ℚ_[2]) * weylMat) = B (-r) := by
      intro r _
      have hmat : lowerMat (r.val : ℚ_[2]) * weylMat = infMat (-(r.val : ℚ_[2])) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat, weylMat, infMat]
      rw [hmat]
      have hcong : PadicInt.toZModPow N (-(r.val : ℤ_[2])) =
          PadicInt.toZModPow N ((-r).val : ℤ_[2]) := by
        rw [map_neg, toZModPow_val, toZModPow_val]
      have h1 : f.1 (infMat (-(r.val : ℚ_[2]))) = f.1 (infMat ((-r).val : ℚ_[2])) :=
        fixed_Kn_inf_congr hf hcong
      have h2 : g.1 (infMat (-(r.val : ℚ_[2]))) = g.1 (infMat ((-r).val : ℚ_[2])) :=
        fixed_Kn_inf_congr hg hcong
      exact congrArg₂ (fun a b => starRingEnd ℂ a * b) h1 h2
    rw [Finset.sum_congr rfl hterm1]
    exact Finset.sum_bij (fun r _ => -r) hneg_even (fun _ _ _ _ h => neg_inj.mp h)
      (fun r hr => ⟨-r, hneg_even r hr, neg_neg r⟩) (fun _ _ => rfl)
  have hL_odd : (∑ r ∈ oddZMod N,
      starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]) * weylMat)) *
        g.1 (lowerMat (r.val : ℚ_[2]) * weylMat)) = ∑ r ∈ oddZMod N, A r := by
    let invOdd : (r : ZMod (2 ^ N)) → r ∈ oddZMod N → ZMod (2 ^ N) := fun r hr =>
      -(((zmod_odd_isUnit r (Finset.mem_filter.mp hr).2).unit⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))
    have hinv_mem : ∀ r (hr : r ∈ oddZMod N), invOdd r hr ∈ oddZMod N := fun r hr =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        zmod_unit_odd hN (-(zmod_odd_isUnit r (Finset.mem_filter.mp hr).2).unit⁻¹)⟩
    have hinv_inv : ∀ r (hr : r ∈ oddZMod N), invOdd (invOdd r hr) (hinv_mem r hr) = r := by
      intro r hr
      let u := (zmod_odd_isUnit r (Finset.mem_filter.mp hr).2).unit
      let v := (zmod_odd_isUnit (invOdd r hr) (Finset.mem_filter.mp (hinv_mem r hr)).2).unit
      have hvu : v = -u⁻¹ := Units.ext rfl
      have hvi : v⁻¹ = -u := by apply mul_left_cancel (a := v); rw [mul_inv_cancel, hvu]; ext; simp
      change -((v⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) = (u : ZMod (2 ^ N))
      simp [hvi]
    refine Finset.sum_bij invOdd hinv_mem
      (fun r₁ hr₁ r₂ hr₂ heq => by
        have hc : ∀ (x y : ZMod (2 ^ N)) (hx : x ∈ oddZMod N) (hy : y ∈ oddZMod N),
            x = y → invOdd x hx = invOdd y hy := by rintro x _ hx hy rfl; rfl
        exact (hinv_inv r₁ hr₁).symm.trans ((hc _ _ (hinv_mem r₁ hr₁) (hinv_mem r₂ hr₂) heq).trans (hinv_inv r₂ hr₂)))
      (fun r hr => ⟨invOdd r hr, hinv_mem r hr, hinv_inv r hr⟩) fun r hr => ?_
    exact weyl_odd_term hs f g N hf hg r (Finset.mem_filter.mp hr).2
  have hI_even : (∑ r ∈ evenZMod N,
      starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]) * weylMat)) *
        g.1 (infMat (r.val : ℚ_[2]) * weylMat)) = ∑ r ∈ evenZMod N, A r := by
    have hterm' : ∀ r ∈ evenZMod N,
        starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]) * weylMat)) *
          g.1 (infMat (r.val : ℚ_[2]) * weylMat) = A (-r) := by
      intro r hr
      set x := infMat (r.val : ℚ_[2]) * weylMat
      have hx10 : x.1 1 0 = (r.val : ℚ_[2]) := by simp [x, infMat, weylMat]
      have hx11 : x.1 1 1 = -1 := by simp [x, infMat, weylMat]
      have hrlt : ‖(r.val : ℚ_[2])‖ < 1 := even_nat_norm_lt_one (Finset.mem_filter.mp hr).2
      have hle : ‖x.1 1 0‖ ≤ ‖x.1 1 1‖ := by rw [hx10, hx11, norm_neg, norm_one]; exact hrlt.le
      have h1 : x.1 1 1 ≠ 0 := by rw [hx11]; norm_num
      rw [(pairTerm_eq hs f g x).1 hle h1, hx10, hx11]
      have hdiv : (r.val : ℚ_[2]) / (-1 : ℚ_[2]) = ((-(r.val : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) := by
        push_cast; ring
      simp only [norm_neg, norm_one, inv_one, one_pow, Complex.ofReal_one, one_mul, hdiv]
      have hcong : PadicInt.toZModPow N (-(r.val : ℤ_[2])) =
          PadicInt.toZModPow N ((-r).val : ℤ_[2]) := by
        rw [map_neg, toZModPow_val, toZModPow_val]
      exact congrArg₂ (fun a b => starRingEnd ℂ a * b)
        (fixed_Kn_lower_congr hf hcong) (fixed_Kn_lower_congr hg hcong)
    rw [Finset.sum_congr rfl hterm']
    exact Finset.sum_bij (fun r _ => -r) hneg_even (fun _ _ _ _ h => neg_inj.mp h)
      (fun r hr => ⟨-r, hneg_even r hr, neg_neg r⟩) (fun _ _ => rfl)
  simp only [rawPair]
  congr 1
  change (∑ r : ZMod (2 ^ N),
      starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]) * weylMat)) *
        g.1 (lowerMat (r.val : ℚ_[2]) * weylMat)) +
    (∑ r ∈ evenZMod N,
      starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]) * weylMat)) *
        g.1 (infMat (r.val : ℚ_[2]) * weylMat)) =
    (∑ r : ZMod (2 ^ N), A r) + ∑ r ∈ evenZMod N, B r
  rw [hpart, Finset.sum_union hdisj, Finset.sum_union hdisj, hL_even, hL_odd, hI_even]
  ring

lemma sesqForm_lower_zp {s : ℂ} (hs : s.re = 0) (c : ℤ_[2]) (f g : Vs s) :
    sesqForm s (πs s (lowerMat c) f) (πs s (lowerMat c) g) = sesqForm s f g := by
  let N := max (max (levelOf f) (levelOf g))
    (max (levelOf (πs s (lowerMat c) f)) (levelOf (πs s (lowerMat c) g)))
  have hN : 1 ≤ N := le_trans (levelOf_pos f) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hsp : ∀ (u : Vs s), levelOf u ≤ N → ∀ k ∈ Kn N, ∀ x, u.1 (x * k) = u.1 x :=
    fun u hu k hk => levelOf_spec u k (Kn_anti hu hk)
  have hf := hsp f (by omega)
  have hg := hsp g (by omega)
  change pairVal _ _ = pairVal f g
  rw [pairVal_eq _ _ hN (hsp _ (by omega)) (hsp _ (by omega)), pairVal_eq f g hN hf hg]
  let A : ZMod (2 ^ N) → ℂ := fun r =>
    starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]))) * g.1 (lowerMat (r.val : ℚ_[2]))
  let B : ZMod (2 ^ N) → ℂ := fun r =>
    starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]))) * g.1 (infMat (r.val : ℚ_[2]))
  set cr := PadicInt.toZModPow N c
  have hL : (∑ r : ZMod (2 ^ N),
      starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]) * lowerMat c)) *
        g.1 (lowerMat (r.val : ℚ_[2]) * lowerMat c)) = ∑ r : ZMod (2 ^ N), A r := by
    refine Finset.sum_bij (fun r _ => r + cr) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => add_right_cancel h)
      (fun r _ => ⟨r - cr, Finset.mem_univ _, sub_add_cancel r cr⟩) fun r _ => ?_
    rw [← lowerMat_add]
    have hcong : PadicInt.toZModPow N ((r.val : ℤ_[2]) + c) =
        PadicInt.toZModPow N ((r + cr).val : ℤ_[2]) := by
      rw [map_add, toZModPow_val, toZModPow_val]
    have h1 := fixed_Kn_lower_congr hf hcong
    have h2 := fixed_Kn_lower_congr hg hcong
    simpa [-ZMod.natCast_val, A] using congrArg₂ (fun a b => starRingEnd ℂ a * b) h1 h2
  have heven_one_add : ∀ (a : ZMod (2 ^ N)) {r : ZMod (2 ^ N)}, r.val % 2 = 0 →
      (1 + a * r).val % 2 = 1 := by
    intro a r hr
    have h2N : 2 ∣ 2 ^ N := dvd_pow_self 2 (by omega)
    have hval : (1 + a * r).val % 2 = (1 + a.val * r.val) % 2 := by
      have : (1 + a * r : ZMod (2 ^ N)) = ((1 + a.val * r.val : ℕ) : ZMod (2 ^ N)) := by simp
      rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2N]
    rw [hval, Nat.add_mod, Nat.mul_mod, hr]; simp
  let mob : (a : ZMod (2 ^ N)) → (r : ZMod (2 ^ N)) → r ∈ evenZMod N → ZMod (2 ^ N) :=
    fun a r hr =>
      r * (((zmod_odd_isUnit (1 + a * r)
        (heven_one_add a (Finset.mem_filter.mp hr).2)).unit⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))
  have hmob_mem : ∀ a r (hr : r ∈ evenZMod N), mob a r hr ∈ evenZMod N := by
    intro a r hr
    have hre : r.val % 2 = 0 := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    set u := ((zmod_odd_isUnit (1 + a * r) (heven_one_add a hre)).unit⁻¹ : (ZMod (2 ^ N))ˣ)
    have h2N : 2 ∣ 2 ^ N := dvd_pow_self 2 (by omega)
    have : (r * (u : ZMod (2 ^ N))).val % 2 = (r.val * (u : ZMod (2 ^ N)).val) % 2 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val r, ← ZMod.natCast_zmod_val (u : ZMod (2 ^ N)),
        ← Nat.cast_mul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2N]
    rw [this, Nat.mul_mod, hre]; simp
  have hmob_inv : ∀ a r (hr : r ∈ evenZMod N),
      mob (-a) (mob a r hr) (hmob_mem a r hr) = r := by
    intro a r hr
    have hre := (Finset.mem_filter.mp hr).2
    set u := (zmod_odd_isUnit (1 + a * r) (heven_one_add a hre)).unit
    have hu : (u : ZMod (2 ^ N)) = 1 + a * r := rfl
    set s' := mob a r hr
    have hs' : s' = r * ((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) := rfl
    set v := (zmod_odd_isUnit (1 + (-a) * s')
      (heven_one_add (-a) (Finset.mem_filter.mp (hmob_mem a r hr)).2)).unit
    have hv : (v : ZMod (2 ^ N)) = ((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) := by
      change 1 + (-a) * (r * ((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))) = _
      have h1 : (1 : ZMod (2 ^ N)) = (u : ZMod (2 ^ N)) * ((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) :=
        u.val_inv.symm
      conv_lhs => rw [h1, hu]
      ring
    have hv_inv : ((v⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) = (u : ZMod (2 ^ N)) := by
      have : v = u⁻¹ := Units.ext hv
      simp [this]
    change s' * ((v⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) = r
    rw [hs', hv_inv, mul_assoc, Units.inv_mul u, mul_one]
  have hI : (∑ r ∈ evenZMod N,
      starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]) * lowerMat c)) *
        g.1 (infMat (r.val : ℚ_[2]) * lowerMat c)) = ∑ r ∈ evenZMod N, B r := by
    refine Finset.sum_bij (mob cr) (hmob_mem cr)
      (fun r₁ hr₁ r₂ hr₂ h => by
        have h1 := hmob_inv cr r₁ hr₁
        have h2 := hmob_inv cr r₂ hr₂
        have hcongr : ∀ (x y : ZMod (2 ^ N)) (hx : x ∈ evenZMod N) (hy : y ∈ evenZMod N),
            x = y → mob (-cr) x hx = mob (-cr) y hy := by rintro x _ hx hy rfl; rfl
        have heq := hcongr _ _ (hmob_mem cr r₁ hr₁) (hmob_mem cr r₂ hr₂) h
        exact h1.symm.trans (heq.trans h2))
      (fun r hr => ⟨mob (-cr) r hr, hmob_mem (-cr) r hr, by
        simpa using hmob_inv (-cr) r hr⟩) fun r hr => ?_
    have hre := (Finset.mem_filter.mp hr).2
    have hrlt : ‖(r.val : ℚ_[2])‖ < 1 := even_nat_norm_lt_one hre
    have hden_norm : ‖(1 : ℚ_[2]) + (c : ℚ_[2]) * (r.val : ℚ_[2])‖ = 1 := by
      rw [qp_norm_add_eq_left, norm_one]
      rw [norm_one, norm_mul]
      calc ‖(c : ℚ_[2])‖ * ‖(r.val : ℚ_[2])‖ ≤ 1 * ‖(r.val : ℚ_[2])‖ :=
            mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
        _ < 1 := by simpa using hrlt
    set x := infMat (r.val : ℚ_[2]) * lowerMat c
    have hx10 : x.1 1 0 = -(1 + (c : ℚ_[2]) * (r.val : ℚ_[2])) := by
      simp [x, infMat, lowerMat]; ring
    have hx11 : x.1 1 1 = -(r.val : ℚ_[2]) := by simp [x, infMat, lowerMat]
    have hlt : ‖x.1 1 1‖ < ‖x.1 1 0‖ := by rw [hx10, hx11, norm_neg, norm_neg, hden_norm]; exact hrlt
    have h0 : x.1 1 0 ≠ 0 := by intro hz; rw [hz, norm_zero] at hlt; linarith [norm_nonneg (x.1 1 1)]
    rw [(pairTerm_eq hs f g x).2 hlt h0]
    simp only [hx10, hx11, norm_neg, hden_norm, inv_one, one_pow, Complex.ofReal_one, one_mul,
      neg_div_neg_eq]
    let u := (zmod_odd_isUnit (1 + cr * r) (heven_one_add cr hre)).unit
    obtain ⟨z, hz, hmod⟩ := zp_inv_toZModPow (n := N) (x := 1 + c * (r.val : ℤ_[2]))
      (by push_cast; exact hden_norm) u
      (by rw [map_add, map_one, map_mul, toZModPow_val]; rfl)
    have hdiv : (r.val : ℚ_[2]) / (1 + (c : ℚ_[2]) * (r.val : ℚ_[2])) =
        (((r.val : ℤ_[2]) * z : ℤ_[2]) : ℚ_[2]) := by
      rw [div_eq_mul_inv, show (1 + (c : ℚ_[2]) * (r.val : ℚ_[2])) = ((1 + c * (r.val : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) by push_cast; rfl, ← hz]
      push_cast; rfl
    have hcong : PadicInt.toZModPow N ((r.val : ℤ_[2]) * z) =
        PadicInt.toZModPow N ((mob cr r hr).val : ℤ_[2]) := by
      rw [map_mul, toZModPow_val, hmod, toZModPow_val]
    have h1 := fixed_Kn_inf_congr hf hcong
    have h2 := fixed_Kn_inf_congr hg hcong
    simpa [-ZMod.natCast_val, B, hdiv] using congrArg₂ (fun a b => starRingEnd ℂ a * b) h1 h2
  simp only [rawPair]
  congr 1
  exact congrArg₂ (· + ·) hL hI

lemma sesqForm_diag_unit {s : ℂ} (hs : s.re = 0) (u : ℤ_[2]ˣ) (f g : Vs s) :
    let uq : ℚ_[2]ˣ := Units.map (PadicInt.Coe.ringHom (p := 2)).toMonoidHom u
    sesqForm s (πs s (diagMat uq) f) (πs s (diagMat uq) g) = sesqForm s f g := by
  intro uq
  have hu_norm : ‖((u : ℤ_[2]) : ℚ_[2])‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
  have huinv_norm : ‖(((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])‖ = 1 :=
    PadicInt.isUnit_iff.mp u⁻¹.isUnit
  let N := max (max (levelOf f) (levelOf g))
    (max (levelOf (πs s (diagMat uq) f)) (levelOf (πs s (diagMat uq) g)))
  have hN : 1 ≤ N := le_trans (levelOf_pos f) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hsp : ∀ (w : Vs s), levelOf w ≤ N → ∀ k ∈ Kn N, ∀ x, w.1 (x * k) = w.1 x :=
    fun w hw k hk => levelOf_spec w k (Kn_anti hw hk)
  have hf := hsp f (by omega)
  have hg := hsp g (by omega)
  change pairVal _ _ = pairVal f g
  rw [pairVal_eq _ _ hN (hsp _ (by omega)) (hsp _ (by omega)), pairVal_eq f g hN hf hg]
  let A : ZMod (2 ^ N) → ℂ := fun r =>
    starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]))) * g.1 (lowerMat (r.val : ℚ_[2]))
  let B : ZMod (2 ^ N) → ℂ := fun r =>
    starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]))) * g.1 (infMat (r.val : ℚ_[2]))
  let ur : (ZMod (2 ^ N))ˣ := Units.map (PadicInt.toZModPow (p := 2) N).toMonoidHom u
  have hL : (∑ r : ZMod (2 ^ N),
      starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]) * diagMat uq)) *
        g.1 (lowerMat (r.val : ℚ_[2]) * diagMat uq)) = ∑ r : ZMod (2 ^ N), A r := by
    refine Finset.sum_bij (fun r _ => (ur ^ 2 : (ZMod (2 ^ N))ˣ) * r)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => (ur ^ 2).isUnit.mul_left_cancel h)
      (fun r _ => ⟨((ur ^ 2)⁻¹ : (ZMod (2 ^ N))ˣ) * r, Finset.mem_univ _, by rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩) fun r _ => ?_
    set x := lowerMat (r.val : ℚ_[2]) * diagMat uq
    have hx10 : x.1 1 0 = ((u : ℤ_[2]) : ℚ_[2]) * (r.val : ℚ_[2]) := by
      simp [x, lowerMat, diagMat, borelMatrix, uq, coe_ringHom_apply]; ring
    have hx11 : x.1 1 1 = (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := by
      have hiu : (((u : ℤ_[2]) : ℚ_[2]))⁻¹ = (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := by
        change (PadicInt.Coe.ringHom (u : ℤ_[2]))⁻¹ = PadicInt.Coe.ringHom ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
        exact ((Units.map (PadicInt.Coe.ringHom (p := 2)).toMonoidHom u).val_inv_eq_inv_val).symm
      simp [x, lowerMat, diagMat, borelMatrix, uq, coe_ringHom_apply, hiu]
    have hle : ‖x.1 1 0‖ ≤ ‖x.1 1 1‖ := by
      rw [hx10, hx11, norm_mul, hu_norm, huinv_norm, one_mul]
      exact qp_norm_natCast_le_one r.val
    have h1 : x.1 1 1 ≠ 0 := by intro hz; rw [hx11] at hz; simp [hz] at huinv_norm
    rw [(pairTerm_eq hs f g x).1 hle h1]
    rw [hx10, hx11, huinv_norm]; simp only [inv_one, one_pow, Complex.ofReal_one, one_mul]
    have hdiv : ((u : ℤ_[2]) : ℚ_[2]) * (r.val : ℚ_[2]) /
        (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) =
        ((((u : ℤ_[2]) ^ 2 * (r.val : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) := by
      have hmul : ((u : ℤ_[2]) : ℚ_[2]) * (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = 1 :=
        congr_arg Subtype.val (show (u : ℤ_[2]) * ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 from u.val_inv)
      have hne : (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) ≠ 0 := fun h => by simp [h] at hmul
      rw [div_eq_iff hne]; symm; push_cast
      calc ((u : ℤ_[2]) : ℚ_[2]) ^ 2 * (r.val : ℚ_[2]) * (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])
        _ = ((u : ℤ_[2]) : ℚ_[2]) * (r.val : ℚ_[2]) *
            (((u : ℤ_[2]) : ℚ_[2]) * (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])) := by ring
        _ = ((u : ℤ_[2]) : ℚ_[2]) * (r.val : ℚ_[2]) := by rw [hmul, mul_one]
    have hcong : PadicInt.toZModPow N ((u : ℤ_[2]) ^ 2 * (r.val : ℤ_[2])) =
        PadicInt.toZModPow N ((((ur ^ 2 : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) * r).val : ℤ_[2]) := by
      rw [map_mul, map_pow, toZModPow_val, toZModPow_val]; rfl
    rw [hdiv]
    exact congrArg₂ (fun a b => starRingEnd ℂ a * b)
      (fixed_Kn_lower_congr hf hcong) (fixed_Kn_lower_congr hg hcong)
  have hmul_even : ∀ (v : (ZMod (2 ^ N))ˣ), ∀ r ∈ evenZMod N,
      (v : ZMod (2 ^ N)) * r ∈ evenZMod N := by
    intro v r hr
    have hre := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h2N : 2 ∣ 2 ^ N := dvd_pow_self 2 (by omega)
    have : ((v : ZMod (2 ^ N)) * r).val % 2 = ((v : ZMod (2 ^ N)).val * r.val) % 2 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (v : ZMod (2 ^ N)), ← ZMod.natCast_zmod_val r,
        ← Nat.cast_mul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2N]
    rw [this, Nat.mul_mod, hre]; simp
  have hI : (∑ r ∈ evenZMod N,
      starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]) * diagMat uq)) *
        g.1 (infMat (r.val : ℚ_[2]) * diagMat uq)) = ∑ r ∈ evenZMod N, B r := by
    refine Finset.sum_bij (fun r _ => (((ur ^ 2)⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) * r)
      (hmul_even (ur ^ 2)⁻¹)
      (fun _ _ _ _ h => (ur ^ 2)⁻¹.isUnit.mul_left_cancel h)
      (fun r hr => ⟨((ur ^ 2 : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) * r, hmul_even (ur ^ 2) r hr,
        by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]⟩) fun r hr => ?_
    have hrlt : ‖(r.val : ℚ_[2])‖ < 1 := even_nat_norm_lt_one (Finset.mem_filter.mp hr).2
    set x := infMat (r.val : ℚ_[2]) * diagMat uq
    have hx10 : x.1 1 0 = -((u : ℤ_[2]) : ℚ_[2]) := by
      simp [x, infMat, diagMat, borelMatrix, uq, coe_ringHom_apply]
    have hx11 : x.1 1 1 = -(((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (r.val : ℚ_[2]) := by
      have hiu : (((u : ℤ_[2]) : ℚ_[2]))⁻¹ = (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := by
        change (PadicInt.Coe.ringHom (u : ℤ_[2]))⁻¹ = PadicInt.Coe.ringHom ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
        exact ((Units.map (PadicInt.Coe.ringHom (p := 2)).toMonoidHom u).val_inv_eq_inv_val).symm
      simp [x, infMat, diagMat, borelMatrix, uq, coe_ringHom_apply, hiu]; ring
    have hlt : ‖x.1 1 1‖ < ‖x.1 1 0‖ := by
      rw [hx10, hx11, norm_neg, norm_mul, norm_neg, hu_norm, huinv_norm, one_mul]; exact hrlt
    have h0 : x.1 1 0 ≠ 0 := by
      intro hz; rw [hx10, neg_eq_zero] at hz; rw [hz, norm_zero] at hu_norm; norm_num at hu_norm
    rw [(pairTerm_eq hs f g x).2 hlt h0]
    rw [hx10, hx11, norm_neg, hu_norm]; simp only [inv_one, one_pow, Complex.ofReal_one, one_mul]
    have hdiv : -(((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (r.val : ℚ_[2]) /
        (-((u : ℤ_[2]) : ℚ_[2])) =
        (((((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) ^ 2 * (r.val : ℤ_[2]) : ℤ_[2]) : ℚ_[2])) := by
      have hmul : ((u : ℤ_[2]) : ℚ_[2]) * (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = 1 :=
        congr_arg Subtype.val (show (u : ℤ_[2]) * ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 from u.val_inv)
      have hne : -((u : ℤ_[2]) : ℚ_[2]) ≠ 0 := neg_ne_zero.mpr (fun h => by simp [h] at hmul)
      rw [div_eq_iff hne]; symm; push_cast
      calc (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) ^ 2 * (r.val : ℚ_[2]) * (-((u : ℤ_[2]) : ℚ_[2]))
        _ = -(((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (r.val : ℚ_[2]) *
            (((u : ℤ_[2]) : ℚ_[2]) * (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])) := by ring
        _ = -(((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (r.val : ℚ_[2]) := by rw [hmul, mul_one]
    have hcong : PadicInt.toZModPow N (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) ^ 2 * (r.val : ℤ_[2])) =
        PadicInt.toZModPow N
          (((((ur ^ 2)⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) * r).val : ℤ_[2]) := by
      have hinv2 : (((ur ^ 2)⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) =
          ((ur⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) ^ 2 := by
        exact congr_arg Units.val (inv_pow ur 2).symm
      rw [hinv2, map_mul, map_pow, toZModPow_val, toZModPow_val]; rfl
    rw [hdiv]
    exact congrArg₂ (fun a b => starRingEnd ℂ a * b)
      (fixed_Kn_inf_congr hf hcong) (fixed_Kn_inf_congr hg hcong)
  simp only [rawPair]
  congr 1
  exact congrArg₂ (· + ·) hL hI

def twoUnit : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)

lemma infMat_diagTwo_10 (y : ℚ_[2]) : (infMat y * diagMat twoUnit).1 1 0 = -2 := by
  simp [infMat, diagMat, borelMatrix, twoUnit]

lemma infMat_diagTwo_11 (y : ℚ_[2]) : (infMat y * diagMat twoUnit).1 1 1 = -(2 : ℚ_[2])⁻¹ * y := by
  simp [infMat, diagMat, borelMatrix, twoUnit]; ring

lemma infMat_diagTwo_11_mul4 (m : ℕ) :
    (infMat (((4 * m : ℕ) : ℚ_[2])) * diagMat twoUnit).1 1 1 = -2 * (m : ℚ_[2]) := by
  rw [infMat_diagTwo_11]; push_cast
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  field_simp [h2]; ring

lemma infMat_diagTwo_11_mul2 (m : ℕ) :
    (infMat (((2 * m : ℕ) : ℚ_[2])) * diagMat twoUnit).1 1 1 = -(m : ℚ_[2]) := by
  rw [infMat_diagTwo_11]; push_cast
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  field_simp [h2]

lemma lowerMat_diagTwo_10 (y : ℚ_[2]) : (lowerMat y * diagMat twoUnit).1 1 0 = 2 * y := by
  simp [lowerMat, diagMat, borelMatrix, twoUnit]; ring

lemma lowerMat_diagTwo_11 (y : ℚ_[2]) : (lowerMat y * diagMat twoUnit).1 1 1 = (2 : ℚ_[2])⁻¹ := by
  simp [lowerMat, diagMat, borelMatrix, twoUnit]

lemma diag_two_I0_sum {s : ℂ} (hs : s.re = 0) (f g : Vs s) (N : ℕ) :
    (∑ y ∈ (Finset.univ : Finset (ZMod (2 ^ (N + 2)))).filter (fun y => y.val % 8 = 0),
      starRingEnd ℂ (f.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) *
        g.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) =
    4 * ∑ r ∈ evenZMod N,
      starRingEnd ℂ (f.1 (infMat (r.val : ℚ_[2]))) * g.1 (infMat (r.val : ℚ_[2])) := by
  refine (Finset.sum_bij
    (fun (y : ZMod (2 ^ (N + 2))) _ => ((y.val / 4 : ℕ) : ZMod (2 ^ N)))
    (fun y hy => by
      have h8 := (Finset.mem_filter.mp hy).2
      have hlt : y.val / 4 < 2 ^ N := by
        have : y.val < 2 ^ N * 4 := lt_of_lt_of_eq y.val_lt (by ring); omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; omega⟩)
    (fun y₁ hy₁ y₂ hy₂ h => by
      have h8₁ := (Finset.mem_filter.mp hy₁).2; have h8₂ := (Finset.mem_filter.mp hy₂).2
      have hlt₁ : y₁.val / 4 < 2 ^ N := by
        have : y₁.val < 2 ^ N * 4 := lt_of_lt_of_eq y₁.val_lt (by ring); omega
      have hlt₂ : y₂.val / 4 < 2 ^ N := by
        have : y₂.val < 2 ^ N * 4 := lt_of_lt_of_eq y₂.val_lt (by ring); omega
      have := congr_arg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at this
      exact ZMod.val_injective (2 ^ (N + 2)) (by omega))
    (fun r hr => by
      have hre := (Finset.mem_filter.mp hr).2
      have hlt : 4 * r.val < 2 ^ (N + 2) := by
        have := r.val_lt; calc _ < 4 * 2 ^ N := by linarith
          _ = 2 ^ (N + 2) := by ring
      refine ⟨((4 * r.val : ℕ) : ZMod (2 ^ (N + 2))),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; omega⟩, ?_⟩
      rw [ZMod.val_natCast_of_lt hlt, show 4 * r.val / 4 = r.val by omega, ZMod.natCast_zmod_val])
    (fun y hy => by
      have h8 := (Finset.mem_filter.mp hy).2
      set q := y.val / 4
      have hqy : y.val = 4 * q := by omega
      have hqe : q % 2 = 0 := by omega
      have hqlt : q < 2 ^ N := by
        have : y.val < 2 ^ N * 4 := lt_of_lt_of_eq y.val_lt (by ring); omega
      set x := infMat (y.val : ℚ_[2]) * diagMat twoUnit
      have hx10 : x.1 1 0 = -2 := infMat_diagTwo_10 _
      have hx11 : x.1 1 1 = -2 * (q : ℚ_[2]) := by
        show (infMat (y.val : ℚ_[2]) * diagMat twoUnit).1 1 1 = _
        rw [hqy]; exact infMat_diagTwo_11_mul4 q
      have hlt : ‖x.1 1 1‖ < ‖x.1 1 0‖ := by
        rw [hx11, hx10, norm_mul, norm_neg, norm_two_qp]
        exact mul_lt_of_lt_one_right (by norm_num) (even_nat_norm_lt_one hqe)
      have h0 : x.1 1 0 ≠ 0 := by rw [hx10]; norm_num
      have hpt := (pairTerm_eq hs f g x).2 hlt h0
      have hc4 : ((((2 : ℝ)⁻¹)⁻¹ ^ 2 : ℝ) : ℂ) = 4 := by norm_num
      rw [hx10, norm_neg, norm_two_qp, hc4] at hpt
      refine hpt.trans (congrArg (4 * ·) ?_)
      have hdiv : x.1 1 1 / (-2 : ℚ_[2]) = (q : ℚ_[2]) := by
        rw [hx11]; exact mul_div_cancel_left₀ _ (by norm_num)
      have hval : (((q : ℕ) : ZMod (2 ^ N))).val = q := ZMod.val_natCast_of_lt hqlt
      rw [hdiv, hval]))
    |>.trans (Finset.mul_sum _ _ _).symm

lemma diag_two_I2_term {s : ℂ} (hs : s.re = 0) (f g : Vs s) (N : ℕ)
    (hf : ∀ k ∈ Kn N, ∀ x : G2, f.1 (x * k) = f.1 x)
    (hg : ∀ k ∈ Kn N, ∀ x : G2, g.1 (x * k) = g.1 x)
    (y : ZMod (2 ^ (N + 2))) (h4 : y.val % 4 = 2) :
    starRingEnd ℂ (f.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) *
        g.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit) =
      if h : (((y.val / 2 : ℕ) : ZMod (2 ^ (N + 1)))).val % 2 = 1 then
        let u := (zmod_odd_isUnit ((y.val / 2 : ℕ) : ZMod (2 ^ (N + 1))) h).unit
        let v := ((u⁻¹ : (ZMod (2 ^ (N + 1)))ˣ) : ZMod (2 ^ (N + 1))).val
        starRingEnd ℂ (f.1 (lowerMat ((2 * v : ℕ) : ℚ_[2]))) *
          g.1 (lowerMat ((2 * v : ℕ) : ℚ_[2]))
      else 0 := by
  set m := y.val / 2
  have hmy : y.val = 2 * m := by omega
  have hmo : m % 2 = 1 := by omega
  have hmlt : m < 2 ^ (N + 1) := by
    have : y.val < 2 ^ (N + 1) * 2 := lt_of_lt_of_eq y.val_lt (by ring); omega
  set ur : ZMod (2 ^ (N + 1)) := (m : ZMod (2 ^ (N + 1)))
  have huro : ur.val % 2 = 1 := by rw [ZMod.val_natCast_of_lt hmlt]; exact hmo
  rw [dif_pos huro]
  have hm_norm : ‖(m : ℚ_[2])‖ = 1 := zp_odd_nat_isUnit hmo
  set x := infMat (y.val : ℚ_[2]) * diagMat twoUnit
  have hx10 : x.1 1 0 = -2 := infMat_diagTwo_10 _
  have hx11 : x.1 1 1 = -(m : ℚ_[2]) := by
    show (infMat (y.val : ℚ_[2]) * diagMat twoUnit).1 1 1 = _
    rw [hmy]; exact infMat_diagTwo_11_mul2 m
  have hx11_norm : ‖x.1 1 1‖ = 1 := by rw [hx11, norm_neg, hm_norm]
  have hle : ‖x.1 1 0‖ ≤ ‖x.1 1 1‖ := by
    rw [hx10, norm_neg, norm_two_qp, hx11_norm]; norm_num
  have h1 : x.1 1 1 ≠ 0 := by intro hz; simp [hz] at hx11_norm
  have hpt := (pairTerm_eq hs f g x).1 hle h1
  have hc1 : (((1⁻¹ ^ 2 : ℝ) : ℂ)) = 1 := by norm_num
  rw [hx11_norm, hc1, one_mul] at hpt
  refine hpt.trans ?_
  let w := (zmod_odd_isUnit ur huro).unit
  obtain ⟨z, hz, hmod⟩ := zp_inv_toZModPow (n := N + 1) (x := (m : ℤ_[2])) hm_norm w
    (toZModPow_natCast (N + 1) m)
  have hdiv : x.1 1 0 / x.1 1 1 = ((2 * z : ℤ_[2]) : ℚ_[2]) := by
    have hz' : (z : ℚ_[2]) = (m : ℚ_[2])⁻¹ := by simpa using hz
    change x.1 1 0 / x.1 1 1 = 2 * (z : ℚ_[2])
    rw [hx10, hx11, neg_div_neg_eq, div_eq_mul_inv, hz']
  have hcong1 : PadicInt.toZModPow (N + 1) (2 * z) =
      PadicInt.toZModPow (N + 1)
        ((2 * ((w⁻¹ : (ZMod (2 ^ (N + 1)))ˣ) : ZMod (2 ^ (N + 1))).val : ℕ) : ℤ_[2]) := by
    rw [map_mul, hmod, toZModPow_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
      map_ofNat, Nat.cast_ofNat]
  have hf1' := fun k (hk : k ∈ Kn (N + 1)) => hf k (Kn_anti (by omega) hk)
  have hg1' := fun k (hk : k ∈ Kn (N + 1)) => hg k (Kn_anti (by omega) hk)
  rw [hdiv]
  exact congrArg₂ (fun a b => starRingEnd ℂ a * b)
    (fixed_Kn_lower_congr hf1' hcong1) (fixed_Kn_lower_congr hg1' hcong1)

lemma diag_two_I4_term {s : ℂ} (hs : s.re = 0) (f g : Vs s) (N : ℕ)
    (hf : ∀ k ∈ Kn N, ∀ x : G2, f.1 (x * k) = f.1 x)
    (hg : ∀ k ∈ Kn N, ∀ x : G2, g.1 (x * k) = g.1 x)
    (y : ZMod (2 ^ (N + 2))) (h8 : y.val % 8 = 4) :
    starRingEnd ℂ (f.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) *
        g.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit) =
      4 * (if h : (((y.val / 4 : ℕ) : ZMod (2 ^ N))).val % 2 = 1 then
        let u := (zmod_odd_isUnit ((y.val / 4 : ℕ) : ZMod (2 ^ N)) h).unit
        let v := ((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)).val
        starRingEnd ℂ (f.1 (lowerMat (v : ℚ_[2]))) * g.1 (lowerMat (v : ℚ_[2]))
      else 0) := by
  let ur : ZMod (2 ^ N) := ((y.val / 4 : ℕ) : ZMod (2 ^ N))
  set m := y.val / 4
  have hmy : y.val = 4 * m := by omega
  have hmo : m % 2 = 1 := by omega
  have hmlt : m < 2 ^ N := by
    have : y.val < 2 ^ N * 4 := lt_of_lt_of_eq y.val_lt (by ring)
    omega
  have huro : ur.val % 2 = 1 := by rw [ZMod.val_natCast_of_lt hmlt]; exact hmo
  rw [dif_pos huro]
  have hm_norm : ‖(m : ℚ_[2])‖ = 1 := zp_odd_nat_isUnit hmo
  set x := infMat (y.val : ℚ_[2]) * diagMat twoUnit
  have hx10 : x.1 1 0 = -2 := infMat_diagTwo_10 _
  have hx11 : x.1 1 1 = -2 * (m : ℚ_[2]) := by
    show (infMat (y.val : ℚ_[2]) * diagMat twoUnit).1 1 1 = _
    rw [hmy]; exact infMat_diagTwo_11_mul4 m
  have hx11_norm : ‖x.1 1 1‖ = (2 : ℝ)⁻¹ := by
    rw [hx11, norm_mul, norm_neg, norm_two_qp, hm_norm, mul_one]
  have hle : ‖x.1 1 0‖ ≤ ‖x.1 1 1‖ := by rw [hx10, norm_neg, norm_two_qp, hx11_norm]
  have h1 : x.1 1 1 ≠ 0 := by intro hz; simp [hz] at hx11_norm
  have hpt := (pairTerm_eq hs f g x).1 hle h1
  have hc4 : ((((2 : ℝ)⁻¹)⁻¹ ^ 2 : ℝ) : ℂ) = 4 := by norm_num
  rw [hx11_norm, hc4] at hpt
  refine hpt.trans (congrArg (4 * ·) ?_)
  let w := (zmod_odd_isUnit ur huro).unit
  obtain ⟨z, hz, hmod⟩ := zp_inv_toZModPow (n := N) (x := (m : ℤ_[2])) hm_norm w
    (toZModPow_natCast N m)
  have hdiv : x.1 1 0 / x.1 1 1 = (z : ℚ_[2]) := by
    have hz' : (z : ℚ_[2]) = (m : ℚ_[2])⁻¹ := by simpa using hz
    rw [hx10, hx11, div_mul_eq_div_div, div_self (by norm_num : (-2 : ℚ_[2]) ≠ 0), one_div, hz']
  have hcong : PadicInt.toZModPow N z =
      PadicInt.toZModPow N (((w⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)).val : ℤ_[2]) := by
    rw [hmod, toZModPow_val]
  rw [hdiv]
  exact congrArg₂ (fun a b => starRingEnd ℂ a * b)
    (fixed_Kn_lower_congr hf hcong) (fixed_Kn_lower_congr hg hcong)

lemma diag_two_I4_sum {s : ℂ} (hs : s.re = 0) (f g : Vs s) (N : ℕ) (hN : 1 ≤ N)
    (hf : ∀ k ∈ Kn N, ∀ x : G2, f.1 (x * k) = f.1 x)
    (hg : ∀ k ∈ Kn N, ∀ x : G2, g.1 (x * k) = g.1 x) :
    (∑ y ∈ (Finset.univ : Finset (ZMod (2 ^ (N + 2)))).filter (fun y => y.val % 8 = 4),
      starRingEnd ℂ (f.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) *
        g.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) =
    4 * ∑ u ∈ oddZMod N,
      starRingEnd ℂ (f.1 (lowerMat (u.val : ℚ_[2]))) * g.1 (lowerMat (u.val : ℚ_[2])) := by
  let A : ℕ → ℂ := fun m => starRingEnd ℂ (f.1 (lowerMat (m : ℚ_[2]))) * g.1 (lowerMat (m : ℚ_[2]))
  have hinv : (∑ u ∈ oddZMod N,
      (if h : u.val % 2 = 1 then
        let w := (zmod_odd_isUnit u h).unit
        A ((w⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)).val else 0)) =
      ∑ u ∈ oddZMod N, A u.val := by
    let invF : (u : ZMod (2 ^ N)) → u ∈ oddZMod N → ZMod (2 ^ N) := fun u hu =>
      (((zmod_odd_isUnit u (Finset.mem_filter.mp hu).2).unit⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))
    have hmem : ∀ u hu, invF u hu ∈ oddZMod N := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, zmod_unit_odd hN _⟩
    have hinv2 : ∀ u hu, invF (invF u hu) (hmem u hu) = u := fun u hu => by
      let w := (zmod_odd_isUnit u (Finset.mem_filter.mp hu).2).unit
      let v := (zmod_odd_isUnit (invF u hu) (Finset.mem_filter.mp (hmem u hu)).2).unit
      have hvw : v = w⁻¹ := Units.ext rfl
      change ((v⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) = (w : ZMod (2 ^ N))
      rw [hvw, inv_inv]
    refine Finset.sum_bij invF hmem
      (fun a ha b hb h => by
        have hc : ∀ x y hx hy, x = y → invF x hx = invF y hy := by rintro x _ _ _ rfl; rfl
        exact (hinv2 a ha).symm.trans ((hc _ _ (hmem a ha) (hmem b hb) h).trans (hinv2 b hb)))
      (fun u hu => ⟨invF u hu, hmem u hu, hinv2 u hu⟩)
      (fun u hu => dif_pos (Finset.mem_filter.mp hu).2)
  change _ = 4 * ∑ u ∈ oddZMod N, A u.val
  rw [← hinv, Finset.mul_sum]
  refine Finset.sum_bij (fun (y : ZMod (2 ^ (N + 2))) _ => ((y.val / 4 : ℕ) : ZMod (2 ^ N)))
    (fun y hy => by
      have h8 := (Finset.mem_filter.mp hy).2
      have hlt : y.val / 4 < 2 ^ N := by
        have : y.val < 2 ^ N * 4 := lt_of_lt_of_eq y.val_lt (by ring); omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; omega⟩)
    (fun y₁ hy₁ y₂ hy₂ h => by
      have h8₁ := (Finset.mem_filter.mp hy₁).2; have h8₂ := (Finset.mem_filter.mp hy₂).2
      have hlt₁ : y₁.val / 4 < 2 ^ N := by
        have : y₁.val < 2 ^ N * 4 := lt_of_lt_of_eq y₁.val_lt (by ring); omega
      have hlt₂ : y₂.val / 4 < 2 ^ N := by
        have : y₂.val < 2 ^ N * 4 := lt_of_lt_of_eq y₂.val_lt (by ring); omega
      have := congr_arg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at this
      exact ZMod.val_injective (2 ^ (N + 2)) (by omega))
    (fun u hu => by
      have huo := (Finset.mem_filter.mp hu).2
      have hlt : 4 * u.val < 2 ^ (N + 2) := by
        have := u.val_lt; calc _ < 4 * 2 ^ N := by linarith
          _ = 2 ^ (N + 2) := by ring
      refine ⟨((4 * u.val : ℕ) : ZMod (2 ^ (N + 2))),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; omega⟩, ?_⟩
      rw [ZMod.val_natCast_of_lt hlt, show 4 * u.val / 4 = u.val by omega, ZMod.natCast_zmod_val])
    (fun y hy => diag_two_I4_term hs f g N hf hg y (Finset.mem_filter.mp hy).2)

lemma diag_two_I2_sum {s : ℂ} (hs : s.re = 0) (f g : Vs s) (N : ℕ)
    (hf : ∀ k ∈ Kn N, ∀ x : G2, f.1 (x * k) = f.1 x)
    (hg : ∀ k ∈ Kn N, ∀ x : G2, g.1 (x * k) = g.1 x) :
    (∑ y ∈ (Finset.univ : Finset (ZMod (2 ^ (N + 2)))).filter (fun y => y.val % 4 = 2),
      starRingEnd ℂ (f.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) *
        g.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) =
    ∑ u ∈ (Finset.univ : Finset (ZMod (2 ^ (N + 2)))).filter (fun z => z.val % 4 = 2),
      starRingEnd ℂ (f.1 (lowerMat (u.val : ℚ_[2]))) * g.1 (lowerMat (u.val : ℚ_[2])) := by
  let A : ℕ → ℂ := fun m => starRingEnd ℂ (f.1 (lowerMat (m : ℚ_[2]))) * g.1 (lowerMat (m : ℚ_[2]))
  have hinv : (∑ u ∈ oddZMod (N + 1),
      (if h : u.val % 2 = 1 then
        let w := (zmod_odd_isUnit u h).unit
        A (2 * ((w⁻¹ : (ZMod (2 ^ (N + 1)))ˣ) : ZMod (2 ^ (N + 1))).val) else 0)) =
      ∑ u ∈ oddZMod (N + 1), A (2 * u.val) := by
    let invF : (u : ZMod (2 ^ (N + 1))) → u ∈ oddZMod (N + 1) → ZMod (2 ^ (N + 1)) := fun u hu =>
      (((zmod_odd_isUnit u (Finset.mem_filter.mp hu).2).unit⁻¹ :
        (ZMod (2 ^ (N + 1)))ˣ) : ZMod (2 ^ (N + 1)))
    have hmem : ∀ u hu, invF u hu ∈ oddZMod (N + 1) := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, zmod_unit_odd (by omega) _⟩
    have hinv2 : ∀ u hu, invF (invF u hu) (hmem u hu) = u := fun u hu => by
      let w := (zmod_odd_isUnit u (Finset.mem_filter.mp hu).2).unit
      let v := (zmod_odd_isUnit (invF u hu) (Finset.mem_filter.mp (hmem u hu)).2).unit
      have hvw : v = w⁻¹ := Units.ext rfl
      change ((v⁻¹ : (ZMod (2 ^ (N + 1)))ˣ) : ZMod (2 ^ (N + 1))) = (w : ZMod (2 ^ (N + 1)))
      rw [hvw, inv_inv]
    refine Finset.sum_bij invF hmem
      (fun a ha b hb h => by
        have hc : ∀ x y hx hy, x = y → invF x hx = invF y hy := by rintro x _ _ _ rfl; rfl
        exact (hinv2 a ha).symm.trans ((hc _ _ (hmem a ha) (hmem b hb) h).trans (hinv2 b hb)))
      (fun u hu => ⟨invF u hu, hmem u hu, hinv2 u hu⟩)
      (fun u hu => dif_pos (Finset.mem_filter.mp hu).2)
  have h1 : (∑ y ∈ (Finset.univ : Finset (ZMod (2 ^ (N + 2)))).filter (fun y => y.val % 4 = 2),
      starRingEnd ℂ (f.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) *
        g.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) =
      ∑ u ∈ oddZMod (N + 1), A (2 * u.val) := by
    rw [← hinv]
    refine Finset.sum_bij (fun (y : ZMod (2 ^ (N + 2))) _ => ((y.val / 2 : ℕ) : ZMod (2 ^ (N + 1))))
      (fun y hy => by
        have h4 := (Finset.mem_filter.mp hy).2
        have hlt : y.val / 2 < 2 ^ (N + 1) := by
          have : y.val < 2 ^ (N + 1) * 2 := lt_of_lt_of_eq y.val_lt (by ring); omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; omega⟩)
      (fun y₁ hy₁ y₂ hy₂ h => by
        have h4₁ := (Finset.mem_filter.mp hy₁).2; have h4₂ := (Finset.mem_filter.mp hy₂).2
        have hlt₁ : y₁.val / 2 < 2 ^ (N + 1) := by
          have : y₁.val < 2 ^ (N + 1) * 2 := lt_of_lt_of_eq y₁.val_lt (by ring); omega
        have hlt₂ : y₂.val / 2 < 2 ^ (N + 1) := by
          have : y₂.val < 2 ^ (N + 1) * 2 := lt_of_lt_of_eq y₂.val_lt (by ring); omega
        have := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at this
        exact ZMod.val_injective (2 ^ (N + 2)) (by omega))
      (fun u hu => by
        have huo := (Finset.mem_filter.mp hu).2
        have hlt : 2 * u.val < 2 ^ (N + 2) := by
          have := u.val_lt; calc _ < 2 * 2 ^ (N + 1) := by linarith
            _ = 2 ^ (N + 2) := by ring
        refine ⟨((2 * u.val : ℕ) : ZMod (2 ^ (N + 2))),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; omega⟩, ?_⟩
        rw [ZMod.val_natCast_of_lt hlt, show 2 * u.val / 2 = u.val by omega, ZMod.natCast_zmod_val])
      (fun y hy => diag_two_I2_term hs f g N hf hg y (Finset.mem_filter.mp hy).2)
  refine h1.trans (Finset.sum_bij
    (fun (u : ZMod (2 ^ (N + 1))) _ => ((2 * u.val : ℕ) : ZMod (2 ^ (N + 2))))
    (fun u hu => by
      have huo := (Finset.mem_filter.mp hu).2
      have hlt : 2 * u.val < 2 ^ (N + 2) := by
        have := u.val_lt; calc _ < 2 * 2 ^ (N + 1) := by linarith
          _ = 2 ^ (N + 2) := by ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; omega⟩)
    (fun u₁ _ u₂ _ h => by
      have hlt₁ : 2 * u₁.val < 2 ^ (N + 2) := by
        have := u₁.val_lt; calc _ < 2 * 2 ^ (N + 1) := by linarith
          _ = 2 ^ (N + 2) := by ring
      have hlt₂ : 2 * u₂.val < 2 ^ (N + 2) := by
        have := u₂.val_lt; calc _ < 2 * 2 ^ (N + 1) := by linarith
          _ = 2 ^ (N + 2) := by ring
      have := congr_arg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at this
      exact ZMod.val_injective (2 ^ (N + 1)) (by omega))
    (fun z hz => by
      have h4 := (Finset.mem_filter.mp hz).2
      have hlt : z.val / 2 < 2 ^ (N + 1) := by
        have : z.val < 2 ^ (N + 1) * 2 := lt_of_lt_of_eq z.val_lt (by ring); omega
      refine ⟨((z.val / 2 : ℕ) : ZMod (2 ^ (N + 1))),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; omega⟩, ?_⟩
      rw [ZMod.val_natCast_of_lt hlt, show 2 * (z.val / 2) = z.val by omega, ZMod.natCast_zmod_val])
    (fun u _ => by
      have hlt : 2 * u.val < 2 ^ (N + 2) := by
        have := u.val_lt; calc _ < 2 * 2 ^ (N + 1) := by linarith
          _ = 2 ^ (N + 2) := by ring
      show A (2 * u.val) = A (((2 * u.val : ℕ) : ZMod (2 ^ (N + 2))).val)
      rw [ZMod.val_natCast_of_lt hlt]))

lemma sesqForm_diag_two {s : ℂ} (hs : s.re = 0) (f g : Vs s) :
    sesqForm s (πs s (diagMat twoUnit) f) (πs s (diagMat twoUnit) g) = sesqForm s f g := by
  let N₀ := max (max (levelOf f) (levelOf g))
    (max (levelOf (πs s (diagMat twoUnit) f)) (levelOf (πs s (diagMat twoUnit) g)))
  have hN₀ : 1 ≤ N₀ := le_trans (levelOf_pos f) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hsp₀ : ∀ (w : Vs s), levelOf w ≤ N₀ → ∀ k ∈ Kn N₀, ∀ x, w.1 (x * k) = w.1 x :=
    fun w hw k hk => levelOf_spec w k (Kn_anti hw hk)
  change pairVal _ _ = pairVal f g
  rw [pairVal_eq _ _ (by omega : 1 ≤ N₀ + 2)
        (fun k hk => hsp₀ _ (by omega) k (Kn_anti (by omega) hk))
        (fun k hk => hsp₀ _ (by omega) k (Kn_anti (by omega) hk)),
      pairVal_eq f g (by omega : 1 ≤ N₀ + 2)
        (fun k hk => hsp₀ f (by omega) k (Kn_anti (by omega) hk))
        (fun k hk => hsp₀ g (by omega) k (Kn_anti (by omega) hk))]
  suffices ∀ (N : ℕ), 1 ≤ N →
      (∀ k ∈ Kn N, ∀ x, f.1 (x * k) = f.1 x) →
      (∀ k ∈ Kn N, ∀ x, g.1 (x * k) = g.1 x) →
      rawPair (N + 2) (πs s (diagMat twoUnit) f) (πs s (diagMat twoUnit) g) =
        rawPair (N + 2) f g from
    this N₀ hN₀ (hsp₀ f (by omega)) (hsp₀ g (by omega))
  clear hsp₀ hN₀ N₀
  intro N hN hf hg
  let A : ℕ → ℂ := fun m =>
    starRingEnd ℂ (f.1 (lowerMat (m : ℚ_[2]))) * g.1 (lowerMat (m : ℚ_[2]))
  let B : ℕ → ℂ := fun m =>
    starRingEnd ℂ (f.1 (infMat (m : ℚ_[2]))) * g.1 (infMat (m : ℚ_[2]))
  have hA_per : ∀ m₁ m₂ : ℕ, m₁ % 2 ^ N = m₂ % 2 ^ N → A m₁ = A m₂ := by
    intro m₁ m₂ hm
    have hcong : PadicInt.toZModPow N (m₁ : ℤ_[2]) = PadicInt.toZModPow N (m₂ : ℤ_[2]) := by
      rw [toZModPow_natCast, toZModPow_natCast, ZMod.natCast_eq_natCast_iff]
      exact hm
    exact congrArg₂ (fun a b => starRingEnd ℂ a * b)
      (fixed_Kn_lower_congr hf hcong) (fixed_Kn_lower_congr hg hcong)
  have hB_per : ∀ m₁ m₂ : ℕ, m₁ % 2 ^ N = m₂ % 2 ^ N → B m₁ = B m₂ := by
    intro m₁ m₂ hm
    have hcong : PadicInt.toZModPow N (m₁ : ℤ_[2]) = PadicInt.toZModPow N (m₂ : ℤ_[2]) := by
      rw [toZModPow_natCast, toZModPow_natCast, ZMod.natCast_eq_natCast_iff]
      exact hm
    exact congrArg₂ (fun a b => starRingEnd ℂ a * b)
      (fixed_Kn_inf_congr hf hcong) (fixed_Kn_inf_congr hg hcong)
  -- Part 1: lowerMat sum on ZMod(2^(N+2)) equals sum of A over multiples of 4 in ZMod(2^(N+2)).
  have hL : (∑ r : ZMod (2 ^ (N + 2)),
      starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]) * diagMat twoUnit)) *
        g.1 (lowerMat (r.val : ℚ_[2]) * diagMat twoUnit)) =
      ∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ (N + 2)) => z.val % 4 = 0), A z.val := by
    have hterm : ∀ r : ZMod (2 ^ (N + 2)),
        starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]) * diagMat twoUnit)) *
          g.1 (lowerMat (r.val : ℚ_[2]) * diagMat twoUnit) = (4 : ℂ)⁻¹ * A (4 * r.val) := by
      intro r
      set x := lowerMat (r.val : ℚ_[2]) * diagMat twoUnit
      have hx10 : x.1 1 0 = 2 * (r.val : ℚ_[2]) := by
        simp [x, lowerMat, diagMat, borelMatrix, twoUnit]; ring
      have hx11 : x.1 1 1 = (2 : ℚ_[2])⁻¹ := by
        simp [x, lowerMat, diagMat, borelMatrix, twoUnit]
      have hx11_norm : ‖x.1 1 1‖ = 2 := by rw [hx11, norm_inv, norm_two_qp]; norm_num
      have hle : ‖x.1 1 0‖ ≤ ‖x.1 1 1‖ := by
        rw [hx10, hx11_norm, norm_mul, norm_two_qp]
        have := qp_norm_natCast_le_one r.val
        linarith
      have h1 : x.1 1 1 ≠ 0 := by rw [hx11]; norm_num
      rw [(pairTerm_eq hs f g x).1 hle h1, hx11_norm]
      have hdiv : (2 : ℚ_[2]) * (r.val : ℚ_[2]) / (2 : ℚ_[2])⁻¹ = ((4 * r.val : ℕ) : ℚ_[2]) := by
        push_cast; field_simp; ring
      have hc4 : (((2⁻¹ ^ 2 : ℝ) : ℂ)) = (4 : ℂ)⁻¹ := by norm_num
      rw [hx10, hx11, hdiv, hc4]
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
    have h2 : (∑ r : ZMod (2 ^ (N + 2)), A (4 * r.val)) =
        4 * ∑ r : ZMod (2 ^ N), A (4 * r.val) := by
      have hstep1 : (∑ r : ZMod (2 ^ (N + 2)), A (4 * r.val)) =
          2 * ∑ r : ZMod (2 ^ (N + 1)), A (4 * r.val) :=
        sum_zmod_succ_eq (fun k => A (4 * k)) fun k _ => hA_per _ _ (by
          have : 4 * (k + 2 ^ (N + 1)) = 4 * k + 2 ^ N * 8 := by ring
          rw [this, Nat.add_mul_mod_self_left])
      have hstep2 : (∑ r : ZMod (2 ^ (N + 1)), A (4 * r.val)) =
          2 * ∑ r : ZMod (2 ^ N), A (4 * r.val) :=
        sum_zmod_succ_eq (fun k => A (4 * k)) fun k _ => hA_per _ _ (by
          have : 4 * (k + 2 ^ N) = 4 * k + 2 ^ N * 4 := by ring
          rw [this, Nat.add_mul_mod_self_left])
      rw [hstep1, hstep2]; ring
    rw [h2, inv_mul_cancel_left₀ (by norm_num)]
    refine Finset.sum_bij (fun (r : ZMod (2 ^ N)) _ => ((4 * r.val : ℕ) : ZMod (2 ^ (N + 2))))
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hlt : 4 * r.val < 2 ^ (N + 2) := by have := r.val_lt; calc _ < 4 * 2 ^ N := by linarith
            _ = 2 ^ (N + 2) := by ring
        rw [ZMod.val_natCast_of_lt hlt]; omega⟩)
      (fun r₁ _ r₂ _ h => by
        have hlt₁ : 4 * r₁.val < 2 ^ (N + 2) := by have := r₁.val_lt; calc _ < 4 * 2 ^ N := by linarith
            _ = 2 ^ (N + 2) := by ring
        have hlt₂ : 4 * r₂.val < 2 ^ (N + 2) := by have := r₂.val_lt; calc _ < 4 * 2 ^ N := by linarith
            _ = 2 ^ (N + 2) := by ring
        have := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at this
        exact ZMod.val_injective (2 ^ N) (by omega))
      (fun z hz => by
        have h4 : z.val % 4 = 0 := (Finset.mem_filter.mp hz).2
        have hklt : z.val / 4 < 2 ^ N := by have : z.val < 2 ^ N * 4 := lt_of_lt_of_eq z.val_lt (by ring); omega
        refine ⟨((z.val / 4 : ℕ) : ZMod (2 ^ N)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hklt, show 4 * (z.val / 4) = z.val by omega,
          ZMod.natCast_zmod_val])
      (fun r _ => by
        have hlt : 4 * r.val < 2 ^ (N + 2) := by have := r.val_lt; calc _ < 4 * 2 ^ N := by linarith
            _ = 2 ^ (N + 2) := by ring
        rw [ZMod.val_natCast_of_lt hlt])
  -- Partition evenZMod (N+2) into %8=0, %8=4, and %4=2.
  let E8_0 := Finset.univ.filter fun y : ZMod (2 ^ (N + 2)) => y.val % 8 = 0
  let E8_4 := Finset.univ.filter fun y : ZMod (2 ^ (N + 2)) => y.val % 8 = 4
  let E4_2 := Finset.univ.filter fun y : ZMod (2 ^ (N + 2)) => y.val % 4 = 2
  have hev_part : evenZMod (N + 2) = (E8_0 ∪ E8_4) ∪ E4_2 := by
    ext y; simp only [evenZMod, E8_0, E8_4, E4_2, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]; omega
  have hd1 : Disjoint E8_0 E8_4 := by
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [E8_0, E8_4, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (E8_0 ∪ E8_4) E4_2 := by
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [E8_0, E8_4, E4_2, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  let IT : ZMod (2 ^ (N + 2)) → ℂ := fun y =>
    starRingEnd ℂ (f.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)) *
      g.1 (infMat (y.val : ℚ_[2]) * diagMat twoUnit)
  -- Subcase 2a: y.val % 8 = 0 gives the full infMat sum!
  have hI0 : (∑ y ∈ E8_0, IT y) = ∑ r ∈ evenZMod (N + 2), B r.val := by
    have he1 : (∑ r ∈ evenZMod (N + 1), B r.val) = 2 * ∑ r ∈ evenZMod N, B r.val := by
      have : (2 ^ N) % 2 = 0 := by obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩; rw [pow_succ]; omega
      simp only [evenZMod, Finset.sum_filter]
      refine sum_zmod_succ_eq (fun k => if k % 2 = 0 then B k else 0) fun k _ => ?_
      rw [show (k + 2 ^ N) % 2 = k % 2 by omega]
      split_ifs; exact hB_per _ _ (Nat.add_mod_right k (2 ^ N)); rfl
    have he2 : (∑ r ∈ evenZMod (N + 2), B r.val) = 2 * ∑ r ∈ evenZMod (N + 1), B r.val := by
      have : (2 ^ (N + 1)) % 2 = 0 := by rw [pow_succ]; omega
      simp only [evenZMod, Finset.sum_filter]
      refine sum_zmod_succ_eq (fun k => if k % 2 = 0 then B k else 0) fun k _ => ?_
      rw [show (k + 2 ^ (N + 1)) % 2 = k % 2 by omega]
      split_ifs
      · exact hB_per _ _ (by rw [show 2 ^ (N + 1) = 2 ^ N * 2 by ring, Nat.add_mul_mod_self_left])
      · rfl
    have h0 : (∑ y ∈ E8_0, IT y) = 4 * ∑ r ∈ evenZMod N, B r.val := diag_two_I0_sum hs f g N
    rw [h0, he2, he1]; ring
  clear hB_per
  -- Subcase 2b: y.val % 8 = 4 gives the sum of A over oddZMod (N+2).
  have hI4 : (∑ y ∈ E8_4, IT y) = ∑ z ∈ oddZMod (N + 2), A z.val := by
    have hbij : (∑ y ∈ E8_4, IT y) = 4 * ∑ u ∈ oddZMod N, A u.val := diag_two_I4_sum hs f g N hN hf hg
    have hexp1 : (∑ z ∈ oddZMod (N + 1), A z.val) = 2 * ∑ z ∈ oddZMod N, A z.val := by
      have h2N : (2 ^ N) % 2 = 0 := by
        obtain ⟨j, hj⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩; rw [hj, pow_succ]; omega
      simp only [oddZMod, Finset.sum_filter]
      refine sum_zmod_succ_eq (fun k => if k % 2 = 1 then A k else 0) fun k _ => ?_
      rw [show (k + 2 ^ N) % 2 = k % 2 by omega]
      split_ifs; exact hA_per _ _ (Nat.add_mod_right k (2 ^ N)); rfl
    have hexp2 : (∑ z ∈ oddZMod (N + 2), A z.val) = 2 * ∑ z ∈ oddZMod (N + 1), A z.val := by
      have h2N : (2 ^ (N + 1)) % 2 = 0 := by rw [pow_succ]; omega
      simp only [oddZMod, Finset.sum_filter]
      refine sum_zmod_succ_eq (fun k => if k % 2 = 1 then A k else 0) fun k _ => ?_
      rw [show (k + 2 ^ (N + 1)) % 2 = k % 2 by omega]
      split_ifs; exact hA_per _ _ (by rw [pow_succ, Nat.add_mul_mod_self_left]); rfl
    rw [hbij, hexp2, hexp1]; ring
  -- Subcase 2c: y.val % 4 = 2 gives the sum of A over E4_2!
  have hI2 : (∑ y ∈ E4_2, IT y) = ∑ z ∈ E4_2, A z.val := diag_two_I2_sum hs f g N hf hg
  clear hA_per
  -- Reassemble ZMod(2^(N+2)) = {%4=0} ⊔ E4_2 ⊔ oddZMod(N+2)!
  let E4_0 := Finset.univ.filter fun z : ZMod (2 ^ (N + 2)) => z.val % 4 = 0
  have huniv : (Finset.univ : Finset (ZMod (2 ^ (N + 2)))) = (E4_0 ∪ E4_2) ∪ oddZMod (N + 2) := by
    ext z; simp only [E4_0, E4_2, oddZMod, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hk : z.val % 4 = 0 ∨ z.val % 4 = 2 ∨ z.val % 2 = 1 := by omega
    tauto
  have hdu1 : Disjoint E4_0 E4_2 := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [E4_0, E4_2, Finset.mem_filter] at h1 h2; omega
  have hdu2 : Disjoint (E4_0 ∪ E4_2) (oddZMod (N + 2)) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [E4_0, E4_2, oddZMod, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  simp only [rawPair]
  congr 1
  change (∑ r : ZMod (2 ^ (N + 2)),
      starRingEnd ℂ (f.1 (lowerMat (r.val : ℚ_[2]) * diagMat twoUnit)) *
        g.1 (lowerMat (r.val : ℚ_[2]) * diagMat twoUnit)) +
    (∑ y ∈ evenZMod (N + 2), IT y) =
    (∑ z : ZMod (2 ^ (N + 2)), A z.val) + ∑ r ∈ evenZMod (N + 2), B r.val
  rw [hL, hev_part, Finset.sum_union hd2, Finset.sum_union hd1, hI0, hI4, hI2]
  conv_rhs => rw [huniv, Finset.sum_union hdu2, Finset.sum_union hdu1]
  change (∑ z ∈ E4_0, A z.val) +
      (((∑ r ∈ evenZMod (N + 2), B r.val) + ∑ z ∈ oddZMod (N + 2), A z.val) +
        ∑ z ∈ E4_2, A z.val) = _
  rw [← hev_part]; ring

lemma unitarizable_of_re_zero {s : ℂ} (hs : s.re = 0) : IsUnitarizableRep (πs s) := by
  refine ⟨sesqForm s, sesqForm_conj s, sesqForm_pos_def s, ?_⟩
  let S : Subgroup G2 :=
    { carrier := {h : G2 | ∀ f g : Vs s, sesqForm s (πs s h f) (πs s h g) = sesqForm s f g}
      one_mem' := fun f g => by simp
      mul_mem' := fun {a b} ha hb f g => by
        rw [map_mul]; change sesqForm s (πs s a (πs s b f)) (πs s a (πs s b g)) = _; rw [ha, hb]
      inv_mem' := fun {a} ha f g => by
        have := ha (πs s a⁻¹ f) (πs s a⁻¹ g)
        have hmul : ∀ u, πs s a (πs s a⁻¹ u) = u := fun u => by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [hmul, hmul] at this; exact this.symm }
  have hw : weylMat ∈ S := sesqForm_weyl hs
  have ht2 : diagMat twoUnit ∈ S := sesqForm_diag_two hs
  have hlower_zp : ∀ c : ℤ_[2], lowerMat c ∈ S := sesqForm_lower_zp hs
  have hlower_all : ∀ x : ℚ_[2], lowerMat x ∈ S := by
    intro x
    have step : ∀ k : ℕ, ∀ y : ℚ_[2], ‖y‖ ≤ (4 : ℝ) ^ k → lowerMat y ∈ S := by
      intro k
      induction k with
      | zero => intro y hy; exact hlower_zp ⟨y, by simpa using hy⟩
      | succ k ih =>
        intro y hy
        have h4 : ‖(4 : ℚ_[2]) * y‖ ≤ (4 : ℝ) ^ k := by
          have hn4 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
            have : (4 : ℚ_[2]) = 2 * 2 := by norm_num
            rw [this, norm_mul, norm_two_qp]; norm_num
          rw [norm_mul, hn4, pow_succ] at *; linarith
        have hconj : lowerMat y = diagMat twoUnit * lowerMat (4 * y) * (diagMat twoUnit)⁻¹ := by
          have hinv : (diagMat twoUnit)⁻¹ = diagMat twoUnit⁻¹ := by
            apply mul_left_cancel (a := diagMat twoUnit)
            rw [mul_inv_cancel]; ext i j
            fin_cases i <;> fin_cases j <;> simp [diagMat, borelMatrix, twoUnit]
          rw [hinv]; ext i j
          fin_cases i <;> fin_cases j <;> simp [diagMat, borelMatrix, lowerMat, twoUnit]
          field_simp; ring
        rw [hconj]
        exact S.mul_mem (S.mul_mem ht2 (ih _ h4)) (S.inv_mem ht2)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 4)
    exact step k x hk.le
  have hupper_all : ∀ x : ℚ_[2], upperMat x ∈ S := by
    intro x
    have hconj : upperMat x = weylMat * lowerMat (-x) * weylMat⁻¹ := by
      have hw_inv : weylMat⁻¹ = ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ := by
        apply mul_left_cancel (a := weylMat)
        rw [mul_inv_cancel]; ext i j; fin_cases i <;> fin_cases j <;> simp [weylMat]
      rw [hw_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat, weylMat, lowerMat]
    rw [hconj]; exact S.mul_mem (S.mul_mem hw (hlower_all (-x))) (S.inv_mem hw)
  have hdiag_all : ∀ a : ℚ_[2]ˣ, diagMat a ∈ S := by
    intro a
    obtain ⟨k, u, hku⟩ := qp_eq_two_zpow_mul_unit a.ne_zero
    let uq : ℚ_[2]ˣ := Units.map (PadicInt.Coe.ringHom (p := 2)).toMonoidHom u
    have ha_eq : diagMat a = (diagMat twoUnit) ^ k * diagMat uq := by
      have hpow : ∀ m : ℤ, (diagMat twoUnit) ^ m = diagMat (twoUnit ^ m) := by
        let dh : ℚ_[2]ˣ →* G2 :=
          { toFun := diagMat
            map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat, borelMatrix]
            map_mul' := fun x y => by
              ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat, borelMatrix, mul_comm] }
        exact fun m => (map_zpow dh twoUnit m).symm
      rw [hpow]
      have hua : a = twoUnit ^ k * uq := Units.ext (by rw [Units.val_mul, Units.val_zpow_eq_zpow_val]; exact hku)
      rw [hua]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat, borelMatrix, mul_comm]
    rw [ha_eq]
    exact S.mul_mem (S.zpow_mem ht2 k) (sesqForm_diag_unit hs u)
  intro h f g
  suffices h ∈ S from this f g
  have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := sl2_det_eq h
  by_cases hc : h.1 1 0 = 0
  · have ha : h.1 0 0 ≠ 0 := by intro hz; simp [hc, hz] at hdet
    have heq : h = diagMat (Units.mk0 (h.1 0 0) ha) * upperMat (h.1 0 1 / h.1 0 0) := by
      have hd : h.1 1 1 = (h.1 0 0)⁻¹ := by
        field_simp [ha]; rw [mul_comm]; simp [hc] at hdet; exact hdet
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat, borelMatrix, upperMat, hc, hd]
      exact (mul_div_cancel₀ _ ha).symm
    rw [heq]; exact S.mul_mem (hdiag_all _) (hupper_all _)
  · have heq : h = upperMat (h.1 0 0 / h.1 1 0) *
        diagMat (Units.mk0 (-h.1 1 0)⁻¹ (inv_ne_zero (neg_ne_zero.mpr hc))) *
        weylMat * upperMat (h.1 1 1 / h.1 1 0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [upperMat, diagMat, borelMatrix, weylMat]
      · exact (div_mul_cancel₀ _ hc).symm
      · apply mul_right_cancel₀ hc
        have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := sl2_det_eq h
        have hneg : (-h.1 1 0)⁻¹ * h.1 1 0 = -1 := by
          have : -h.1 1 0 ≠ 0 := neg_ne_zero.mpr hc
          calc (-h.1 1 0)⁻¹ * h.1 1 0 = -((-h.1 1 0)⁻¹ * (-h.1 1 0)) := by ring
            _ = -1 := by rw [inv_mul_cancel₀ this]
        have hd : h.1 1 1 / h.1 1 0 * h.1 1 0 = h.1 1 1 := div_mul_cancel₀ _ hc
        have ha : h.1 0 0 / h.1 1 0 * h.1 1 0 = h.1 0 0 := div_mul_cancel₀ _ hc
        calc h.1 0 1 * h.1 1 0 = h.1 0 0 * h.1 1 1 - 1 := by linear_combination -hdet
          _ = h.1 0 0 / h.1 1 0 * h.1 1 0 * (h.1 1 1 / h.1 1 0) * h.1 1 0 +
              (-h.1 1 0)⁻¹ * h.1 1 0 := by
              rw [hneg, show h.1 0 0 / h.1 1 0 * h.1 1 0 * (h.1 1 1 / h.1 1 0) * h.1 1 0 =
                (h.1 0 0 / h.1 1 0 * h.1 1 0) * (h.1 1 1 / h.1 1 0 * h.1 1 0) by ring, ha, hd]
              ring
          _ = _ := by ring
      · exact (mul_div_cancel₀ _ hc).symm
    rw [heq]
    exact S.mul_mem (S.mul_mem (S.mul_mem (hupper_all _) (hdiag_all _)) hw) (hupper_all _)

/-! ### Section 5: Irreducibility of $\pi_{s_0}$ at $s_0 = i\pi / (2\log 2)$ via Jacquet module -/

def s₀ : ℂ := Complex.I * ((Real.pi / (2 * Real.log 2) : ℝ) : ℂ)

lemma s₀_re : s₀.re = 0 := by
  rw [s₀, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma two_cpow_s₀ : (2 : ℂ) ^ s₀ = Complex.I := by
  have hlog : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have h2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    have := (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
    rwa [Complex.ofReal_ofNat] at this
  rw [h2, s₀]
  have harg : (Real.log 2 : ℂ) * (Complex.I * ((Real.pi / (2 * Real.log 2) : ℝ) : ℂ)) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [hlog]
  rw [harg, Complex.exp_mul_I]
  simp

def α₁ : ℂ := (((2 : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 + s₀)
def α₂ : ℂ := (4 : ℂ)⁻¹ * (2 : ℂ) ^ (1 + s₀)

lemma α₁_ne_α₂ : α₁ ≠ α₂ := by
  have h2s : (2 : ℂ) ^ (1 + s₀) = 2 * Complex.I := by
    rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_one, two_cpow_s₀]
  have hα₁ : α₁ = (2 * Complex.I)⁻¹ := by
    rw [α₁, cpow_pos_inv (by norm_num : (0 : ℝ) < 2), Complex.ofReal_ofNat, h2s]
  have hα₂ : α₂ = (2 : ℂ)⁻¹ * Complex.I := by rw [α₂, h2s]; ring
  rw [hα₁, hα₂]
  intro heq
  have := congr_arg (fun z : ℂ => z * (2 * Complex.I)) heq
  rw [inv_mul_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)] at this
  have hrhs : (2 : ℂ)⁻¹ * Complex.I * (2 * Complex.I) = -1 := by
    calc (2 : ℂ)⁻¹ * Complex.I * (2 * Complex.I) = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  rw [hrhs] at this
  norm_num at this

/-- Compactly supported locally constant functions on $\mathbb{Q}_2$. -/
def IsCSLCAt (m M : ℕ) (h : ℚ_[2] → ℂ) : Prop :=
  (∀ u δ : ℚ_[2], ‖δ‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) → h (u + δ) = h u) ∧
  (∀ u : ℚ_[2], (2 : ℝ) ^ (M : ℤ) < ‖u‖ → h u = 0)

def rawQpInt (m M : ℕ) (h : ℚ_[2] → ℂ) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ (m + M)),
    h ((2 : ℚ_[2]) ^ (-(M : ℤ)) * (k : ℚ_[2]))

lemma rawQpInt_succ_M {m M : ℕ} {h : ℚ_[2] → ℂ} (hc : IsCSLCAt m M h) :
    rawQpInt m (M + 1) h = rawQpInt m M h := by
  simp only [rawQpInt]; congr 1
  let S_even := (Finset.range (2 ^ (m + (M + 1)))).filter fun k => k % 2 = 0
  let S_odd := (Finset.range (2 ^ (m + (M + 1)))).filter fun k => k % 2 = 1
  have hpart : Finset.range (2 ^ (m + (M + 1))) = S_even ∪ S_odd := by
    ext k; simp only [S_even, S_odd, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [S_even, S_odd, Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hodd0 : (∑ k ∈ S_odd, h ((2 : ℚ_[2]) ^ (-((M + 1 : ℕ) : ℤ)) * (k : ℚ_[2]))) = 0 := by
    refine Finset.sum_eq_zero fun k hk => hc.2 _ ?_
    have hko : k % 2 = 1 := (Finset.mem_filter.mp hk).2
    rw [norm_mul, norm_two_zpow, neg_neg, zp_odd_nat_isUnit hko, mul_one]
    exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  rw [hodd0, add_zero]
  refine Finset.sum_bij (fun k _ => k / 2)
    (fun k hk => by
      have := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at *
      have hp : 2 ^ (m + (M + 1)) = 2 * 2 ^ (m + M) := by rw [show m + (M + 1) = m + M + 1 by omega, pow_succ]; ring
      omega)
    (fun k₁ hk₁ k₂ hk₂ h => by
      have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2; omega)
    (fun j hj => ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hj
      rw [show m + (M + 1) = m + M + 1 by omega, pow_succ]; linarith), by omega⟩, by omega⟩)
    (fun k hk => by
      have hke := (Finset.mem_filter.mp hk).2
      have hk2 : (k : ℚ_[2]) = 2 * ((k / 2 : ℕ) : ℚ_[2]) := by exact_mod_cast (show k = 2 * (k / 2) by omega)
      congr 1
      rw [hk2, ← mul_assoc]
      congr 1
      have : -((M + 1 : ℕ) : ℤ) = -(M : ℤ) - 1 := by omega
      have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
      rw [this, zpow_sub₀ h2ne, zpow_one]; exact div_mul_cancel₀ _ h2ne)

lemma rawQpInt_succ_m {m M : ℕ} {h : ℚ_[2] → ℂ} (hc : IsCSLCAt m M h) :
    rawQpInt (m + 1) M h = rawQpInt m M h := by
  simp only [rawQpInt]
  have hp : 2 ^ (m + 1 + M) = 2 ^ (m + M) + 2 ^ (m + M) := by
    rw [show m + 1 + M = m + M + 1 by omega, pow_succ]; ring
  rw [hp, Finset.sum_range_add]
  have hshift : (∑ k ∈ Finset.range (2 ^ (m + M)),
      h ((2 : ℚ_[2]) ^ (-(M : ℤ)) * ((2 ^ (m + M) + k : ℕ) : ℚ_[2]))) =
      ∑ k ∈ Finset.range (2 ^ (m + M)), h ((2 : ℚ_[2]) ^ (-(M : ℤ)) * (k : ℚ_[2])) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsplit : (2 : ℚ_[2]) ^ (-(M : ℤ)) * ((2 ^ (m + M) + k : ℕ) : ℚ_[2]) =
        (2 : ℚ_[2]) ^ (-(M : ℤ)) * (k : ℚ_[2]) + (2 : ℚ_[2]) ^ (m : ℤ) := by
      push_cast; rw [mul_add, add_comm]; congr 1
      rw [← zpow_natCast (2 : ℚ_[2]) (m + M), ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [hsplit]
    exact hc.1 _ _ (by rw [norm_two_zpow])
  rw [hshift, ← two_mul, pow_succ, mul_inv]; ring

lemma isCSLCAt_mono {m₁ m₂ M₁ M₂ : ℕ} (hm : m₁ ≤ m₂) (hM : M₁ ≤ M₂)
    {h : ℚ_[2] → ℂ} (hc : IsCSLCAt m₁ M₁ h) : IsCSLCAt m₂ M₂ h :=
  ⟨fun u δ hδ => hc.1 u δ (hδ.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))),
   fun u hu => hc.2 u (lt_of_le_of_lt (zpow_le_zpow_right₀ (by norm_num) (by omega)) hu)⟩

lemma rawQpInt_indep {m₁ M₁ m₂ M₂ : ℕ} {h : ℚ_[2] → ℂ}
    (hc₁ : IsCSLCAt m₁ M₁ h) (hc₂ : IsCSLCAt m₂ M₂ h) :
    rawQpInt m₁ M₁ h = rawQpInt m₂ M₂ h := by
  have addM : ∀ m M d, IsCSLCAt m M h → rawQpInt m (M + d) h = rawQpInt m M h := by
    intro m M d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hc
      exact (rawQpInt_succ_M (isCSLCAt_mono le_rfl (Nat.le_add_right M d) hc)).trans (ih hc)
  have addm : ∀ m M d, IsCSLCAt m M h → rawQpInt (m + d) M h = rawQpInt m M h := by
    intro m M d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hc
      exact (rawQpInt_succ_m (isCSLCAt_mono (Nat.le_add_right m d) le_rfl hc)).trans (ih hc)
  let m := max m₁ m₂; let M := max M₁ M₂
  have e1 : rawQpInt m M h = rawQpInt m₁ M₁ h := by
    calc rawQpInt m M h = rawQpInt m₁ M h := by
          simpa [m, Nat.add_sub_of_le (le_max_left m₁ m₂)] using
            addm m₁ M (m - m₁) (isCSLCAt_mono le_rfl (le_max_left M₁ M₂) hc₁)
      _ = rawQpInt m₁ M₁ h := by
          simpa [M, Nat.add_sub_of_le (le_max_left M₁ M₂)] using addM m₁ M₁ (M - M₁) hc₁
  have e2 : rawQpInt m M h = rawQpInt m₂ M₂ h := by
    calc rawQpInt m M h = rawQpInt m₂ M h := by
          simpa [m, Nat.add_sub_of_le (le_max_right m₁ m₂)] using
            addm m₂ M (m - m₂) (isCSLCAt_mono le_rfl (le_max_right M₁ M₂) hc₂)
      _ = rawQpInt m₂ M₂ h := by
          simpa [M, Nat.add_sub_of_le (le_max_right M₁ M₂)] using addM m₂ M₂ (M - M₂) hc₂
  exact e1.symm.trans e2

lemma rawQpInt_translate {m M : ℕ} {h : ℚ_[2] → ℂ} (hc : IsCSLCAt m M h)
    (v : ℚ_[2]) (hv : ‖v‖ ≤ (2 : ℝ) ^ (M : ℤ)) :
    rawQpInt m M (fun u => h (u + v)) = rawQpInt m M h := by
  have hz_norm : ‖(2 : ℚ_[2]) ^ (M : ℤ) * v‖ ≤ 1 := by
    rw [norm_mul, norm_two_zpow]
    calc (2 : ℝ) ^ (-(M : ℤ)) * ‖v‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) * (2 : ℝ) ^ (M : ℤ) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 1 := by rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  let z : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ (M : ℤ) * v, hz_norm⟩
  set zr := PadicInt.toZModPow (m + M) z
  simp only [rawQpInt]; congr 1
  let sh : ℕ → ℕ := fun k => ((k : ZMod (2 ^ (m + M))) + zr).val
  refine Finset.sum_bij (fun k _ => sh k)
    (fun k _ => Finset.mem_range.mpr (ZMod.val_lt _))
    (fun k₁ hk₁ k₂ hk₂ heq => by
      have h1 := add_right_cancel (ZMod.val_injective (2 ^ (m + M)) heq)
      have := congr_arg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₁),
           ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₂)] at this)
    (fun j hj => by
      let r : ZMod (2 ^ (m + M)) := (j : ZMod (2 ^ (m + M))) - zr
      refine ⟨r.val, Finset.mem_range.mpr r.val_lt, ?_⟩
      simp only [sh, r, ZMod.natCast_zmod_val, sub_add_cancel]
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj))
    (fun k _ => by
      have hmod : PadicInt.toZModPow (m + M) ((k : ℤ_[2]) + z) =
          PadicInt.toZModPow (m + M) ((sh k : ℕ) : ℤ_[2]) := by
        rw [map_add, toZModPow_natCast, toZModPow_natCast, ZMod.natCast_zmod_val]
      have hdiff := (zp_toZModPow_eq_iff (m + M) ((k : ℤ_[2]) + z) (sh k : ℤ_[2])).mp hmod
      have huv : (2 : ℚ_[2]) ^ (-(M : ℤ)) * (k : ℚ_[2]) + v =
          (2 : ℚ_[2]) ^ (-(M : ℤ)) * ((sh k : ℕ) : ℚ_[2]) +
          (2 : ℚ_[2]) ^ (-(M : ℤ)) * ((((k : ℤ_[2]) + z : ℤ_[2]) : ℚ_[2]) - (sh k : ℚ_[2])) := by
        have hvz : v = (2 : ℚ_[2]) ^ (-(M : ℤ)) * (z : ℚ_[2]) := by
          change v = (2 : ℚ_[2]) ^ (-(M : ℤ)) * ((2 : ℚ_[2]) ^ (M : ℤ) * v)
          rw [← mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul]
        push_cast; rw [hvz]; ring
      rw [huv]
      refine hc.1 _ _ ?_
      rw [norm_mul, norm_two_zpow, neg_neg]
      calc (2 : ℝ) ^ (M : ℤ) * ‖(((k : ℤ_[2]) + z : ℤ_[2]) : ℚ_[2]) - (sh k : ℚ_[2])‖
        _ ≤ (2 : ℝ) ^ (M : ℤ) * (2 : ℝ) ^ (-((m + M : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [← zpow_add₀ (by norm_num)]; congr 1; omega)

lemma ker_ev1_cslc {s : ℂ} (f : Vs s) (hf0 : f.1 1 = 0) :
    let n := levelOf f
    IsCSLCAt n n (fun u => f.1 (weylMat * upperMat u)) := by
  intro n
  have hfn := levelOf_spec f
  refine ⟨fun u δ hδ => ?_, fun u hu => ?_⟩
  · dsimp only; rw [upperMat_add, ← mul_assoc]
    exact hfn _ (upperMat_mem_Kn hδ) _
  · have hu_ne : u ≠ 0 := by intro hz; rw [hz, norm_zero] at hu; linarith [show (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) by positivity]
    have hbru : weylMat * upperMat u =
        borelMatrix 2 (Units.mk0 (-u⁻¹) (neg_ne_zero.mpr (inv_ne_zero hu_ne))) 1 *
        lowerMat u⁻¹ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [weylMat, upperMat, borelMatrix, lowerMat]
      have : u * u⁻¹ = 1 := mul_inv_cancel₀ hu_ne
      linear_combination -this
    have hinv_le : ‖u⁻¹‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [norm_inv, zpow_neg]
      exact inv_anti₀ (by positivity) hu.le
    dsimp only; rw [hbru, f.2.1]
    have hlow : f.1 (lowerMat u⁻¹) = f.1 1 := by
      simpa using hfn _ (lowerMat_mem_Kn hinv_le) 1
    rw [hlow, hf0, mul_zero]

def kerEv1 (s : ℂ) : Submodule ℂ (Vs s) where
  carrier := {f | f.1 1 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := show a.1 1 + b.1 1 = 0 by rw [ha, hb, add_zero]
  smul_mem' c {a} ha := show c * a.1 1 = 0 by rw [ha, mul_zero]

def bruhatInt (s : ℂ) : kerEv1 s →ₗ[ℂ] ℂ where
  toFun f := rawQpInt (levelOf f.1) (levelOf f.1) (fun u => f.1.1 (weylMat * upperMat u))
  map_add' f₁ f₂ := by
    let N := max (max (levelOf f₁.1) (levelOf f₂.1)) (levelOf (f₁ + f₂).1)
    have hmono : ∀ a : kerEv1 s, levelOf a.1 ≤ N →
        rawQpInt (levelOf a.1) (levelOf a.1) (fun u => a.1.1 (weylMat * upperMat u)) =
        rawQpInt N N (fun u => a.1.1 (weylMat * upperMat u)) := fun a ha =>
      rawQpInt_indep (ker_ev1_cslc a.1 a.2) (isCSLCAt_mono ha ha (ker_ev1_cslc a.1 a.2))
    rw [hmono (f₁ + f₂) (by omega), hmono f₁ (by omega), hmono f₂ (by omega)]
    simp [rawQpInt, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    let N := max (levelOf f.1) (levelOf (c • f).1)
    have hmono : ∀ a : kerEv1 s, levelOf a.1 ≤ N →
        rawQpInt (levelOf a.1) (levelOf a.1) (fun u => a.1.1 (weylMat * upperMat u)) =
        rawQpInt N N (fun u => a.1.1 (weylMat * upperMat u)) := fun a ha =>
      rawQpInt_indep (ker_ev1_cslc a.1 a.2) (isCSLCAt_mono ha ha (ker_ev1_cslc a.1 a.2))
    rw [hmono (c • f) (by omega), hmono f (by omega)]
    simp [rawQpInt, ← Finset.mul_sum, mul_left_comm]

lemma bruhatInt_eq {s : ℂ} (f : kerEv1 s) {m M : ℕ}
    (hc : IsCSLCAt m M (fun u => f.1.1 (weylMat * upperMat u))) :
    bruhatInt s f = rawQpInt m M (fun u => f.1.1 (weylMat * upperMat u)) :=
  rawQpInt_indep (ker_ev1_cslc f.1 f.2) hc

/-- Co-invariants $U(N) = \mathrm{span}_{\mathbb{C}}\{\pi_s(n(v)) f - f : v \in \mathbb{Q}_2, f \in U\}$. -/
def nCoinv {s : ℂ} (U : Submodule ℂ (Vs s)) : Submodule ℂ (Vs s) :=
  Submodule.span ℂ {w : Vs s | ∃ (v : ℚ_[2]) (f : Vs s), f ∈ U ∧ w = πs s (upperMat v) f - f}

lemma nCoinv_le_kerEv1 (s : ℂ) : nCoinv (⊤ : Submodule ℂ (Vs s)) ≤ kerEv1 s := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, f, _, rfl⟩
  change f.1 (1 * upperMat v) - f.1 1 = 0
  rw [one_mul, upperMat_eq_borel, show borelMatrix 2 1 v = borelMatrix 2 1 v * 1 from (mul_one _).symm,
    f.2.1]
  simp

lemma bruhatInt_vanishes_on_nCoinv (s : ℂ) (w : Vs s)
    (hw : w ∈ nCoinv (⊤ : Submodule ℂ (Vs s))) :
    bruhatInt s ⟨w, nCoinv_le_kerEv1 s hw⟩ = 0 := by
  refine Submodule.span_induction (p := fun w hw => bruhatInt s ⟨w, nCoinv_le_kerEv1 s hw⟩ = 0)
    ?_ (map_zero (bruhatInt s))
    (fun x y hx hy ihx ihy => by
      have : (⟨x + y, nCoinv_le_kerEv1 s (Submodule.add_mem _ hx hy)⟩ : kerEv1 s) =
          ⟨x, nCoinv_le_kerEv1 s hx⟩ + ⟨y, nCoinv_le_kerEv1 s hy⟩ := rfl
      rw [this, map_add, ihx, ihy, add_zero])
    (fun c x hx ih => by
      have : (⟨c • x, nCoinv_le_kerEv1 s (Submodule.smul_mem _ c hx)⟩ : kerEv1 s) =
          c • ⟨x, nCoinv_le_kerEv1 s hx⟩ := rfl
      rw [this, map_smul, ih, smul_eq_mul, mul_zero]) hw
  rintro _ ⟨v, f, _, rfl⟩
  -- Compare with `f' = f - f(1) • sphVec` so that `f' ∈ kerEv1 s` and `π(n(v)) f - f = π(n(v)) f' - f'`!
  let e₀ : Vs s := mkVec s (le_refl 1) (fun _ => 1) (fun _ => 1)
  have he₀1 : e₀.1 1 = 1 := by
    have : (1 : G2) = lowerMat ((0 : ℤ_[2]) : ℚ_[2]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat]
    rw [this, mkVec_lower]
  let f₀ : Vs s := f - f.1 1 • e₀
  have hf₀_ker : f₀ ∈ kerEv1 s := by
    change f.1 1 - f.1 1 * e₀.1 1 = 0; rw [he₀1, mul_one, sub_self]
  have hn_f₀ : πs s (upperMat v) f₀ ∈ kerEv1 s := by
    change f₀.1 (1 * upperMat v) = 0
    rw [one_mul, upperMat_eq_borel,
      show borelMatrix 2 1 v = borelMatrix 2 1 v * 1 from (mul_one _).symm, f₀.2.1]
    simp [show f₀.1 1 = 0 from hf₀_ker]
  -- Actually `π(upperMat v) e₀` need not equal `e₀` when `‖v‖ > 1`! Check directly on `f`:
  -- Set `h u = f (w * n(u + v)) - f (w * n(u))`! For `‖u‖ > max (2^n) ‖v‖`, BOTH `u` and `u+v`
  -- have the SAME norm `‖u‖`, so `f(w*n(u+v)) = ‖u‖^{-1-s} f(1) = f(w*n(u))`, cancellation!
  clear e₀ he₀1 f₀ hf₀_ker hn_f₀
  set n := levelOf f
  have hfn := levelOf_spec f
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ‖v‖ (by norm_num : (1 : ℝ) < 2)
  let M := max n K
  have hvM : ‖v‖ ≤ (2 : ℝ) ^ (M : ℤ) := by
    rw [zpow_natCast]; exact hK.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right n K))
  -- Split `f(w*n(u)) = trunc(u) + tail(u)` where `tail(u) = if 2^M < ‖u‖ then ‖u‖^{-1-s} * f(1) else 0`!
  let tail : ℚ_[2] → ℂ := fun u => if (2 : ℝ) ^ (M : ℤ) < ‖u‖ then ((‖u‖⁻¹ : ℝ) : ℂ) ^ (1 + s) * f.1 1 else 0
  have htail_eq : ∀ u : ℚ_[2], (2 : ℝ) ^ (M : ℤ) < ‖u‖ → f.1 (weylMat * upperMat u) = tail u := by
    intro u hu
    have hu_n : (2 : ℝ) ^ (n : ℤ) < ‖u‖ :=
      lt_of_le_of_lt (zpow_le_zpow_right₀ (by norm_num) (by have := le_max_left n K; omega)) hu
    have hu_ne : u ≠ 0 := by intro hz; rw [hz, norm_zero] at hu; linarith [show (0 : ℝ) < (2 : ℝ) ^ (M : ℤ) by positivity]
    have hbru : weylMat * upperMat u =
        borelMatrix 2 (Units.mk0 (-u⁻¹) (neg_ne_zero.mpr (inv_ne_zero hu_ne))) 1 *
        lowerMat u⁻¹ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [weylMat, upperMat, borelMatrix, lowerMat]
      have : u * u⁻¹ = 1 := mul_inv_cancel₀ hu_ne
      linear_combination -this
    have hinv_le : ‖u⁻¹‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [norm_inv, zpow_neg]; exact inv_anti₀ (by positivity) hu_n.le
    rw [hbru, f.2.1, show f.1 (lowerMat u⁻¹) = f.1 1 by simpa using hfn _ (lowerMat_mem_Kn hinv_le) 1]
    have hnu : ‖((Units.mk0 (-u⁻¹) (neg_ne_zero.mpr (inv_ne_zero hu_ne)) : ℚ_[2]ˣ) : ℚ_[2])‖ = ‖u‖⁻¹ := by
      change ‖-u⁻¹‖ = ‖u‖⁻¹; rw [norm_neg, norm_inv]
    simp only [tail, if_pos hu]; rw [hnu]
  have htail_inv : ∀ u : ℚ_[2], tail (u + v) = tail u := by
    intro u
    by_cases hu : (2 : ℝ) ^ (M : ℤ) < ‖u‖
    · have hnorm : ‖u + v‖ = ‖u‖ := qp_norm_add_eq_left (lt_of_le_of_lt hvM hu)
      simp only [tail, hnorm, if_pos hu]
    · push Not at hu
      have huv : ¬ (2 : ℝ) ^ (M : ℤ) < ‖u + v‖ := not_lt.mpr ((qp_nonarch u v).trans (max_le hu hvM))
      simp only [tail, if_neg (not_lt.mpr hu), if_neg huv]
  let trunc : ℚ_[2] → ℂ := fun u => f.1 (weylMat * upperMat u) - tail u
  have htrunc_cslc : IsCSLCAt n M trunc := by
    refine ⟨fun u δ hδ => ?_, fun u hu => by simp [trunc, htail_eq u hu]⟩
    have hδM : ‖δ‖ ≤ (2 : ℝ) ^ (M : ℤ) :=
      hδ.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have ht : tail (u + δ) = tail u := by
      by_cases hu : (2 : ℝ) ^ (M : ℤ) < ‖u‖
      · have hnorm : ‖u + δ‖ = ‖u‖ := qp_norm_add_eq_left (lt_of_le_of_lt hδM hu)
        simp only [tail, hnorm, if_pos hu]
      · push Not at hu
        have huδ : ¬ (2 : ℝ) ^ (M : ℤ) < ‖u + δ‖ :=
          not_lt.mpr ((qp_nonarch u δ).trans (max_le hu hδM))
        simp only [tail, if_neg (not_lt.mpr hu), if_neg huδ]
    have hfδ : f.1 (weylMat * upperMat (u + δ)) = f.1 (weylMat * upperMat u) := by
      rw [upperMat_add, ← mul_assoc]; exact hfn _ (upperMat_mem_Kn hδ) _
    simp only [trunc, hfδ, ht]
  have hdiff_eq : ∀ u : ℚ_[2],
      (πs s (upperMat v) f - f).1 (weylMat * upperMat u) = trunc (u + v) - trunc u := by
    intro u
    change f.1 (weylMat * upperMat u * upperMat v) - f.1 (weylMat * upperMat u) = _
    rw [mul_assoc, ← upperMat_add]
    simp only [trunc, htail_inv u]; ring
  have hdiff_cslc : IsCSLCAt n M (fun u => trunc (u + v) - trunc u) :=
    ⟨fun u δ hδ => by
      dsimp only
      rw [show u + δ + v = u + v + δ by ring, htrunc_cslc.1 (u + v) δ hδ, htrunc_cslc.1 u δ hδ],
     fun u hu => by
      dsimp only
      have huv : (2 : ℝ) ^ (M : ℤ) < ‖u + v‖ := by
        rw [qp_norm_add_eq_left (lt_of_le_of_lt hvM hu)]; exact hu
      rw [htrunc_cslc.2 (u + v) huv, htrunc_cslc.2 u hu, sub_self]⟩
  have hfn_eq : (fun u => (πs s (upperMat v) f - f).1 (weylMat * upperMat u)) =
      (fun u => trunc (u + v) - trunc u) := funext hdiff_eq
  have hsub_eq : bruhatInt s ⟨πs s (upperMat v) f - f,
      nCoinv_le_kerEv1 s (Submodule.subset_span ⟨v, f, trivial, rfl⟩)⟩ =
      rawQpInt n M (fun u => trunc (u + v) - trunc u) := by
    have hc_lhs : IsCSLCAt n M (fun u => (πs s (upperMat v) f - f).1 (weylMat * upperMat u)) := by
      rw [hfn_eq]; exact hdiff_cslc
    exact (bruhatInt_eq _ hc_lhs).trans (by rw [hfn_eq])
  rw [hsub_eq]
  have hsplit : rawQpInt n M (fun u => trunc (u + v) - trunc u) =
      rawQpInt n M (fun u => trunc (u + v)) - rawQpInt n M trunc := by
    simp [rawQpInt, Finset.sum_sub_distrib, mul_sub]
  rw [hsplit, rawQpInt_translate htrunc_cslc v hvM, sub_self]

/-- Indicator vector $e_{1,m} \in \ker(\mathrm{ev}_1)$ with $e_{1,m}(w \cdot n(u)) = \mathbf{1}_{\|u\| \le 2^{-m}}$. -/
def baseBallVec (s : ℂ) (m : ℕ) : Vs s :=
  mkVec s (show 1 ≤ m + 1 by omega)
    (fun _ => 0)
    (fun r => if r = 0 then 1 else 0)

lemma baseBallVec_bruhat (s : ℂ) (m : ℕ) (u : ℚ_[2]) :
    (baseBallVec s m).1 (weylMat * upperMat u) =
      if ‖u‖ ≤ (2 : ℝ) ^ (-(m + 1 : ℤ)) then 1 else 0 := by
  have heq : weylMat * upperMat u = infMat u := (infMat_eq u).symm
  rw [heq]
  have hlt1 : (2 : ℝ) ^ (-(m + 1 : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  by_cases hu : ‖u‖ ≤ (2 : ℝ) ^ (-(m + 1 : ℤ))
  · have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hu hlt1
    let uz : ℤ_[2] := ⟨u, hu1.le⟩
    have h0 : PadicInt.toZModPow (m + 1) uz = 0 :=
      (zp_toZModPow_zero_iff (m + 1) uz).mpr (by simpa [uz] using hu)
    change (baseBallVec s m).1 (infMat (uz : ℚ_[2])) = _
    rw [baseBallVec, mkVec_inf _ _ _ _ uz hu1, if_pos h0, if_pos hu]
  · rw [if_neg hu]
    by_cases hu1 : ‖u‖ < 1
    · let uz : ℤ_[2] := ⟨u, hu1.le⟩
      have hne : PadicInt.toZModPow (m + 1) uz ≠ 0 := fun h0 =>
        hu (by simpa [uz] using (zp_toZModPow_zero_iff (m + 1) uz).mp h0)
      change (baseBallVec s m).1 (infMat (uz : ℚ_[2])) = 0
      rw [baseBallVec, mkVec_inf _ _ _ _ uz hu1, if_neg hne]
    · push Not at hu1
      have hle : ‖(infMat u).1 1 0‖ ≤ ‖(infMat u).1 1 1‖ := by simp [infMat, hu1]
      change mkVecFun s (m + 1) (fun _ => 0) (fun r => if r = 0 then 1 else 0) (infMat u) = 0
      rw [mkVecFun, dif_pos hle, mul_zero]

lemma baseBallVec_one (s : ℂ) (m : ℕ) : (baseBallVec s m).1 1 = 0 := by
  have : (1 : G2) = lowerMat ((0 : ℤ_[2]) : ℚ_[2]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat]
  rw [this, baseBallVec, mkVec_lower]

lemma vec_ext_bruhat {s : ℂ} {f₁ f₂ : Vs s} (h1 : f₁.1 1 = f₂.1 1)
    (hw : ∀ u : ℚ_[2], f₁.1 (weylMat * upperMat u) = f₂.1 (weylMat * upperMat u)) :
    f₁ = f₂ := by
  refine vec_ext_charts (fun x => ?_) (fun y _ => ?_)
  · by_cases hx : (x : ℚ_[2]) = 0
    · have : lowerMat (x : ℚ_[2]) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [lowerMat, hx]
      rwa [this]
    · have hbru : lowerMat (x : ℚ_[2]) =
          borelMatrix 2 (Units.mk0 (-(x : ℚ_[2])⁻¹) (neg_ne_zero.mpr (inv_ne_zero hx))) (-1) *
          (weylMat * upperMat ((x : ℚ_[2])⁻¹)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [lowerMat, borelMatrix, weylMat, upperMat]
        exact (mul_inv_cancel₀ hx).symm
      rw [hbru, f₁.2.1, f₂.2.1, hw]
  · rw [infMat_eq]; exact hw y

lemma kerEv1_mem_nCoinv_of_int_zero {s : ℂ} (f : kerEv1 s) (hint : bruhatInt s f = 0) :
    f.1 ∈ nCoinv (⊤ : Submodule ℂ (Vs s)) := by
  set n := levelOf f.1
  let m := n + 1
  have hc : IsCSLCAt m n (fun u => f.1.1 (weylMat * upperMat u)) :=
    isCSLCAt_mono (by omega) le_rfl (ker_ev1_cslc f.1 f.2)
  have hsum0 : (∑ k ∈ Finset.range (2 ^ (m + n)),
      f.1.1 (weylMat * upperMat ((2 : ℚ_[2]) ^ (-(n : ℤ)) * (k : ℚ_[2])))) = 0 := by
    have := (bruhatInt_eq f hc).symm.trans hint
    simp only [rawQpInt] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (pow_ne_zero m (by norm_num)))
  let pt : ℕ → ℚ_[2] := fun k => (2 : ℚ_[2]) ^ (-(n : ℤ)) * (k : ℚ_[2])
  let e := baseBallVec s n
  have hdecomp : f.1 = ∑ k ∈ Finset.range (2 ^ (m + n)),
      f.1.1 (weylMat * upperMat (pt k)) • (πs s (upperMat (-pt k)) e - e) := by
    have hrhs : (∑ k ∈ Finset.range (2 ^ (m + n)),
        f.1.1 (weylMat * upperMat (pt k)) • (πs s (upperMat (-pt k)) e - e)) =
        ∑ k ∈ Finset.range (2 ^ (m + n)),
          f.1.1 (weylMat * upperMat (pt k)) • πs s (upperMat (-pt k)) e := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hsum0' : (∑ k ∈ Finset.range (2 ^ (m + n)), f.1.1 (weylMat * upperMat (pt k))) = 0 := hsum0
      rw [hsum0', zero_smul, sub_zero]
    rw [hrhs]
    refine vec_ext_bruhat ?_ (fun u => ?_)
    · rw [f.2]
      have h1 : ∀ k, (πs s (upperMat (-pt k)) e).1 1 = 0 := fun k => by
        change e.1 (1 * upperMat (-pt k)) = 0
        rw [one_mul, upperMat_eq_borel,
          show borelMatrix 2 1 (-pt k) = borelMatrix 2 1 (-pt k) * 1 from (mul_one _).symm,
          e.2.1, baseBallVec_one, mul_zero]
      have : (∑ k ∈ Finset.range (2 ^ (m + n)),
          f.1.1 (weylMat * upperMat (pt k)) • πs s (upperMat (-pt k)) e).1 1 =
          ∑ k ∈ Finset.range (2 ^ (m + n)),
            f.1.1 (weylMat * upperMat (pt k)) * (πs s (upperMat (-pt k)) e).1 1 := by
        induction (Finset.range (2 ^ (m + n))) using Finset.induction_on with
        | empty => rfl
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg₂ (· + ·) rfl ih
      rw [this]; simp [h1]
    · have hsum_eval : (∑ k ∈ Finset.range (2 ^ (m + n)),
          f.1.1 (weylMat * upperMat (pt k)) • πs s (upperMat (-pt k)) e).1
            (weylMat * upperMat u) =
          ∑ k ∈ Finset.range (2 ^ (m + n)),
            f.1.1 (weylMat * upperMat (pt k)) *
              (if ‖u - pt k‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) then 1 else 0) := by
        have heval : ∀ k, (πs s (upperMat (-pt k)) e).1 (weylMat * upperMat u) =
            if ‖u - pt k‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) then 1 else 0 := fun k => by
          change e.1 (weylMat * upperMat u * upperMat (-pt k)) = _
          rw [mul_assoc, ← upperMat_add, ← sub_eq_add_neg, baseBallVec_bruhat]
          have hm_eq : -(n : ℤ) + -1 = -(m : ℤ) := by simp [m]; omega
          congr 2
        induction (Finset.range (2 ^ (m + n))) using Finset.induction_on with
        | empty => rfl
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg₂ (· + ·) (congrArg (f.1.1 (weylMat * upperMat (pt a)) * ·) (heval a)) ih
      rw [hsum_eval]
      by_cases hu : (2 : ℝ) ^ (n : ℤ) < ‖u‖
      · have hcu : f.1.1 (weylMat * upperMat u) = 0 := hc.2 u hu
        rw [hcu]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        have hpt : ‖pt k‖ ≤ (2 : ℝ) ^ (n : ℤ) := by
          simp only [pt, norm_mul, norm_two_zpow, neg_neg]
          exact mul_le_of_le_one_right (by positivity) (qp_norm_natCast_le_one k)
        have hbig : ‖u - pt k‖ = ‖u‖ := by
          rw [sub_eq_add_neg, qp_norm_add_eq_left (by rw [norm_neg]; exact lt_of_le_of_lt hpt hu)]
        have hnot : ¬ ‖u - pt k‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [hbig]; exact not_le.mpr (lt_trans (zpow_lt_zpow_right₀ (by norm_num) (by omega)) hu)
        rw [if_neg hnot, mul_zero]
      · push Not at hu
        have hz_norm : ‖(2 : ℚ_[2]) ^ (n : ℤ) * u‖ ≤ 1 := by
          rw [norm_mul, norm_two_zpow]
          calc (2 : ℝ) ^ (-(n : ℤ)) * ‖u‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (n : ℤ) :=
                mul_le_mul_of_nonneg_left hu (by positivity)
            _ = 1 := by rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
        let z : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ (n : ℤ) * u, hz_norm⟩
        let k₀ : ℕ := (PadicInt.toZModPow (m + n) z).val
        have hk₀_mem : k₀ ∈ Finset.range (2 ^ (m + n)) := Finset.mem_range.mpr (ZMod.val_lt _)
        have hdist_iff : ∀ k ∈ Finset.range (2 ^ (m + n)),
            ‖u - pt k‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) ↔ k = k₀ := by
          intro k hk
          have hsub : u - pt k = (2 : ℚ_[2]) ^ (-(n : ℤ)) * ((z : ℚ_[2]) - (k : ℚ_[2])) := by
            simp only [pt, z]
            rw [mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul]
          rw [hsub, norm_mul, norm_two_zpow, neg_neg]
          have hscale : (2 : ℝ) ^ (n : ℤ) * ‖(z : ℚ_[2]) - (k : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) ↔
              ‖(z : ℚ_[2]) - (k : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-((m + n : ℕ) : ℤ)) := by
            have hmn : (2 : ℝ) ^ (-(m : ℤ)) =
                (2 : ℝ) ^ (n : ℤ) * (2 : ℝ) ^ (-((m + n : ℕ) : ℤ)) := by
              rw [← zpow_add₀ (by norm_num)]; congr 1; omega
            rw [hmn]; exact mul_le_mul_iff_right₀ (by positivity)
          have hziff := (zp_toZModPow_eq_iff (m + n) z (k : ℤ_[2])).symm
          change (‖(z : ℚ_[2]) - (k : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-((m + n : ℕ) : ℤ))) ↔ _ at hziff
          rw [hscale, hziff, toZModPow_natCast]
          constructor
          · intro heq
            have := congr_arg ZMod.val heq
            rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)] at this
            exact this.symm
          · rintro rfl; exact (ZMod.natCast_zmod_val _).symm
        rw [Finset.sum_eq_single k₀
          (fun k hk hne => by rw [if_neg (mt (hdist_iff k hk).mp hne), mul_zero])
          (fun h => absurd hk₀_mem h)]
        have hk₀_le : ‖u - pt k₀‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := (hdist_iff k₀ hk₀_mem).mpr rfl
        rw [if_pos hk₀_le, mul_one]
        have hce : f.1.1 (weylMat * upperMat (pt k₀ + (u - pt k₀))) =
            f.1.1 (weylMat * upperMat (pt k₀)) := hc.1 (pt k₀) (u - pt k₀) hk₀_le
        rw [add_sub_cancel] at hce
        exact hce
  rw [hdecomp]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨-pt k, e, trivial, rfl⟩

lemma bruhatInt_diag_two (f : kerEv1 s₀) :
    have hker : πs s₀ (diagMat twoUnit) f.1 ∈ kerEv1 s₀ := by
      change f.1.1 (1 * diagMat twoUnit) = 0
      rw [one_mul, diagMat, show borelMatrix 2 twoUnit 0 = borelMatrix 2 twoUnit 0 * 1 from
        (mul_one _).symm, f.1.2.1, f.2, mul_zero]
    bruhatInt s₀ ⟨πs s₀ (diagMat twoUnit) f.1, hker⟩ = α₂ * bruhatInt s₀ f := by
  intro hker
  set n := levelOf f.1
  let M := n + 2
  have hc : IsCSLCAt n M (fun u => f.1.1 (weylMat * upperMat u)) :=
    isCSLCAt_mono le_rfl (by omega) (ker_ev1_cslc f.1 f.2)
  have hmat : ∀ u : ℚ_[2], weylMat * upperMat u * diagMat twoUnit =
      borelMatrix 2 twoUnit⁻¹ 0 * (weylMat * upperMat (u / 4)) := by
    intro u; ext i j
    fin_cases i <;> fin_cases j <;> simp [weylMat, upperMat, diagMat, borelMatrix, twoUnit]
    field_simp; ring
  have heval : ∀ u : ℚ_[2], (πs s₀ (diagMat twoUnit) f.1).1 (weylMat * upperMat u) =
      (2 : ℂ) ^ (1 + s₀) * f.1.1 (weylMat * upperMat (u / 4)) := by
    intro u
    change f.1.1 (weylMat * upperMat u * diagMat twoUnit) = _
    rw [hmat, f.1.2.1]
    have hnorm : ‖((twoUnit⁻¹ : ℚ_[2]ˣ) : ℚ_[2])‖ = 2 := by
      change ‖(2 : ℚ_[2])⁻¹‖ = 2; rw [norm_inv, norm_two_qp]; norm_num
    rw [hnorm]; simp
  have hn4 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
    have : (4 : ℚ_[2]) = 2 * 2 := by norm_num
    rw [this, norm_mul, norm_two_qp]; norm_num
  have hc' : IsCSLCAt (n + 2) n (fun u => (πs s₀ (diagMat twoUnit) f.1).1 (weylMat * upperMat u)) := by
    refine ⟨fun u δ hδ => ?_, fun u hu => ?_⟩
    · simp only [heval, add_div]; congr 1
      refine hc.1 _ _ ?_
      rw [norm_div, hn4]
      have : (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) / (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-(n : ℤ)) := by
        have : -((n + 2 : ℕ) : ℤ) = -(n : ℤ) - 2 := by omega
        rw [this, zpow_sub₀ (by norm_num)]; field_simp; ring
      rw [← this]; exact div_le_div_of_nonneg_right hδ (by norm_num)
    · dsimp only
      rw [heval, show f.1.1 (weylMat * upperMat (u / 4)) = 0 from hc.2 (u / 4) ?_, mul_zero]
      rw [norm_div, hn4]
      have : (2 : ℝ) ^ (M : ℤ) = (2 : ℝ) ^ (n : ℤ) / (4 : ℝ)⁻¹ := by
        change (2 : ℝ) ^ ((n : ℕ) + 2 : ℤ) = _
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      rw [this]; exact div_lt_div_of_pos_right hu (by norm_num)
  rw [bruhatInt_eq ⟨_, hker⟩ hc', bruhatInt_eq f hc]
  simp only [rawQpInt, heval, ← Finset.mul_sum, show n + 2 + n = n + M by simp [M]; omega]
  have hpt : ∀ k : ℕ, (2 : ℚ_[2]) ^ (-(n : ℤ)) * (k : ℚ_[2]) / 4 =
      (2 : ℚ_[2]) ^ (-(M : ℤ)) * (k : ℚ_[2]) := by
    intro k
    have : (2 : ℚ_[2]) ^ (-(M : ℤ)) = (2 : ℚ_[2]) ^ (-(n : ℤ)) / 4 := by
      have hM : -(M : ℤ) = -(n : ℤ) - 2 := by simp [M]; omega
      rw [hM, zpow_sub₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]; congr 1; norm_num
    rw [this]; ring
  simp only [hpt, α₂, pow_add]; field_simp; ring

lemma fd_ortho_proj {V : Type*} [AddCommGroup V] [Module ℂ V]
    (inner : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hpos : ∀ v : V, inner v v = 0 → v = 0)
    (F : Submodule ℂ V) [FiniteDimensional ℂ F]
    (U : Submodule ℂ F) (v : F) :
    ∃ w ∈ U, ∀ u ∈ U, inner u.1 (v - w).1 = 0 := by
  suffices ∀ d : ℕ, Module.finrank ℂ U = d → ∀ x : F,
      ∃ w ∈ U, ∀ u ∈ U, inner u.1 (x - w).1 = 0 from this _ rfl v
  intro d
  induction d generalizing U with
  | zero =>
    intro hd x
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hd
    refine ⟨0, U.zero_mem, fun u hu => ?_⟩
    rw [hbot, Submodule.mem_bot] at hu
    rw [hu]; simp
  | succ d ih =>
    intro hd x
    have hne : U ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hd; omega
    obtain ⟨e, heU, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hee_ne : inner e.1 e.1 ≠ 0 := fun hz => he0 (Subtype.ext (hpos e.1 hz))
    let U' : Submodule ℂ F :=
      { carrier := {u ∈ U | inner e.1 u.1 = 0}
        zero_mem' := ⟨U.zero_mem, map_zero _⟩
        add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1, by
          change inner e.1 (a.1 + b.1) = 0; rw [map_add, ha.2, hb.2, add_zero]⟩
        smul_mem' := fun c {a} ha => ⟨U.smul_mem c ha.1, by
          change inner e.1 (c • a.1) = 0; rw [map_smul, ha.2, smul_eq_mul, mul_zero]⟩ }
    have hU'_le : U' ≤ U := fun _ h => h.1
    have hU'_lt : U' < U := lt_of_le_of_ne hU'_le fun heq =>
      hee_ne ((heq.symm ▸ heU : e ∈ U').2)
    have hd' : Module.finrank ℂ U' = d := by
      have hlt : Module.finrank ℂ U' < Module.finrank ℂ U := Submodule.finrank_lt_finrank_of_lt hU'_lt
      have hdecomp : ∀ u ∈ U, u - (inner e.1 u.1 / inner e.1 e.1) • e ∈ U' := fun u hu =>
        ⟨U.sub_mem hu (U.smul_mem _ heU), by
          change inner e.1 (u.1 - (inner e.1 u.1 / inner e.1 e.1) • e.1) = 0
          rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hee_ne, sub_self]⟩
      have hsup : U = U' ⊔ Submodule.span ℂ {e} := le_antisymm
        (fun u hu => by
          have := Submodule.add_mem_sup (hdecomp u hu)
            (Submodule.smul_mem (Submodule.span ℂ {e}) (inner e.1 u.1 / inner e.1 e.1)
              (Submodule.subset_span rfl))
          simpa using this)
        (sup_le hU'_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heU)))
      have hle := Submodule.finrank_sup_add_finrank_inf_eq U' (Submodule.span ℂ {e})
      rw [← hsup, hd] at hle
      have hsp : Module.finrank ℂ (Submodule.span ℂ ({e} : Set F)) ≤ 1 :=
        (finrank_span_singleton he0).le
      omega
    let c : ℂ := inner e.1 x.1 / inner e.1 e.1
    obtain ⟨w', hw'U', hw'orth⟩ := ih U' hd' (x - c • e)
    refine ⟨c • e + w', U.add_mem (U.smul_mem c heU) hw'U'.1, fun u hu => ?_⟩
    have hvw : (x - (c • e + w')).1 = ((x - c • e) - w').1 := by
      change x.1 - (c • e.1 + w'.1) = x.1 - c • e.1 - w'.1; abel
    rw [hvw]
    let α : ℂ := inner e.1 u.1 / inner e.1 e.1
    let u' : F := u - α • e
    have hu' : u' ∈ U' := ⟨U.sub_mem hu (U.smul_mem α heU), by
      change inner e.1 (u.1 - α • e.1) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hee_ne, sub_self]⟩
    have hu_eq : u.1 = α • e.1 + u'.1 := by change u.1 = α • e.1 + (u.1 - α • e.1); abel
    have he_orth : inner e.1 ((x - c • e) - w').1 = 0 := by
      change inner e.1 (x.1 - c • e.1 - w'.1) = 0
      rw [map_sub, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hee_ne, sub_self,
        zero_sub, hw'U'.2, neg_zero]
    rw [hu_eq, map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
      he_orth, hw'orth u' hu', smul_zero, add_zero]

lemma ortho_decomp_s₀ (W : Submodule ℂ (Vs s₀))
    (hW : ∀ g : G2, ∀ v ∈ W, πs s₀ g v ∈ W)
    (inner : Vs s₀ →ₗ⋆[ℂ] Vs s₀ →ₗ[ℂ] ℂ)
    (_ : ∀ u v, starRingEnd ℂ (inner u v) = inner v u)
    (hpos : ∀ v, 0 ≤ (inner v v).re ∧ (inner v v = 0 → v = 0))
    (hinv : ∀ g u v, inner (πs s₀ g u) (πs s₀ g v) = inner u v) :
    ∃ Wp : Submodule ℂ (Vs s₀),
      (∀ g : G2, ∀ v ∈ Wp, πs s₀ g v ∈ Wp) ∧
      W ⊓ Wp = ⊥ ∧
      (∀ v : Vs s₀, ∃ w ∈ W, ∃ u ∈ Wp, v = w + u) := by
  let Wp : Submodule ℂ (Vs s₀) :=
    { carrier := {v | ∀ w ∈ W, inner w v = 0}
      zero_mem' := fun w _ => map_zero (inner w)
      add_mem' := fun {a b} ha hb w hw => by rw [map_add, ha w hw, hb w hw, add_zero]
      smul_mem' := fun c {a} ha w hw => by rw [map_smul, ha w hw, smul_eq_mul, mul_zero] }
  have hWp_inv : ∀ g : G2, ∀ v ∈ Wp, πs s₀ g v ∈ Wp := by
    intro g v hv w hw
    have hw' : πs s₀ g⁻¹ w ∈ W := hW g⁻¹ w hw
    have := hinv g (πs s₀ g⁻¹ w) v
    have hgg : πs s₀ g (πs s₀ g⁻¹ w) = w :=
      Subtype.ext (funext fun x => by
        change w.1 (x * g * g⁻¹) = w.1 x; rw [mul_assoc, mul_inv_cancel, mul_one])
    calc inner w (πs s₀ g v) = inner (πs s₀ g (πs s₀ g⁻¹ w)) (πs s₀ g v) := by rw [hgg]
      _ = inner (πs s₀ g⁻¹ w) v := hinv g (πs s₀ g⁻¹ w) v
      _ = 0 := hv _ (hW g⁻¹ w hw)
  have hdisj : W ⊓ Wp = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvW, hvWp⟩
    rw [Submodule.mem_bot]; exact (hpos v).2 (hvWp v hvW)
  refine ⟨Wp, hWp_inv, hdisj, fun v => ?_⟩
  -- Average projection onto `W` inside `F = fixedSubspace (πs s₀) (Kn n)`!
  -- Even better: for `v ∈ F`, its orthogonal projection `w ∈ W ⊓ F` is orthogonal to ALL of `W`!
  -- Why? For any `x ∈ W`, let `m = max n (levelOf x)`, so both `v, w, x ∈ F_m = fixedSubspace (Kn m)`.
  -- Average `x` over the finite group `Kn n / Kn m`: `avg x ∈ W ⊓ F`, and since `v - w` is `Kn n`-fixed
  -- and `inner` is `G2`-invariant, `inner x (v - w) = inner (avg x) (v - w) = 0`!
  set n := levelOf v
  have hn : 1 ≤ n := levelOf_pos v
  let F := fixedSubspace (πs s₀) (Kn n)
  have hfinF : FiniteDimensional ℂ F := (admissible_and_spherical s₀).1 (Kn n) (Kn_isOpen n)
  have hvF : v ∈ F := fun k hk => Subtype.ext (funext fun g => levelOf_spec v k hk g)
  let U : Submodule ℂ F := W.comap F.subtype
  obtain ⟨w, hwU, hworth⟩ := @fd_ortho_proj _ _ _ inner (fun x hx => (hpos x).2 hx) F hfinF U ⟨v, hvF⟩
  refine ⟨w.1, hwU, v - w.1, ?_, by abel⟩
  intro x hxW
  let m := max n (levelOf x)
  have hnm : n ≤ m := le_max_left n (levelOf x)
  -- `Kn m` is normal in `Kn n` with finite quotient!
  let ι : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2] →* G2 := Matrix.SpecialLinearGroup.map (PadicInt.Coe.ringHom (p := 2))
  let πm : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2] →* Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ m)) := Matrix.SpecialLinearGroup.map (PadicInt.toZModPow (p := 2) m)
  have hι_inj : Function.Injective ι := fun a b hab => by
    ext i j; exact coe_ringHom_injective (congr_fun (congr_fun (congr_arg Subtype.val hab) i) j)
  let eK : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2] ≃* K2 :=
    MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b h => hι_inj (congr_arg Subtype.val h), ι.rangeRestrict_surjective⟩
  let φm : Kn n →* Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ m)) :=
    (πm.comp eK.symm.toMonoidHom).comp (Subgroup.inclusion (Kn_le_K2 n))
  have hker_le : ∀ k : Kn n, k ∈ φm.ker → (k : G2) ∈ Kn m := by
    intro k hk
    refine ⟨eK.symm ⟨k.1, Kn_le_K2 n k.2⟩, hk, ?_⟩
    exact congr_arg Subtype.val (eK.apply_symm_apply ⟨k.1, Kn_le_K2 n k.2⟩)
  let Q := Kn n ⧸ φm.ker
  have : Finite Q := Finite.of_injective _ (QuotientGroup.kerLift_injective φm)
  let : Fintype Q := Fintype.ofFinite Q
  let actQ : Q → Vs s₀ := Quotient.lift (fun k : Kn n => πs s₀ k.1 x) fun a b hab => by
    have hmem : a⁻¹ * b ∈ φm.ker := QuotientGroup.leftRel_apply.mp hab
    have hkm : (a⁻¹ : G2) * (b : G2) ∈ Kn m := hker_le (a⁻¹ * b) hmem
    have hfix : πs s₀ ((a⁻¹ : G2) * (b : G2)) x = x := Subtype.ext (funext fun g =>
      levelOf_spec x _ (Kn_anti (le_max_right n (levelOf x)) hkm) g)
    have := congr_arg (πs s₀ (a : G2)) hfix
    simpa [← Module.End.mul_apply, ← map_mul] using this.symm
  let xavg : Vs s₀ := ((Fintype.card Q : ℂ))⁻¹ • ∑ q : Q, actQ q
  have hxavg_W : xavg ∈ W := Submodule.smul_mem W _ (Submodule.sum_mem W fun q _ => by
    obtain ⟨k, rfl⟩ := Quotient.exists_rep q
    exact hW k.1 x hxW)
  have hxavg_F : xavg ∈ F := by
    intro k hk
    let k' : Kn n := ⟨k, hk⟩
    simp only [xavg, map_smul, map_sum]; congr 1
    refine Finset.sum_bij (fun q _ => QuotientGroup.mk k' * q)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel h)
      (fun q _ => ⟨(QuotientGroup.mk k')⁻¹ * q, Finset.mem_univ _, by simp⟩)
      (fun q _ => by
        obtain ⟨a, rfl⟩ := Quotient.exists_rep q
        change πs s₀ k (πs s₀ a.1 x) = actQ (QuotientGroup.mk (k' * a))
        change πs s₀ k (πs s₀ a.1 x) = πs s₀ (k * a.1) x
        rw [map_mul, Module.End.mul_apply])
  have h0 : inner xavg (v - w.1) = 0 := hworth ⟨xavg, hxavg_F⟩ hxavg_W
  have hterm : ∀ q : Q, inner (actQ q) (v - w.1) = inner x (v - w.1) := by
    intro q; obtain ⟨k, rfl⟩ := Quotient.exists_rep q
    have hfix : πs s₀ k.1 (v - w.1) = v - w.1 := by
      rw [map_sub, hvF k.1 k.2, w.2 k.1 k.2]
    change inner (πs s₀ k.1 x) (v - w.1) = _
    conv_lhs => rw [← hfix]
    exact hinv k.1 x (v - w.1)
  have hcard_ne : (Fintype.card Q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [map_smulₛₗ, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
    map_inv₀, map_natCast] at h0
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  rw [inv_mul_cancel_left₀ hcard_ne] at h0
  exact h0

lemma irreducible_s₀ : IsIrreducibleRep (πs s₀) := by
  have hnt : Nontrivial (Vs s₀) := by
    let e₀ : Vs s₀ := mkVec s₀ (le_refl 1) (fun _ => 1) (fun _ => 1)
    refine ⟨⟨e₀, 0, fun h => ?_⟩⟩
    have := congr_fun (congr_arg Subtype.val h) (lowerMat ((0 : ℤ_[2]) : ℚ_[2]))
    rw [mkVec_lower] at this
    exact one_ne_zero this
  refine ⟨hnt, fun W hW => ?_⟩
  obtain ⟨inner, hconj, hpos, hinv⟩ := unitarizable_of_re_zero s₀_re
  obtain ⟨Wp, hWp, hdisj, hspan⟩ := ortho_decomp_s₀ W hW inner hconj hpos hinv
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  · right
    by_contra hWtop
    have hWp0 : Wp ≠ ⊥ := by
      intro hbot
      apply hWtop; rw [eq_top_iff]; intro v _
      obtain ⟨w, hw, u, hu, rfl⟩ := hspan v
      rw [hbot, Submodule.mem_bot] at hu; rwa [hu, add_zero]
    -- Any nonzero `G2`-invariant subspace contains a vector `f` with `f 1 = 1`!
    have exists_ev1 : ∀ (U : Submodule ℂ (Vs s₀)),
        (∀ g, ∀ v ∈ U, πs s₀ g v ∈ U) → U ≠ ⊥ → ∃ f ∈ U, f.1 1 = 1 := by
      intro U hU hne
      obtain ⟨f₀, hf₀U, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have : ∃ g : G2, f₀.1 g ≠ 0 := by
        by_contra hall; push Not at hall; exact hf₀0 (Subtype.ext (funext hall))
      obtain ⟨g, hg⟩ := this
      refine ⟨(f₀.1 g)⁻¹ • πs s₀ g f₀, U.smul_mem _ (hU g f₀ hf₀U), ?_⟩
      change (f₀.1 g)⁻¹ * f₀.1 (1 * g) = 1
      rw [one_mul, inv_mul_cancel₀ hg]
    obtain ⟨fW, hfW, hfW1⟩ := exists_ev1 W hW hW0
    obtain ⟨fP, hfP, hfP1⟩ := exists_ev1 Wp hWp hWp0
    -- Key lemma: for every `x ∈ Vs s₀`, `x` is congruent mod `nCoinv ⊤` to `c₀ • fW + c₁ • e₁`.
    let e₁ : Vs s₀ := baseBallVec s₀ 0
    have he₁_ker : e₁ ∈ kerEv1 s₀ := baseBallVec_one s₀ 0
    have he₁_int : bruhatInt s₀ ⟨e₁, he₁_ker⟩ = (2 : ℂ)⁻¹ := by
      have he₁_ev : ∀ u : ℚ_[2], e₁.1 (weylMat * upperMat u) = if ‖u‖ ≤ (2 : ℝ)⁻¹ then 1 else 0 := by
        intro u; rw [baseBallVec_bruhat]; norm_num
      have hc : IsCSLCAt 1 0 (fun u => e₁.1 (weylMat * upperMat u)) := by
        refine ⟨fun u δ hδ => ?_, fun u hu => ?_⟩
        · dsimp only; rw [he₁_ev, he₁_ev]
          have hδ' : ‖δ‖ ≤ (2 : ℝ)⁻¹ := by simpa using hδ
          have hiff : ‖u + δ‖ ≤ (2 : ℝ)⁻¹ ↔ ‖u‖ ≤ (2 : ℝ)⁻¹ :=
            ⟨fun h => by
              have : u = (u + δ) - δ := by ring
              rw [this]; exact (qp_norm_sub_le _ _).trans (max_le h hδ'),
             fun h => (qp_nonarch u δ).trans (max_le h hδ')⟩
          by_cases h : ‖u‖ ≤ (2 : ℝ)⁻¹
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (mt hiff.mp h), if_neg h]
        · dsimp only; rw [he₁_ev]
          have hu' : (1 : ℝ) < ‖u‖ := by simpa using hu
          exact if_neg (not_le.mpr (by linarith))
      rw [bruhatInt_eq ⟨e₁, he₁_ker⟩ hc, rawQpInt]
      simp only [show 1 + 0 = 1 from rfl, pow_one, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, he₁_ev]
      simp only [Nat.cast_zero, mul_zero, norm_zero, Nat.cast_one, mul_one, neg_zero, zpow_zero, norm_one]
      rw [if_pos (by norm_num : (0 : ℝ) ≤ 2⁻¹), if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 2⁻¹))]
      norm_num
    -- Functional `Φ : Vs s₀ → ℂ` on `kerEv1` scaled so `Φ(e₁) = 1`, killing `nCoinv ⊤`.
    have mod_ker : ∀ (y : Vs s₀) (hy : y ∈ kerEv1 s₀),
        y - (2 * bruhatInt s₀ ⟨y, hy⟩) • e₁ ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) := by
      intro y hy
      have hsub_ker : y - (2 * bruhatInt s₀ ⟨y, hy⟩) • e₁ ∈ kerEv1 s₀ :=
        (kerEv1 s₀).sub_mem hy ((kerEv1 s₀).smul_mem _ he₁_ker)
      refine kerEv1_mem_nCoinv_of_int_zero ⟨_, hsub_ker⟩ ?_
      let yk : kerEv1 s₀ := ⟨y, hy⟩
      let ek : kerEv1 s₀ := ⟨e₁, he₁_ker⟩
      let ck : ℂ := 2 * bruhatInt s₀ yk
      have hlin : bruhatInt s₀ (yk - ck • ek) = bruhatInt s₀ yk - ck * bruhatInt s₀ ek := by
        rw [map_sub (bruhatInt s₀), map_smul (bruhatInt s₀), smul_eq_mul]
      change bruhatInt s₀ (yk - ck • ek) = 0
      rw [hlin]; change bruhatInt s₀ yk - (2 * bruhatInt s₀ yk) * bruhatInt s₀ ⟨e₁, he₁_ker⟩ = 0
      rw [he₁_int]; ring
    -- Project `nCoinv ⊤` onto `W` and `Wp`: if `w ∈ W`, `u ∈ Wp`, and `w + u ∈ nCoinv ⊤`,
    -- then `w ∈ nCoinv W ≤ nCoinv ⊤` and `u ∈ nCoinv Wp ≤ nCoinv ⊤`!
    have nCoinv_proj : ∀ z ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)),
        ∃ w ∈ W, ∃ u ∈ Wp, z = w + u ∧
          w ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) ∧ u ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) := by
      intro z hz
      refine Submodule.span_induction
        (p := fun z _ => ∃ w ∈ W, ∃ u ∈ Wp, z = w + u ∧
          w ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) ∧ u ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)))
        ?_ ⟨0, W.zero_mem, 0, Wp.zero_mem, (add_zero 0).symm, (nCoinv ⊤).zero_mem, (nCoinv ⊤).zero_mem⟩
        (fun x y _ _ ⟨wx, hwx, ux, hux, hx, hwxN, huxN⟩ ⟨wy, hwy, uy, huy, hy, hwyN, huyN⟩ =>
          ⟨wx + wy, W.add_mem hwx hwy, ux + uy, Wp.add_mem hux huy,
           by rw [hx, hy]; abel, (nCoinv ⊤).add_mem hwxN hwyN, (nCoinv ⊤).add_mem huxN huyN⟩)
        (fun c x _ ⟨wx, hwx, ux, hux, hx, hwxN, huxN⟩ =>
          ⟨c • wx, W.smul_mem c hwx, c • ux, Wp.smul_mem c hux,
           by rw [hx, smul_add], (nCoinv ⊤).smul_mem c hwxN, (nCoinv ⊤).smul_mem c huxN⟩) hz
      rintro _ ⟨v, x, _, rfl⟩
      obtain ⟨wx, hwx, ux, hux, rfl⟩ := hspan x
      refine ⟨πs s₀ (upperMat v) wx - wx, W.sub_mem (hW _ wx hwx) hwx,
              πs s₀ (upperMat v) ux - ux, Wp.sub_mem (hWp _ ux hux) hux,
              by rw [map_add]; abel,
              Submodule.subset_span ⟨v, wx, trivial, rfl⟩,
              Submodule.subset_span ⟨v, ux, trivial, rfl⟩⟩
    have proj_mem_nCoinv : ∀ {w u : Vs s₀}, w ∈ W → u ∈ Wp →
        w + u ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) →
        w ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) ∧ u ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) := by
      intro w u hw hu hsum
      obtain ⟨w', hw', u', hu', heq, hw'N, hu'N⟩ := nCoinv_proj (w + u) hsum
      have hdiff : w - w' ∈ W ⊓ Wp := ⟨W.sub_mem hw hw', by
        have : w - w' = u' - u := by calc w - w' = (w + u) - u - w' := by abel
            _ = (w' + u') - u - w' := by rw [heq]
            _ = u' - u := by abel
        rw [this]; exact Wp.sub_mem hu' hu⟩
      rw [hdisj, Submodule.mem_bot] at hdiff
      have hww : w = w' := sub_eq_zero.mp hdiff
      have huu : u = u' := add_left_cancel (hww ▸ heq)
      exact ⟨hww ▸ hw'N, huu ▸ hu'N⟩
    -- Decompose `e₁ = eW + eP` with `eW ∈ W, eP ∈ Wp`.
    -- Look at `y_W := π(t₂) fW - α₁ • fW ∈ W ∩ kerEv1` and `y_P := π(t₂) fP - α₁ • fP ∈ Wp ∩ kerEv1`!
    have ht2_ev1 : ∀ f : Vs s₀, (πs s₀ (diagMat twoUnit) f).1 1 = α₁ * f.1 1 := fun f => by
      change f.1 (1 * diagMat twoUnit) = _
      rw [one_mul, diagMat, show borelMatrix 2 twoUnit 0 = borelMatrix 2 twoUnit 0 * 1 from
        (mul_one _).symm, f.2.1]
      have : ‖(twoUnit : ℚ_[2])‖ = (2 : ℝ)⁻¹ := norm_two_qp
      rw [this]; rfl
    -- Consider `fP - fW ∈ kerEv1`: `fP - fW ≡ c • e₁ (mod nCoinv ⊤)`.
    -- Claim: `c ≠ 0`! If `c = 0`, then `(-fW) + fP ∈ nCoinv ⊤`, so `fP ∈ nCoinv ⊤ ≤ kerEv1`, contradicting `fP 1 = 1`!
    have hdiff_ker : fP - fW ∈ kerEv1 s₀ := by change fP.1 1 - fW.1 1 = 0; rw [hfP1, hfW1, sub_self]
    set c : ℂ := 2 * bruhatInt s₀ ⟨fP - fW, hdiff_ker⟩
    have hmod_diff : (fP - fW) - c • e₁ ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) := mod_ker _ hdiff_ker
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul, sub_zero, sub_eq_add_neg, add_comm] at hmod_diff
      have hfPN := (proj_mem_nCoinv (W.neg_mem hfW) hfP hmod_diff).2
      have : fP.1 1 = 0 := nCoinv_le_kerEv1 s₀ hfPN
      rw [hfP1] at this; exact one_ne_zero this
    -- Hence `e₁ ≡ c⁻¹ • fP - c⁻¹ • fW (mod nCoinv ⊤)`!
    -- For `yW = π(t₂) fW - α₁ • fW ∈ W ∩ kerEv1`: write `yW ≡ dW • e₁ ≡ (dW*c⁻¹) • fP - (dW*c⁻¹) • fW (mod nCoinv ⊤)`,
    -- so `(yW + (dW*c⁻¹)•fW) + (-(dW*c⁻¹)•fP) ∈ nCoinv ⊤`, forcing `-(dW*c⁻¹)•fP ∈ nCoinv ⊤ ≤ kerEv1`,
    -- so `dW = 0`, i.e. `yW ∈ nCoinv ⊤`! By exact symmetry `yP ∈ nCoinv ⊤`!
    have hyW_ker : πs s₀ (diagMat twoUnit) fW - α₁ • fW ∈ kerEv1 s₀ := by
      change (πs s₀ (diagMat twoUnit) fW).1 1 - α₁ * fW.1 1 = 0; rw [ht2_ev1, sub_self]
    have hyW_N : πs s₀ (diagMat twoUnit) fW - α₁ • fW ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) := by
      set yW := πs s₀ (diagMat twoUnit) fW - α₁ • fW
      set d := 2 * bruhatInt s₀ ⟨yW, hyW_ker⟩
      have hm1 : yW - d • e₁ ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) := mod_ker yW hyW_ker
      have hm2 : (yW + (d * c⁻¹) • fW) + (-(d * c⁻¹) • fP) ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) := by
        have := (nCoinv ⊤).add_mem hm1 ((nCoinv ⊤).smul_mem (-(d * c⁻¹)) hmod_diff)
        have hlin : (yW - d • e₁) + -(d * c⁻¹) • (fP - fW - c • e₁) =
            (yW + (d * c⁻¹) • fW) + -(d * c⁻¹) • fP := by
          have hdc : (-(d * c⁻¹)) • (c • e₁) = -(d • e₁) := by
            rw [smul_smul, neg_mul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one, neg_smul]
          rw [smul_sub, smul_sub, hdc, neg_smul, neg_smul]
          abel
        rwa [← hlin]
      have hP := (proj_mem_nCoinv
        (W.add_mem (W.sub_mem (hW _ fW hfW) (W.smul_mem _ hfW)) (W.smul_mem _ hfW))
        (Wp.smul_mem _ hfP) hm2).2
      have h0 : (-(d * c⁻¹) • fP).1 1 = 0 := nCoinv_le_kerEv1 s₀ hP
      change -(d * c⁻¹) * fP.1 1 = 0 at h0
      rw [hfP1, mul_one, neg_eq_zero, mul_eq_zero] at h0
      have hd0 : d = 0 := h0.resolve_right (inv_ne_zero hc_ne)
      simpa [hd0] using hm1
    have hyP_ker : πs s₀ (diagMat twoUnit) fP - α₁ • fP ∈ kerEv1 s₀ := by
      change (πs s₀ (diagMat twoUnit) fP).1 1 - α₁ * fP.1 1 = 0; rw [ht2_ev1, sub_self]
    have hyP_N : πs s₀ (diagMat twoUnit) fP - α₁ • fP ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) := by
      set yP := πs s₀ (diagMat twoUnit) fP - α₁ • fP
      set d := 2 * bruhatInt s₀ ⟨yP, hyP_ker⟩
      have hm1 : yP - d • e₁ ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) := mod_ker yP hyP_ker
      have hm2 : ((d * c⁻¹) • fW) + (yP - (d * c⁻¹) • fP) ∈ nCoinv (⊤ : Submodule ℂ (Vs s₀)) := by
        have := (nCoinv ⊤).add_mem hm1 ((nCoinv ⊤).smul_mem (-(d * c⁻¹)) hmod_diff)
        have hlin : (yP - d • e₁) + -(d * c⁻¹) • (fP - fW - c • e₁) =
            (d * c⁻¹) • fW + (yP - (d * c⁻¹) • fP) := by
          have hdc : (-(d * c⁻¹)) • (c • e₁) = -(d • e₁) := by
            rw [smul_smul, neg_mul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one, neg_smul]
          rw [smul_sub, smul_sub, hdc, neg_smul, neg_smul]
          abel
        rwa [← hlin]
      have hW' := (proj_mem_nCoinv (W.smul_mem _ hfW)
        (Wp.sub_mem (Wp.sub_mem (hWp _ fP hfP) (Wp.smul_mem _ hfP)) (Wp.smul_mem _ hfP)) hm2).1
      have h0 : ((d * c⁻¹) • fW).1 1 = 0 := nCoinv_le_kerEv1 s₀ hW'
      change (d * c⁻¹) * fW.1 1 = 0 at h0
      rw [hfW1, mul_one, mul_eq_zero] at h0
      have hd0 : d = 0 := h0.resolve_right (inv_ne_zero hc_ne)
      simpa [hd0] using hm1
    -- Therefore `z := fP - fW ∈ kerEv1` has `bruhatInt z = c / 2 ≠ 0`, yet `π(t₂) z - α₁ • z ∈ nCoinv ⊤`!
    have hz_N : πs s₀ (diagMat twoUnit) (fP - fW) - α₁ • (fP - fW) ∈
        nCoinv (⊤ : Submodule ℂ (Vs s₀)) := by
      have := (nCoinv ⊤).sub_mem hyP_N hyW_N
      have hlin : (πs s₀ (diagMat twoUnit) fP - α₁ • fP) -
          (πs s₀ (diagMat twoUnit) fW - α₁ • fW) =
          πs s₀ (diagMat twoUnit) (fP - fW) - α₁ • (fP - fW) := by
        rw [map_sub, smul_sub]; abel
      rwa [hlin] at this
    have hint0 := bruhatInt_vanishes_on_nCoinv s₀ _ hz_N
    have htz_ker : πs s₀ (diagMat twoUnit) (fP - fW) ∈ kerEv1 s₀ := by
      change (πs s₀ (diagMat twoUnit) (fP - fW)).1 1 = 0
      rw [ht2_ev1, show (fP - fW).1 1 = 0 from hdiff_ker, mul_zero]
    let ak : kerEv1 s₀ := ⟨πs s₀ (diagMat twoUnit) (fP - fW), htz_ker⟩
    let bk : kerEv1 s₀ := ⟨fP - fW, hdiff_ker⟩
    have hint0' : bruhatInt s₀ (ak - α₁ • bk) = 0 := hint0
    have hlin : bruhatInt s₀ (ak - α₁ • bk) = bruhatInt s₀ ak - α₁ * bruhatInt s₀ bk := by
      rw [map_sub (bruhatInt s₀), map_smul (bruhatInt s₀), smul_eq_mul]
    have hdiag_eq : bruhatInt s₀ ak = α₂ * bruhatInt s₀ bk := bruhatInt_diag_two bk
    rw [hlin, hdiag_eq, ← sub_mul] at hint0'
    have hint_ne : bruhatInt s₀ ⟨fP - fW, hdiff_ker⟩ ≠ 0 := fun h0 =>
      hc_ne (by simp [c, h0])
    exact α₁_ne_α₂ (sub_eq_zero.mp ((mul_eq_zero.mp hint0').resolve_right hint_ne)).symm

theorem disproof_main :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (s : ℂ),
      IsUnitarySphericalParam s →
      IsIrreducibleRep (sphericalSeriesRep p s) →
      IsUnitarizableRep (sphericalSeriesRep p s) →
      IsAdmissibleSpherical (sphericalSeriesRep p s) →
      ∀ K₀ : Subgroup (SL2Qp p),
        IsModularSubgroup p K₀ →
        Module.finrank ℂ (fixedSubspace (sphericalSeriesRep p s) K₀) =
          K₀.relIndex (maxCompact p)) := by
  intro h
  have heq := @h 2 instFactPrimeTwo s₀ (Or.inl s₀_re) irreducible_s₀
    (unitarizable_of_re_zero s₀_re) (admissible_and_spherical s₀) (Kn 1) K1_isModular
  rw [finrank_fixed_K1 s₀, relIndex_K1_eq_six] at heq
  norm_num at heq

end

end OMA.P_mo_321695

/-- Disproof of MathOverflow 321695. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321695.main) :=
  OMA.P_mo_321695.disproof_main
