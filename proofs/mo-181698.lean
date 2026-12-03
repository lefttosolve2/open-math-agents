import OMAStatements.S_mo_181698
import Mathlib
namespace OMA.W242

open Real MeasureTheory Set Filter Topology

noncomputable def S (n : ℕ) (β : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (β ^ 2 / 2) ^ j / (j.factorial : ℝ)

lemma S_le_exp (n : ℕ) (β : ℝ) : S n β ≤ exp (β ^ 2 / 2) :=
  Real.sum_le_exp_of_nonneg (by positivity) _

lemma S_nonneg (n : ℕ) (β : ℝ) : 0 ≤ S n β :=
  Finset.sum_nonneg (fun j _ => by positivity)

lemma S_succ (n : ℕ) (β : ℝ) :
    S (n + 1) β = S n β + (β ^ 2 / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  unfold S; rw [Finset.sum_range_succ]

lemma hasDeriv_G (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => -(exp (-(t ^ 2 / 2)) * S n t))
      (t * exp (-(t ^ 2 / 2)) * (t ^ 2 / 2) ^ n / (n.factorial : ℝ)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-t) t := by
    have := (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))
    have e : (fun t : ℝ => -(t ^ 2 / 2)) = fun y => -(1 / 2 : ℝ) * y ^ 2 := by
      funext y; ring
    rw [e]
    exact this.congr_deriv (by norm_num; ring)
  have hE : HasDerivAt (fun t : ℝ => exp (-(t ^ 2 / 2))) (exp (-(t ^ 2 / 2)) * (-t)) t := h1.exp
  induction n with
  | zero =>
    have : (fun t => -(exp (-(t ^ 2 / 2)) * S 0 t)) = fun t => -(exp (-(t ^ 2 / 2))) := by
      funext t; simp [S]
    rw [this]
    exact hE.neg.congr_deriv (by simp; ring)
  | succ m ih =>
    have hq : HasDerivAt (fun t : ℝ => (t ^ 2 / 2) ^ (m + 1) / ((m + 1).factorial : ℝ))
        ((m + 1 : ℕ) * (t ^ 2 / 2) ^ m * t / ((m + 1).factorial : ℝ)) t := by
      have h := (((hasDerivAt_pow 2 t).div_const 2).pow (m + 1)).div_const ((m + 1).factorial : ℝ)
      exact h.congr_deriv (by simp only [Nat.add_sub_cancel]; norm_num)
    have h3 : HasDerivAt (fun t => -(exp (-(t ^ 2 / 2)) * S m t) +
          -(exp (-(t ^ 2 / 2)) * ((t ^ 2 / 2) ^ (m + 1) / ((m + 1).factorial : ℝ))))
        (t * exp (-(t ^ 2 / 2)) * (t ^ 2 / 2) ^ m / (m.factorial : ℝ) +
          -(exp (-(t ^ 2 / 2)) * (-t) * ((t ^ 2 / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) +
            exp (-(t ^ 2 / 2)) * ((m + 1 : ℕ) * (t ^ 2 / 2) ^ m * t / ((m + 1).factorial : ℝ))))
        t := ih.add (hE.mul hq).neg
    have hfun : (fun t => -(exp (-(t ^ 2 / 2)) * S (m + 1) t)) =
        fun t => -(exp (-(t ^ 2 / 2)) * S m t) +
          -(exp (-(t ^ 2 / 2)) * ((t ^ 2 / 2) ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
      funext t; rw [S_succ]; ring
    rw [hfun]
    refine h3.congr_deriv ?_
    rw [Nat.factorial_succ]; push_cast
    have hf : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma tendsto_G (n : ℕ) : Tendsto (fun t => -(exp (-(t ^ 2 / 2)) * S n t)) atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_div_const (by norm_num)
  have h : Tendsto (fun t => exp (-(t ^ 2 / 2)) * S n t) atTop (𝓝 0) := by
    unfold S
    simp_rw [Finset.mul_sum]
    rw [show (0 : ℝ) = ∑ j ∈ Finset.range (n + 1), (0 : ℝ) by simp]
    apply tendsto_finsetSum
    intro j _
    have := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hu).div_const (j.factorial : ℝ)
    rw [zero_div] at this
    refine this.congr (fun t => ?_)
    simp only [Function.comp]; ring
  simpa using h.neg

lemma incGamma (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    IntegrableOn (fun t => t * exp (-(t ^ 2 / 2)) * (t ^ 2 / 2) ^ n / (n.factorial : ℝ)) (Ioi β) ∧
    ∫ t in Ioi β, t * exp (-(t ^ 2 / 2)) * (t ^ 2 / 2) ^ n / (n.factorial : ℝ)
      = exp (-(β ^ 2 / 2)) * S n β := by
  have hd : ∀ x ∈ Ici β, HasDerivAt (fun t => -(exp (-(t ^ 2 / 2)) * S n t))
      (x * exp (-(x ^ 2 / 2)) * (x ^ 2 / 2) ^ n / (n.factorial : ℝ)) x :=
    fun x _ => hasDeriv_G n x
  have hpos : ∀ x ∈ Ioi β, 0 ≤ x * exp (-(x ^ 2 / 2)) * (x ^ 2 / 2) ^ n / (n.factorial : ℝ) := by
    intro x hx
    have : 0 ≤ x := le_trans hβ (le_of_lt hx)
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos (tendsto_G n), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos (tendsto_G n)]
  ring

end OMA.W242
namespace OMA.W242

open Real MeasureTheory Set Filter Topology

lemma eS_le_one (n : ℕ) (β : ℝ) : exp (-(β ^ 2 / 2)) * S n β ≤ 1 := by
  calc exp (-(β ^ 2 / 2)) * S n β ≤ exp (-(β ^ 2 / 2)) * exp (β ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (S_le_exp n β) (exp_pos _).le
    _ = 1 := by rw [← exp_add]; simp

lemma Qseries (α β : ℝ) (hβ : 0 ≤ β) :
    HasSum (fun n : ℕ => exp (-(α ^ 2 / 2)) * ((α ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
        (exp (-(β ^ 2 / 2)) * S n β))
      (∫ t in Ioi β, t * exp (-(t ^ 2 + α ^ 2) / 2) *
        ∑' n : ℕ, (α * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) := by
  set c : ℕ → ℝ := fun n => exp (-(α ^ 2 / 2)) * ((α ^ 2 / 2) ^ n / (n.factorial : ℝ)) with hc
  set φ : ℕ → ℝ → ℝ := fun n t => t * exp (-(t ^ 2 / 2)) * (t ^ 2 / 2) ^ n / (n.factorial : ℝ)
    with hφ
  have hpt : (fun t => t * exp (-(t ^ 2 + α ^ 2) / 2) *
        ∑' n : ℕ, (α * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) =
      fun t => ∑' n, c n * φ n t := by
    funext t
    rw [← tsum_mul_left]
    congr 1
    funext n
    have he : exp (-(t ^ 2 + α ^ 2) / 2) = exp (-(α ^ 2 / 2)) * exp (-(t ^ 2 / 2)) := by
      rw [← exp_add]; ring_nf
    rw [he, hc, hφ]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hpt]
  have hint : ∀ n, Integrable (fun t => c n * φ n t) (volume.restrict (Ioi β)) :=
    fun n => (incGamma n β hβ).1.const_mul (c n)
  have hval : ∀ n, ∫ t in Ioi β, c n * φ n t = c n * (exp (-(β ^ 2 / 2)) * S n β) := by
    intro n
    rw [integral_const_mul, (incGamma n β hβ).2]
  have hc0 : ∀ n, 0 ≤ c n := fun n => by rw [hc]; positivity
  have hnorm : ∀ n, ∫ t in Ioi β, ‖c n * φ n t‖ = c n * (exp (-(β ^ 2 / 2)) * S n β) := by
    intro n
    rw [← hval n]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 ≤ t := le_trans hβ (le_of_lt ht)
    have : 0 ≤ φ n t := by rw [hφ]; positivity
    exact Real.norm_of_nonneg (mul_nonneg (hc0 n) this)
  have hsum : Summable (fun n => c n * (exp (-(β ^ 2 / 2)) * S n β)) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hc0 n)
      (mul_nonneg (exp_pos _).le (S_nonneg n β))) (fun n => ?_)
      ((Real.summable_pow_div_factorial (α ^ 2 / 2)).mul_left (exp (-(α ^ 2 / 2))))
    calc c n * (exp (-(β ^ 2 / 2)) * S n β) ≤ c n * 1 :=
          mul_le_mul_of_nonneg_left (eS_le_one n β) (hc0 n)
      _ = exp (-(α ^ 2 / 2)) * ((α ^ 2 / 2) ^ n / (n.factorial : ℝ)) := by rw [hc]; ring
  have key := hasSum_integral_of_summable_integral_norm hint (by simpa only [hnorm] using hsum)
  simp only [hval] at key
  exact key

end OMA.W242
namespace OMA.W242

open Real MeasureTheory Set Filter Topology

noncomputable def Kc (b c : ℝ) (n j : ℕ) : ℝ :=
  (b ^ 2 / 2) ^ n / (n.factorial : ℝ) * ((c ^ 2 / 2) ^ j / (j.factorial : ℝ))

noncomputable def Fn (A b c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), Kc b c n j * ((x ^ 2) ^ (n + j) * exp (-A * x ^ 2))

noncomputable def Gm (A : ℝ) (m : ℕ) : ℝ :=
  A ^ (-(2 * (m : ℝ) + 1) / 2) * (1 / 2) * Gamma ((2 * (m : ℝ) + 1) / 2)

lemma gauss (A : ℝ) (hA : 0 < A) (m : ℕ) :
    IntegrableOn (fun x : ℝ => (x ^ 2) ^ m * exp (-A * x ^ 2)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), (x ^ 2) ^ m * exp (-A * x ^ 2) = Gm A m := by
  have hfun : (fun x : ℝ => (x ^ 2) ^ m * exp (-A * x ^ 2)) =
      fun x : ℝ => x ^ (((2 * m : ℕ) : ℝ)) * exp (-A * x ^ (2 : ℝ)) := by
    funext x
    rw [Real.rpow_natCast, Real.rpow_two, ← pow_mul]
  have hq : (-1 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨?_, ?_⟩
  · rw [hfun]
    have := integrableOn_rpow_mul_exp_neg_mul_sq hA hq
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_two]
  · rw [hfun, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hq hA, Gm]
    push_cast
    ring_nf

lemma Fn_eq (a b c : ℝ) (n : ℕ) (x : ℝ) :
    exp (-a * x ^ 2) * (exp (-((b * x) ^ 2 / 2)) * (((b * x) ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
      (exp (-((c * x) ^ 2 / 2)) * S n (c * x))) = Fn (a + (b ^ 2 + c ^ 2) / 2) b c n x := by
  unfold Fn S Kc
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have he : exp (-(a + (b ^ 2 + c ^ 2) / 2) * x ^ 2) =
      exp (-a * x ^ 2) * exp (-((b * x) ^ 2 / 2)) * exp (-((c * x) ^ 2 / 2)) := by
    rw [← exp_add, ← exp_add]; ring_nf
  rw [he]
  ring

lemma Fn_nonneg (A b c : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ Fn A b c n x := by
  unfold Fn Kc
  exact Finset.sum_nonneg (fun j _ => by positivity)

lemma Fn_int (A b c : ℝ) (hA : 0 < A) (n : ℕ) :
    IntegrableOn (Fn A b c n) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), Fn A b c n x =
      ∑ j ∈ Finset.range (n + 1), Kc b c n j * Gm A (n + j) := by
  have hi : ∀ j ∈ Finset.range (n + 1), Integrable
      (fun x => Kc b c n j * ((x ^ 2) ^ (n + j) * exp (-A * x ^ 2))) (volume.restrict (Ioi 0)) :=
    fun j _ => (gauss A hA (n + j)).1.const_mul _
  refine ⟨?_, ?_⟩
  · have := integrable_finsetSum (Finset.range (n + 1)) hi
    refine this.congr (Eventually.of_forall (fun x => ?_))
    simp [Fn]
  · unfold Fn
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, (gauss A hA (n + j)).2]

lemma psum_le (a b c : ℝ) (N : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.range N, Fn (a + (b ^ 2 + c ^ 2) / 2) b c n x ≤ exp (-a * x ^ 2) := by
  simp_rw [← Fn_eq]
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (exp_pos _).le ?_
  calc ∑ n ∈ Finset.range N, exp (-((b * x) ^ 2 / 2)) * (((b * x) ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
        (exp (-((c * x) ^ 2 / 2)) * S n (c * x))
      ≤ ∑ n ∈ Finset.range N, exp (-((b * x) ^ 2 / 2)) * (((b * x) ^ 2 / 2) ^ n / (n.factorial : ℝ)) := by
        refine Finset.sum_le_sum (fun n _ => ?_)
        exact mul_le_of_le_one_right (by positivity) (eS_le_one n (c * x))
    _ = exp (-((b * x) ^ 2 / 2)) * ∑ n ∈ Finset.range N, ((b * x) ^ 2 / 2) ^ n / (n.factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ exp (-((b * x) ^ 2 / 2)) * exp ((b * x) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (exp_pos _).le
    _ = 1 := by rw [← exp_add]; simp

lemma term_eq (a b c : ℝ) (hA : 0 < a + (b ^ 2 + c ^ 2) / 2) (k l : ℕ) :
    b ^ (2 * k + 2 * l) * c ^ (2 * l)
              * Real.Gamma (1 / 2 + (k : ℝ) + 2 * (l : ℝ)) /
            ((2 : ℝ) ^ (k + 2 * l + 1) * (l.factorial : ℝ)
              * Real.Gamma ((l : ℝ) + (k : ℝ) + 1)
              * (a + (b ^ 2 + c ^ 2) / 2) ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)))
      = Kc b c (k + l) l * Gm (a + (b ^ 2 + c ^ 2) / 2) (k + l + l) := by
  set A := a + (b ^ 2 + c ^ 2) / 2 with hAdef
  unfold Kc Gm
  have h1 : Real.Gamma ((l : ℝ) + (k : ℝ) + 1) = ((k + l).factorial : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]; push_cast; ring_nf
  have h2 : Real.Gamma ((2 * ((k + l + l : ℕ) : ℝ) + 1) / 2) =
      Real.Gamma (1 / 2 + (k : ℝ) + 2 * (l : ℝ)) := by
    congr 1; push_cast; ring
  have h3 : A ^ (-(2 * ((k + l + l : ℕ) : ℝ) + 1) / 2) =
      (A ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)))⁻¹ := by
    rw [← Real.rpow_neg hA.le]; congr 1; push_cast; ring
  rw [h1, h2, h3]
  simp only [div_pow]
  have hp : 0 < A ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)) := Real.rpow_pos_of_pos hA _
  have hf1 : ((k + l).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : (l.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end OMA.W242
namespace OMA.W242

lemma reindex (T : ℕ × ℕ → ℝ) (R : ℕ → ℝ) (L : ℝ) (hT0 : ∀ p, 0 ≤ T p)
    (hRT : ∀ n, R n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, T p) (hR : HasSum R L) : HasSum T L := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hfib : ∀ n, ∑' y : (Finset.HasAntidiagonal.antidiagonal n), (T ∘ e) ⟨n, y⟩ = R n := by
    intro n
    rw [hRT n, ← Finset.tsum_subtype]
    rfl
  have hs : Summable (T ∘ e) := by
    refine (summable_sigma_of_nonneg (f := T ∘ e) (fun _ => hT0 _)).mpr ⟨fun n => Summable.of_finite, ?_⟩
    simpa only [hfib] using hR.summable
  have hT : Summable T := e.summable_iff.mp hs
  have : ∑' p, T p = L := by
    rw [← e.tsum_eq, ← hR.tsum_eq]
    have := hs.tsum_sigma
    simp only [Function.comp] at this hfib
    rw [this]
    exact tsum_congr hfib
  exact this ▸ hT.hasSum

end OMA.W242

open Real MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_181698.main := by
  intro a b c ha hb hc I₀ Q₁
  have hA : 0 < a + (b ^ 2 + c ^ 2) / 2 := by positivity
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), exp (-a * x ^ 2) * Q₁ (b * x) (c * x) =
      ∑' n, OMA.W242.Fn (a + (b ^ 2 + c ^ 2) / 2) b c n x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hq := OMA.W242.Qseries (b * x) (c * x) (mul_nonneg hc.le hx0.le)
    have hQ : Q₁ (b * x) (c * x) = ∑' n : ℕ, exp (-((b * x) ^ 2 / 2)) *
        (((b * x) ^ 2 / 2) ^ n / (n.factorial : ℝ)) *
        (exp (-((c * x) ^ 2 / 2)) * OMA.W242.S n (c * x)) := hq.tsum_eq.symm
    rw [hQ, ← tsum_mul_left]
    exact tsum_congr (fun n => OMA.W242.Fn_eq a b c n x)
  have hLHS := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hpt
  rw [hLHS]
  have hint := fun n => (OMA.W242.Fn_int (a + (b ^ 2 + c ^ 2) / 2) b c hA n).1
  have hval := fun n => (OMA.W242.Fn_int (a + (b ^ 2 + c ^ 2) / 2) b c hA n).2
  have hnorm : ∀ n, ∫ x in Set.Ioi (0 : ℝ), ‖OMA.W242.Fn (a + (b ^ 2 + c ^ 2) / 2) b c n x‖ =
      ∫ x in Set.Ioi (0 : ℝ), OMA.W242.Fn (a + (b ^ 2 + c ^ 2) / 2) b c n x := by
    intro n
    congr 1
    funext x
    exact Real.norm_of_nonneg (OMA.W242.Fn_nonneg _ b c n x)
  have hR0 : ∀ n, 0 ≤ ∫ x in Set.Ioi (0 : ℝ), OMA.W242.Fn (a + (b ^ 2 + c ^ 2) / 2) b c n x :=
    fun n => setIntegral_nonneg measurableSet_Ioi (fun x _ => OMA.W242.Fn_nonneg _ b c n x)
  have hRsum : Summable (fun n => ∫ x in Set.Ioi (0 : ℝ),
      OMA.W242.Fn (a + (b ^ 2 + c ^ 2) / 2) b c n x) := by
    refine summable_of_sum_range_le hR0 (c := ∫ x in Set.Ioi (0 : ℝ), exp (-a * x ^ 2)) (fun N => ?_)
    rw [← integral_finsetSum _ (fun n _ => hint n)]
    exact setIntegral_mono (integrable_finsetSum _ (fun n _ => hint n))
      (integrable_exp_neg_mul_sq ha).integrableOn (fun x => by
        simpa only [Finset.sum_apply] using OMA.W242.psum_le a b c N x)
  have hR := hasSum_integral_of_summable_integral_norm hint (by simpa only [hnorm] using hRsum)
  simp only [hval] at hR
  refine OMA.W242.reindex _ _ _ ?_ ?_ hR
  · intro p
    simp only
    rw [OMA.W242.term_eq a b c hA p.1 p.2]
    unfold OMA.W242.Kc OMA.W242.Gm
    have : 0 ≤ Gamma ((2 * ((p.1 + p.2 + p.2 : ℕ) : ℝ) + 1) / 2) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have : 0 ≤ (a + (b ^ 2 + c ^ 2) / 2) ^ (-(2 * ((p.1 + p.2 + p.2 : ℕ) : ℝ) + 1) / 2) :=
      Real.rpow_nonneg hA.le _
    positivity
  · intro n
    simp only
    rw [Finset.sum_congr rfl (fun (p : ℕ × ℕ) _ => OMA.W242.term_eq a b c hA p.1 p.2)]
    have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        OMA.W242.Kc b c (p.1 + p.2) p.2 * OMA.W242.Gm (a + (b ^ 2 + c ^ 2) / 2) (p.1 + p.2 + p.2) =
        (fun q : ℕ × ℕ => OMA.W242.Kc b c n q.1 * OMA.W242.Gm (a + (b ^ 2 + c ^ 2) / 2) (n + q.1))
          p.swap := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Prod.fst_swap]
      rw [hp]
    rw [Finset.sum_congr rfl h1, Finset.Nat.sum_antidiagonal_swap
      (f := fun q : ℕ × ℕ => OMA.W242.Kc b c n q.1 * OMA.W242.Gm (a + (b ^ 2 + c ^ 2) / 2) (n + q.1)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
