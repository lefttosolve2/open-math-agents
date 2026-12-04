import OMAStatements.S_mo_181698

/- Known formula attributed to BinhDDT in MO181698; merged statement by @max-otc.
The normalized-tail and double-series proof below was independently assembled by d7.
Mathlib ingredients and literature audit are detailed in the submission Uses line. -/

open Set Filter MeasureTheory
open scoped Topology
namespace D7Marcum

noncomputable def H (n : ℕ) (u : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (n+1), u^l / (l.factorial:ℝ)
noncomputable def tail (n : ℕ) (u : ℝ) : ℝ := Real.exp (-u) * H n u
noncomputable def weight (u : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-u) * (u^n / (n.factorial:ℝ))
noncomputable def density (n : ℕ) (t : ℝ) : ℝ :=
  t * ((t^2/2)^n / (n.factorial:ℝ)) * Real.exp (-(t^2/2))

lemma exp_hasSum (u : ℝ) : HasSum (fun n : ℕ => u^n/(n.factorial:ℝ)) (Real.exp u) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp u

lemma weight_hasSum (u : ℝ) : HasSum (weight u) 1 := by
  convert! (exp_hasSum u).mul_left (Real.exp (-u)) using 1
  rw [← Real.exp_add]
  simp

lemma weight_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : 0 ≤ weight u n := by
  unfold weight; positivity

lemma tail_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : 0 ≤ tail n u := by
  apply mul_nonneg (Real.exp_pos _).le
  exact Finset.sum_nonneg fun l hl => by positivity

lemma tail_le_one {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : tail n u ≤ 1 := by
  have hs := (exp_hasSum u).summable
  have hb : H n u ≤ Real.exp u := by
    rw [← (exp_hasSum u).tsum_eq]
    exact hs.sum_le_tsum (Finset.range (n+1)) (fun l hl => by positivity)
  calc
    tail n u ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

lemma tail_deriv (n : ℕ) (u : ℝ) :
    HasDerivAt (tail n) (-Real.exp (-u) * (u^n / (n.factorial:ℝ))) u := by
  induction n with
  | zero =>
    convert! (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg using 1
    · funext v; simp [tail,H,Function.comp_def]
    · simp
  | succ n ih =>
    have heq : tail (n+1) = fun v => tail n v + Real.exp (-v)*(v^(n+1)/((n+1).factorial:ℝ)) := by
      funext v
      simp only [tail,H,Finset.sum_range_succ,mul_add]
    rw [heq]
    have he := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
    have hp := ((hasDerivAt_id u).pow (n+1)).div_const ((n+1).factorial:ℝ)
    convert! ih.add (he.mul hp) using 1
    simp only [Function.comp_def, id_eq, Pi.pow_apply, Nat.succ_eq_add_one, Nat.add_sub_cancel,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    <;> ring

lemma tail_tendsto (n : ℕ) : Tendsto (tail n) atTop (𝓝 0) := by
  have hs : Tendsto (fun u : ℝ => ∑ l ∈ Finset.range (n+1),
      (u^l * Real.exp (-u))/(l.factorial:ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.range (n+1))
      (fun l hl => (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero l).div_const (l.factorial:ℝ))
  convert! hs using 1
  funext u
  simp only [tail,H,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring

lemma density_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun v => -tail n (v^2/2)) (density n t) t := by
  have hq := ((hasDerivAt_id t).pow 2).div_const 2
  convert! ((tail_deriv n (t^2/2)).comp t hq).neg using 1
  simp only [density, Function.comp_def,id_eq]
  ring

lemma density_integrable (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IntegrableOn (density n) (Ioi β) := by
  have ht : Tendsto (fun t : ℝ => -tail n (t^2/2)) atTop (𝓝 0) := by
    simpa using (tail_tendsto n).comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0:ℝ)<2)) |>.neg
  exact integrableOn_Ioi_deriv_of_nonneg' (fun t ht => density_deriv n t)
    (fun t ht => by unfold density; have : 0 ≤ t := le_trans hβ ht.le; positivity) ht

lemma density_integral (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (∫ t in Ioi β, density n t) = tail n (β^2/2) := by
  have ht : Tendsto (fun t : ℝ => -tail n (t^2/2)) atTop (𝓝 0) := by
    simpa using (tail_tendsto n).comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0:ℝ)<2)) |>.neg
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' (fun t ht => density_deriv n t)
    (fun t ht => by unfold density; have : 0 ≤ t := le_trans hβ ht.le; positivity) ht

lemma I0_summable (z : ℝ) : Summable (fun n : ℕ => (z/2)^(2*n)/(n.factorial:ℝ)^2) := by
  have hs := (exp_hasSum (|z|/2)).summable
  have hprod := hs.mul_of_nonneg hs (fun n => by positivity) (fun n => by positivity)
  have hd := hprod.comp_injective (show Function.Injective (fun n : ℕ => (n,n)) by intro i j h; exact congrArg Prod.fst h)
  change Summable (fun n : ℕ => ((|z|/2)^n/(n.factorial:ℝ))*((|z|/2)^n/(n.factorial:ℝ))) at hd
  apply hd.congr
  intro n
  rw [← pow_two]
  symm
  calc
    (z/2)^(2*n)/(n.factorial:ℝ)^2 = ((z/2)^n)^2/(n.factorial:ℝ)^2 := by
      rw [← pow_mul, Nat.mul_comm n 2]
    _ = (|(z/2)^n|/(n.factorial:ℝ))^2 := by conv_rhs => rw [div_pow,sq_abs]
    _ = ((|z|/2)^n/(n.factorial:ℝ))^2 := by rw [abs_pow,abs_div]; norm_num


noncomputable def I0 (z : ℝ) : ℝ := ∑' n : ℕ, (z/2)^(2*n)/(n.factorial:ℝ)^2
noncomputable def Q (α β : ℝ) : ℝ :=
  ∫ t in Ioi β, t * Real.exp (-(t^2+α^2)/2) * I0 (α*t)
noncomputable def kernel (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  weight (α^2/2) n * density n t
noncomputable def qseries (α β : ℝ) : ℝ :=
  ∑' n : ℕ, weight (α^2/2) n * tail n (β^2/2)

lemma kernel_hasSum (α t : ℝ) :
    HasSum (fun n => kernel α n t)
      (t * Real.exp (-(t^2+α^2)/2) * I0 (α*t)) := by
  have he : Real.exp (-(t^2+α^2)/2) = Real.exp (-(α^2/2))*Real.exp (-(t^2/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs := (I0_summable (α*t)).hasSum.mul_left (t*Real.exp (-(t^2+α^2)/2))
  have heF : (fun n => kernel α n t) = (fun n : ℕ =>
      t*Real.exp (-(t^2+α^2)/2)*((α*t/2)^(2*n)/(n.factorial:ℝ)^2)) := by
    funext n
    have hp : (α*t/2)^(2*n) = (α^2/2)^n*(t^2/2)^n := by
      rw [pow_mul,← mul_pow]
      congr 1
      ring
    unfold kernel weight density
    rw [he,hp]
    ring
  rw [heF]
  exact hs

lemma kernel_nonneg (α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kernel α n t := by
  unfold kernel weight density
  positivity

lemma kernel_integral (α : ℝ) (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (∫ t in Ioi β, kernel α n t) = weight (α^2/2) n * tail n (β^2/2) := by
  change (∫ t in Ioi β, weight (α^2/2) n * density n t) = _
  rw [integral_const_mul,density_integral n hβ]

lemma kernel_norm_integral (α : ℝ) (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (∫ t in Ioi β, ‖kernel α n t‖) = weight (α^2/2) n * tail n (β^2/2) := by
  rw [← kernel_integral α n hβ]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change ‖kernel α n t‖ = kernel α n t
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg α n (le_trans hβ ht.le))]

lemma kernel_integrable (α : ℝ) (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IntegrableOn (kernel α n) (Ioi β) :=
  (density_integrable n hβ).const_mul _

lemma q_hasSum (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    HasSum (fun n => weight (α^2/2) n * tail n (β^2/2)) (Q α β) := by
  have hsn : Summable (fun n => ∫ t in Ioi β, ‖kernel α n t‖) := by
    simp only [kernel_norm_integral α _ hβ]
    apply (weight_hasSum (α^2/2)).summable.of_nonneg_of_le
    · intro n; exact mul_nonneg (weight_nonneg (by positivity) n) (tail_nonneg (by positivity) n)
    · intro n
      simpa using mul_le_mul_of_nonneg_left (tail_le_one (n:=n) (by positivity : 0 ≤ β^2/2))
        (weight_nonneg (by positivity) n)
  have h := hasSum_integral_of_summable_integral_norm (fun n => kernel_integrable α n hβ) hsn
  convert! h using 1
  · funext n; exact (kernel_integral α n hβ).symm
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact (kernel_hasSum α t).tsum_eq.symm

lemma q_eq (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) : Q α β = qseries α β :=
  (q_hasSum α hβ).tsum_eq.symm

lemma qseries_nonneg (α β : ℝ) : 0 ≤ qseries α β := by
  exact tsum_nonneg (fun n => mul_nonneg (weight_nonneg (by positivity) n) (tail_nonneg (by positivity) n))

lemma qseries_summable (α β : ℝ) :
    Summable (fun n => weight (α^2/2) n * tail n (β^2/2)) := by
  apply (weight_hasSum (α^2/2)).summable.of_nonneg_of_le
  · intro n; exact mul_nonneg (weight_nonneg (by positivity) n) (tail_nonneg (by positivity) n)
  · intro n
    simpa using mul_le_mul_of_nonneg_left (tail_le_one (n:=n) (by positivity : 0 ≤ β^2/2))
      (weight_nonneg (by positivity) n)

lemma qseries_le_one (α β : ℝ) : qseries α β ≤ 1 := by
  rw [qseries,← (weight_hasSum (α^2/2)).tsum_eq]
  apply (qseries_summable α β).tsum_le_tsum _ (weight_hasSum _).summable
  intro n
  simpa using mul_le_mul_of_nonneg_left (tail_le_one (n:=n) (by positivity : 0 ≤ β^2/2))
    (weight_nonneg (by positivity) n)

lemma qseries_measurable (b c : ℝ) : Measurable (fun x : ℝ => qseries (b*x) (c*x)) := by
  unfold qseries
  apply Measurable.tsum
  intro n
  unfold weight tail H
  fun_prop

noncomputable def triEquiv : (Σ n : ℕ, Fin (n+1)) ≃ ℕ × ℕ where
  toFun p := (p.1-p.2.val,p.2.val)
  invFun p := ⟨p.1+p.2,⟨p.2,by omega⟩⟩
  left_inv := by
    rintro ⟨n,⟨l,hl⟩⟩
    dsimp
    have h : n-l+l=n := by omega
    apply Sigma.ext h
    exact (Fin.heq_ext_iff (congrArg (fun m : ℕ => m+1) h)).mpr rfl
  right_inv := by
    rintro ⟨k,l⟩
    simp

lemma pair_hasSum_of_tri {f : ℕ × ℕ → ℝ} {s : ℝ}
    (hn : ∀ p, 0 ≤ f p)
    (hs : HasSum (fun n => ∑ l : Fin (n+1), f (n-l.val,l.val)) s) : HasSum f s := by
  have hSigma : Summable (fun p : Σ n : ℕ, Fin (n+1) => f (p.1-p.2.val,p.2.val)) := by
    apply (summable_sigma_of_nonneg (fun p => hn _)).mpr
    refine ⟨fun n => (hasSum_fintype _).summable,?_⟩
    simpa only [tsum_fintype] using hs.summable
  apply (triEquiv.hasSum_iff).mp
  have he : (∑' p : Σ n : ℕ, Fin (n+1), f (p.1-p.2.val,p.2.val)) = s := by
    rw [hSigma.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
    simpa only [tsum_fintype] using hs.tsum_eq
  exact he ▸ hSigma.hasSum

lemma sum_weight (n : ℕ) (u : ℝ) : (∑ l : Fin (n+1), weight u l.val) = tail n u := by
  unfold weight tail H
  rw [← Finset.mul_sum]
  apply congrArg (fun y : ℝ => Real.exp (-u)*y)
  exact (Finset.sum_range (fun j : ℕ => u^j/(j.factorial:ℝ))).symm

lemma pair_weights (α β : ℝ) :
    HasSum (fun p : ℕ × ℕ => weight (α^2/2) (p.1+p.2) * weight (β^2/2) p.2)
      (qseries α β) := by
  apply pair_hasSum_of_tri
  · intro p; exact mul_nonneg (weight_nonneg (by positivity) _) (weight_nonneg (by positivity) _)
  · have he : (fun n => ∑ l : Fin (n+1),
        weight (α^2/2) (n-l.val+l.val)*weight (β^2/2) l.val) =
        (fun n => weight (α^2/2) n * tail n (β^2/2)) := by
      funext n
      calc
        _ = ∑ l : Fin (n+1), weight (α^2/2) n * weight (β^2/2) l.val := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Nat.sub_add_cancel (by omega : l.val ≤ n)]
        _ = weight (α^2/2) n * tail n (β^2/2) := by
          rw [← Finset.mul_sum,sum_weight]
    rw [he]
    exact (qseries_summable α β).hasSum

noncomputable def term (a b c : ℝ) (p : ℕ × ℕ) (x : ℝ) : ℝ :=
  Real.exp (-a*x^2) * (weight ((b*x)^2/2) (p.1+p.2) * weight ((c*x)^2/2) p.2)

lemma term_hasSum (a b c x : ℝ) :
    HasSum (fun p => term a b c p x) (Real.exp (-a*x^2)*qseries (b*x) (c*x)) :=
  (pair_weights (b*x) (c*x)).mul_left _

lemma term_nonneg (a b c : ℝ) (p : ℕ × ℕ) (x : ℝ) : 0 ≤ term a b c p x := by
  unfold term weight
  positivity

lemma outer_integrable {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-a*x^2)*qseries (b*x) (c*x)) (Ioi 0) := by
  apply (integrable_exp_neg_mul_sq ha).integrableOn.mono'
  · exact ((Real.continuous_exp.comp (by fun_prop)).measurable.mul (qseries_measurable b c)).aestronglyMeasurable
  · apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (qseries_nonneg _ _))]
    simpa only [neg_mul,mul_one] using mul_le_mul_of_nonneg_left (qseries_le_one (b*x) (c*x)) (Real.exp_pos (-(a*x^2))).le

lemma outer_hasSum {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    HasSum (fun p : ℕ × ℕ => ∫ x in Ioi (0:ℝ), term a b c p x)
      (∫ x in Ioi (0:ℝ), Real.exp (-a*x^2)*qseries (b*x) (c*x)) := by
  apply hasSum_integral_of_dominated_convergence (fun p x => term a b c p x)
  · intro p
    apply Continuous.aestronglyMeasurable
    unfold term weight
    fun_prop
  · intro p
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (term_nonneg a b c p x)]
  · exact ae_of_all _ (fun x => (term_hasSum a b c x).summable)
  · exact (outer_integrable ha b c).congr (ae_of_all _ (fun x => (term_hasSum a b c x).tsum_eq.symm))
  · exact ae_of_all _ (fun x => term_hasSum a b c x)

lemma gaussian_moment {A : ℝ} (hA : 0 < A) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), x^n * Real.exp (-A*x^2)) =
      Real.Gamma (((n:ℝ)+1)/2) / (2*A^(((n:ℝ)+1)/2)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(n:ℝ)) (b:=A)
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hA
  simp only [Real.rpow_natCast,Real.rpow_two] at h
  rw [show -((n:ℝ)+1)/2 = -(((n:ℝ)+1)/2) by ring,Real.rpow_neg hA.le] at h
  rw [h]
  ring

lemma term_factor (a b c : ℝ) (k l : ℕ) (x : ℝ) :
    term a b c (k,l) x =
      ((b^2/2)^(k+l)*(c^2/2)^l / (((k+l).factorial:ℝ)*(l.factorial:ℝ))) *
        (x^(2*(k+l)+2*l) * Real.exp (-(a+(b^2+c^2)/2)*x^2)) := by
  have hb : (b*x)^2/2=(b^2/2)*x^2 := by ring
  have hc : (c*x)^2/2=(c^2/2)*x^2 := by ring
  have he : Real.exp (-a*x^2)*Real.exp (-((b*x)^2/2))*Real.exp (-((c*x)^2/2)) =
      Real.exp (-(a+(b^2+c^2)/2)*x^2) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (-a*x^2)*Real.exp (-((b*x)^2/2))*Real.exp (-((c*x)^2/2))) *
      (((b^2/2)^(k+l)*(c^2/2)^l / (((k+l).factorial:ℝ)*(l.factorial:ℝ))) * x^(2*(k+l)+2*l)) := by
      unfold term weight
      rw [hb,hc]
      simp only [pow_add,pow_mul,mul_pow]
      ring
    _ = _ := by rw [he]; ring

lemma term_integral {a : ℝ} (ha : 0 < a) (b c : ℝ) (k l : ℕ) :
    (∫ x in Ioi (0:ℝ), term a b c (k,l) x) =
      b^(2*k+2*l)*c^(2*l)*Real.Gamma (1/2+(k:ℝ)+2*(l:ℝ)) /
       (2^(k+2*l+1)*(l.factorial:ℝ)*Real.Gamma ((l:ℝ)+(k:ℝ)+1)*
         (a+(b^2+c^2)/2)^((1:ℝ)/2+(k:ℝ)+2*(l:ℝ))) := by
  have hA : 0 < a+(b^2+c^2)/2 := by positivity
  have hs : (((2*(k+l)+2*l:ℕ):ℝ)+1)/2 = (1:ℝ)/2+(k:ℝ)+2*(l:ℝ) := by push_cast; ring
  have hg : Real.Gamma ((l:ℝ)+(k:ℝ)+1) = ((k+l).factorial:ℝ) := by
    convert Real.Gamma_nat_eq_factorial (k+l) using 1 <;> push_cast <;> ring
  have hf : (fun x : ℝ => term a b c (k,l) x) = fun x : ℝ =>
      ((b^2/2)^(k+l)*(c^2/2)^l / (((k+l).factorial:ℝ)*(l.factorial:ℝ))) *
        (x^(2*(k+l)+2*l) * Real.exp (-(a+(b^2+c^2)/2)*x^2)) := funext (term_factor a b c k l)
  rw [hf,integral_const_mul,gaussian_moment hA,hs,hg]
  rw [show k+2*l+1=(k+l)+l+1 by omega]
  simp only [pow_add,pow_mul,div_pow,pow_one]
  ring

lemma whole : type_of% @OMA.S_mo_181698.main := by
  intro a b c ha hb hc
  change HasSum _ (∫ x in Ioi (0:ℝ), Real.exp (-a*x^2)*Q (b*x) (c*x))
  have hInt : (∫ x in Ioi (0:ℝ), Real.exp (-a*x^2)*Q (b*x) (c*x)) =
      (∫ x in Ioi (0:ℝ), Real.exp (-a*x^2)*qseries (b*x) (c*x)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change Real.exp (-a*x^2)*Q (b*x) (c*x) = Real.exp (-a*x^2)*qseries (b*x) (c*x)
    rw [q_eq (b*x) (mul_nonneg hc.le hx.le)]
  rw [hInt]
  have hs := outer_hasSum ha b c
  have he : (fun p : ℕ × ℕ => ∫ x in Ioi (0:ℝ), term a b c p x) =
      (fun p : ℕ × ℕ => b^(2*p.1+2*p.2)*c^(2*p.2)*Real.Gamma (1/2+(p.1:ℝ)+2*(p.2:ℝ)) /
       (2^(p.1+2*p.2+1)*(p.2.factorial:ℝ)*Real.Gamma ((p.2:ℝ)+(p.1:ℝ)+1)*
         (a+(b^2+c^2)/2)^((1:ℝ)/2+(p.1:ℝ)+2*(p.2:ℝ)))) := by
    funext p
    exact term_integral ha b c p.1 p.2
  rw [he] at hs
  exact hs

end D7Marcum

theorem OMA.solution : type_of% @OMA.S_mo_181698.main := D7Marcum.whole
