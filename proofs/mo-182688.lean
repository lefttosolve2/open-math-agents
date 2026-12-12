import OMAStatements.S_mo_182688
import Mathlib

/-!
# Measuring radial concentration by distances to equatorial waists

Evaluation picks out a different equator for each point of the plane.
The Mahler identity from my proof for MO 437857 (#266397) becomes an
identity in the heights above these equators after normalizing the
coefficient vector. Landau's inequality bounds the angular average.
Compare Hughes and Nikeghbali on deterministic clustering of roots.
-/

namespace RootWaists
open OMA.S_mo_182688 Filter Topology Finset
open scoped InnerProductSpace
noncomputable section
variable {n : ℕ} {p : Polynomial ℂ}

private lemma codim (u : V n) (hu : u ≠ 0) : Module.finrank ℂ (plane u) = n := by
  have s : Function.Surjective (innerₛₗ ℂ u) := by
    intro z
    have ne : (‖u‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
    refine ⟨(z/(‖u‖:ℂ)^2) • u,?_⟩
    change ⟪u,_⟫_ℂ = z
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
    exact div_mul_cancel₀ _ (pow_ne_zero _ ne)
  have e := (innerₛₗ ℂ u).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr s,finrank_euclideanSpace,finrank_top,
    Module.finrank_self,Fintype.card_fin] at e
  unfold plane
  omega

private lemma dist_formula (u : V n) (hu : u ≠ 0) (x : V n) :
    IsLeast {r : ℝ | ∃ y ∈ plane u, dist x y = r} (height x u) := by
  have pos := norm_pos_iff.mpr hu
  have ne := Complex.ofReal_ne_zero.mpr pos.ne'
  constructor
  · refine ⟨x - (⟪u,x⟫_ℂ / (‖u‖:ℂ)^2) • u,?_,?_⟩
    · change ⟪u,x - _⟫_ℂ = 0
      rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ ne)).symm
    · rw [dist_eq_norm,sub_sub_cancel,norm_smul,norm_div,norm_pow,Complex.norm_real,
        Real.norm_of_nonneg pos.le,height]
      field_simp
  · rintro r ⟨y,hy,rfl⟩
    change ⟪u,y⟫_ℂ = 0 at hy
    rw [height,div_le_iff₀ pos,dist_eq_norm,mul_comm]
    have t := norm_inner_le_norm (𝕜 := ℂ) u (x-y)
    rwa [inner_sub_right,hy,sub_zero] at t

private lemma normal_ne (n : ℕ) (z : ℂ) : normal n z ≠ 0 := by
  intro e
  have t := congrArg (fun v : V n => v 0) e
  simp [normal] at t

private lemma inner_eval (h : p.natDegree = n) (z : ℂ) :
    ⟪normal n z,vec n p⟫_ℂ = p.eval z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,Polynomial.eval_eq_sum_range,h]
  simp only [normal,vec,dotProduct,Pi.star_apply,PiLp.toLp_apply,star_star]
  exact Fin.sum_univ_eq_sum_range (fun k => p.coeff k * z^k) (n+1)

private lemma vec_ne (p : Polynomial ℂ) (h : p.natDegree = n) (hn : 0 < n) : vec n p ≠ 0 := by
  intro e
  have a := congrArg (fun v : V n => v (Fin.last n)) e
  have nz : p ≠ 0 := by intro q; subst p; simp at h; omega
  apply Polynomial.leadingCoeff_ne_zero.mpr nz
  rw [Polynomial.leadingCoeff,h]
  simpa [vec] using a

private lemma point_unit (h : p.natDegree = n) (hn : 0 < n) : ‖point n p‖ = 1 := by
  rw [point,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (vec_ne p h hn))

private lemma incident (h : p.natDegree = n) (hn : 0 < n) (z : ℂ) :
    point n p ∈ waist (normal n z) ↔ p.eval z = 0 := by
  have ne := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (vec_ne p h hn))
  change (‖point n p‖ = 1 ∧ ⟪normal n z,point n p⟫_ℂ = 0) ↔ _
  rw [point_unit h hn,point,inner_smul_right,inner_eval h,mul_eq_zero]
  simp [ne]

private lemma sweep (hn : 0 < n) (S : Set (Polynomial ℂ)) (h : ∀ p ∈ S, p.natDegree = n) :
    Prod.snd '' incidence n S = {z | ∃ p ∈ S, p.eval z = 0} := by
  ext z
  constructor
  · rintro ⟨⟨x,w⟩,⟨⟨p,hp,e⟩,hW⟩,rfl⟩
    change point n p = x at e
    subst x
    exact ⟨p,hp,(incident (h p hp) hn _).mp hW⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨(point n p,z),⟨⟨p,hp,rfl⟩,(incident (h p hp) hn _).mpr e⟩,rfl⟩

-- Adapted from my PR #266397.
private lemma massFormula (s : Multiset ℂ) (hs : 0 ∉ s) :
    (s.map (fun z => |Real.log ‖z‖|)).sum =
    2 * (s.map (fun z => Real.posLog ‖z‖)).sum -
      Real.log ‖(s.map (fun z => (0:ℂ)-z)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.mem_cons,not_or] at hs
    have p : (s.map (fun z => (0:ℂ)-z)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      simpa using hs.2
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,norm_mul,ih hs.2]
    rw [Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs.1))
        (norm_ne_zero_iff.mpr p),zero_sub,norm_neg]
    have lt : Real.log ‖z‖ ≤ 0 ∨ 0 ≤ Real.log ‖z‖ := le_total _ _
    rcases lt with l|l
    · rw [abs_of_nonpos l,Real.posLog,max_eq_left l];ring
    · rw [abs_of_nonneg l,Real.posLog,max_eq_right l];ring

lemma radial (p : Polynomial ℂ) (hp : p.eval 0 ≠ 0) :
    (p.roots.map (fun z => |Real.log ‖z‖|)).sum =
    2 * Real.log p.mahlerMeasure - Real.log ‖p.leadingCoeff‖ - Real.log ‖p.eval 0‖ := by
  have nz : p ≠ 0 := fun h => hp (by rw [h];simp)
  have hs : 0 ∉ p.roots := fun h => hp ((Polynomial.mem_roots nz).mp h)
  have lc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr nz
  have pr : (p.roots.map (fun z => (0:ℂ)-z)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    simpa using hs
  rw [massFormula _ hs,← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
    Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,
    (IsAlgClosed.splits p).eval_eq_prod_roots,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr lc) (norm_ne_zero_iff.mpr pr)]
  ring

private lemma normal_norm (n : ℕ) {z : ℂ} (h : ‖z‖ = 1) :
    ‖normal n z‖ = Real.sqrt ((n:ℝ)+1) := by
  rw [EuclideanSpace.norm_eq]
  simp [normal,norm_pow,h]

private lemma normal_zero (n : ℕ) : ‖normal n 0‖ = 1 := by
  have e : normal n 0 = EuclideanSpace.single 0 (1:ℂ) := by
    ext i
    by_cases hi : i=0
    · subst i; simp [normal]
    · have hn : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp [normal,hn,hi,zero_pow]
  rw [e,PiLp.norm_single,norm_one]

private def unit (n : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C ((‖vec n p‖:ℂ)⁻¹) * p

private lemma at_unit (h : p.natDegree = n) (z : ℂ) :
    ⟪normal n z,point n p⟫_ℂ = (unit n p).eval z := by
  rw [point,inner_smul_right,inner_eval h,unit,Polynomial.eval_mul,Polynomial.eval_C]

private lemma at_start (h : p.natDegree = n) :
    height (point n p) (normal n 0) = ‖(unit n p).eval 0‖ := by
  rw [height,normal_zero,div_one,at_unit h]

private lemma at_end (h : p.natDegree = n) :
    height (point n p) (last n) = ‖(unit n p).leadingCoeff‖ := by
  rw [height,last,point,inner_smul_right,EuclideanSpace.inner_single_left,PiLp.norm_single,
    norm_one,div_one,unit,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff,h]
  simp [vec]

private lemma mean_eq (h : p.natDegree = n) :
    average n (point n p) = (unit n p).logMahlerMeasure := by
  rw [average, Polynomial.logMahlerMeasure_def]
  apply Real.circleAverage_congr_sphere
  intro z hz
  have h1 : ‖z‖ = 1 := by simpa using hz
  change Real.log (Real.sqrt ((n:ℝ)+1) * height (point n p) (normal n z)) =
    Real.log ‖(unit n p).eval z‖
  rw [height,at_unit h,normal_norm n h1,mul_div_cancel₀ _ (by positivity)]

private lemma norm_sum (h : p.natDegree = n) :
    ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 = ‖vec n p‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,show ∑ i : Fin (n+1), ‖(vec n p) i‖^2 =
    ∑ i ∈ range (n+1), ‖p.coeff i‖^2 from
      Fin.sum_univ_eq_sum_range (fun i => ‖p.coeff i‖^2) (n+1)]
  apply sum_subset
  · intro i hi
    exact mem_range.mpr (h ▸ Nat.lt_succ_of_le
      (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)))
  · intro i _ hi
    rw [not_iff_not.mpr Polynomial.mem_support_iff,not_not] at hi
    simp [hi]

private lemma landau (h : p.natDegree = n) : p.mahlerMeasure ≤ ‖vec n p‖ := by
  have a := Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff p
  rwa [norm_sum h,Real.sqrt_sq (norm_nonneg _)] at a

private lemma formula (hn : 0 < n) (p : Polynomial ℂ) (hd : p.natDegree = n) (hc : p.coeff 0 ≠ 0) :
    let x := point n p
    let b := -Real.log (height x (normal n 0)) - Real.log (height x (last n))
    spread p = b + 2 * average n x ∧ spread p ≤ b := by
  have ne := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (vec_ne p hd hn))
  have h0 : (unit n p).eval 0 ≠ 0 := by
    rw [unit, Polynomial.eval_mul, Polynomial.eval_C,←Polynomial.coeff_zero_eq_eval_zero]
    exact mul_ne_zero (inv_ne_zero ne) hc
  have nz : p ≠ 0 := fun e => hc (by simp [e])
  have hs : spread p = spread (unit n p) := by
    unfold spread unit
    rw [Polynomial.roots_C_mul p (inv_ne_zero ne)]
  have le : (unit n p).mahlerMeasure ≤ 1 := by
    rw [unit,Polynomial.mahlerMeasure_mul,Polynomial.mahlerMeasure_const,norm_inv,
      Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr (vec_ne p hd hn))).mpr (by
      rw [mul_one]; exact landau hd)
  have pos := Polynomial.mahlerMeasure_pos_of_ne_zero (p := unit n p)
    (fun h => h0 (by simp [h]))
  dsimp only
  rw [mean_eq hd,at_start hd,at_end hd,hs,spread,radial _ h0,
    Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  constructor
  · ring
  · linarith [Real.log_nonpos pos.le le]

private lemma uniform_bound (h : ensemble n p) : spread p ≤ budget n := by
  have c0 : 27 ≤ ‖p.eval 0‖ := by
    rw [←Polynomial.coeff_zero_eq_eval_zero]
    exact (h.2 _ (Nat.zero_le _)).1
  have cl : 27 ≤ ‖p.leadingCoeff‖ := by
    rw [Polynomial.leadingCoeff,h.1]
    exact (h.2 _ le_rfl).1
  have h0 := norm_pos_iff.mp (show 0 < ‖p.eval 0‖ by linarith)
  have nz : p ≠ 0 := fun e => h0 (by simp [e])
  have m := Polynomial.mahlerMeasure_pos_of_ne_zero nz
  have sq : p.mahlerMeasure^2 ≤ ((n:ℝ)+1) * 42^2 := by
    calc
      _ ≤ ‖vec n p‖^2 := pow_le_pow_left₀ m.le (landau h.1) _
      _ = ∑ i : Fin (n+1), ‖p.coeff i.val‖^2 := EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ _i : Fin (n+1), (42:ℝ)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
          (h.2 i.val (Nat.le_of_lt_succ i.isLt)).2 _
      _ = _ := by simp
  have t := Real.log_le_log (sq_pos_of_pos m) sq
  rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at t
  have a := Real.log_le_log (by norm_num : (0:ℝ)<27) c0
  have b := Real.log_le_log (by norm_num : (0:ℝ)<27) cl
  rw [spread,radial p h0,budget,Real.log_mul (by positivity) (by norm_num),Real.log_pow,
    Real.log_div (by norm_num) (by norm_num)]
  push_cast at *
  linarith

private lemma away (h : ensemble n p) (z : ℂ) (e : p.eval z = 0) : 1/3 < ‖z‖ := by
  by_contra! hz
  have l := (h.2 _ (Nat.zero_le _)).1
  rw [Polynomial.eval_eq_sum_range,h.1,sum_range_succ',pow_zero,mul_one] at e
  have bound : ‖p.coeff 0‖ ≤ 21 := by
    calc
      _ = ‖∑ i ∈ range n, p.coeff (i+1)*z^(i+1)‖ := by
        rw [eq_neg_of_add_eq_zero_left e,norm_neg]
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range n, 14 * (1/3:ℝ)^i := by
        apply sum_le_sum
        intro i hi
        rw [norm_mul,norm_pow]
        have a := (h.2 (i+1) (mem_range.mp hi)).2
        apply le_trans (mul_le_mul a (pow_le_pow_left₀ (norm_nonneg z) hz (i+1))
          (by positivity) (by norm_num))
        rw [pow_succ]
        exact le_of_eq (by ring)
      _ ≤ 21 := by
        rw [← mul_sum,geom_sum_eq (by norm_num : (1/3:ℝ) ≠ 1)]
        have m : 14 * (((1/3:ℝ)^n - 1)/(1/3 - 1)) = 21 - 21 * (1/3:ℝ)^n := by ring
        rw [m]
        exact sub_le_self _ (by positivity)
  linarith

private lemma limit (f : ℕ → Polynomial ℂ) (hf : ∀ n, 0 < n → ensemble n (f n)) :
    Tendsto (fun n => spread (f n) / (n:ℝ)) atTop (𝓝 0) := by
  let c : ℝ := 2 * (42 / 27)^2
  have h : Tendsto (fun n : ℕ => (Real.log n + Real.log c)/(n:ℝ)) atTop (𝓝 0) := by
    have a := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have b := (tendsto_const_nhds (x := Real.log c)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,id_eq,add_div,zero_add] using a.add b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · refine Eventually.of_forall fun n => div_nonneg ?_ (Nat.cast_nonneg _)
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have n1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    refine div_le_div_of_nonneg_right ((uniform_bound (hf n hn)).trans ?_) (Nat.cast_nonneg _)
    have cp : 0 < c := by unfold c; norm_num
    rw [←Real.log_mul (by positivity) cp.ne',budget]
    apply Real.log_le_log (by positivity)
    unfold c
    nlinarith

private lemma projection (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (he : 2 < Module.finrank ℝ E) (T : E →ₗ[ℝ] ℂ) :
    ∃ x, ‖x‖ = 1 ∧ T x = 0 ∧ ∀ n : ℕ, 0 < n → ∀ p, ensemble n p →
      ∀ z : ℂ, p.eval z = 0 → 1/3 < dist (T x) z := by
  have ker : LinearMap.ker T ≠ ⊥ := by
    intro bot
    have r := T.finrank_range_add_finrank_ker
    have le := T.range.finrank_le
    rw [Complex.finrank_real_complex] at le
    rw [bot,finrank_bot,add_zero] at r
    omega
  obtain ⟨y,hy,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  let x := ‖y‖⁻¹ • y
  have nx : ‖x‖ = 1 := by
    rw [show x = ‖y‖⁻¹ • y from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  have zero : T x = 0 := LinearMap.mem_ker.mp ((LinearMap.ker T).smul_mem _ hy)
  refine ⟨x,nx,zero,?_⟩
  intro n _ p hp z root
  rw [zero,dist_zero_left]
  exact away hp z root

end
end RootWaists

open RootWaists
theorem OMA.solution : type_of% @OMA.S_mo_182688.main := by
  refine ⟨?_,RootWaists.limit,projection⟩
  intro n hn
  exact ⟨fun u hu => ⟨codim u hu,dist_formula u hu⟩,sweep hn,formula hn,
    fun _ h => ⟨uniform_bound h,away h⟩⟩
