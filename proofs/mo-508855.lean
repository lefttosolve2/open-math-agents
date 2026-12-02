import OMAStatements.S_mo_508855

namespace OMA.P_mo_508855

open OMA.S_mo_508855 Finset MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators

noncomputable section

private abbrev std := gaussianReal 0 1

private lemma eval_mp {d : ℕ} (i : Ix d) :
    MeasurePreserving (fun g : V d => g i) (gaussian d) std := measurePreserving_eval _ _

private lemma eval_int {d : ℕ} (i : Ix d) :
    Integrable (fun g : V d => g i) (gaussian d) := by
  have h : Integrable id std := memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  exact (eval_mp i).integrable_comp_of_integrable h

private lemma proj_int {d : ℕ} (i : Ix d) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ g : V d, f (g i) ∂gaussian d) = ∫ z, f z ∂std := by
  rw [← (eval_mp i).map_eq, integral_map (eval_mp i).measurable.aemeasurable hf.aestronglyMeasurable]

private def meanPos : ℝ := ∫ x, max x 0 ∂std

private lemma mean_positive : 0 < meanPos := by
  have h : Integrable id std := memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  apply (integral_pos_iff_support_of_nonneg (fun x : ℝ => le_max_right x 0) h.pos_part).2
  have hs : Ioo (1:ℝ) 2 ⊆ Function.support (fun x : ℝ => max x 0) :=
    fun x hx => (lt_max_of_lt_left (lt_trans zero_lt_one hx.1)).ne'
  apply (lt_of_lt_of_le _ (measure_mono hs))
  by_contra! h₀
  have hev := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero (nonpos_iff_eq_zero.mp h₀)
  simpa using hev

private def dot {d : ℕ} (x : Simplex d) (g : V d) := ∑ i, x.1 i * g i

private lemma dot_bd {d : ℕ} (x : Simplex d) (g : V d) : |dot x g| ≤ ∑ i, |g i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have h₁ : x.1 i ≤ 1 := by
    exact (single_le_sum (fun j _ => x.2.1 j) (mem_univ i)).trans_eq x.2.2
  rw [abs_mul,abs_of_nonneg (x.2.1 i)]
  exact mul_le_of_le_one_left (abs_nonneg _) h₁

private lemma bdd {d : ℕ} (a : Simplex d → ℕ) (t : Simplex d) (g : V d) :
    BddAbove (range (fun y : {u : Simplex d // a u = a t} => dot y.1 g)) :=
  ⟨∑ i, |g i|,fun _ ⟨y,hy⟩ => hy ▸ (le_abs_self _).trans (dot_bd y.1 g)⟩

private lemma dot_le {d : ℕ} {a : Simplex d → ℕ} {t u : Simplex d} (h : a u = a t) (g : V d) :
    dot u g ≤ supportValue a t g := le_ciSup (bdd a t g) ⟨u,h⟩

private lemma support_int {d : ℕ} (a : Simplex d → ℕ) (t : Simplex d) :
    Integrable (supportValue a t) (gaussian d) := by
  letI : Nonempty {u : Simplex d // a u = a t} := ⟨⟨t,rfl⟩⟩
  have hm : LowerSemicontinuous (supportValue a t) :=
    lowerSemicontinuous_ciSup (bdd a t) fun y => (show Continuous (dot y.1) by unfold dot; fun_prop).lowerSemicontinuous
  refine (integrable_finsetSum univ (fun i _ => (eval_int i).abs)).mono' hm.measurable.aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  refine ⟨(abs_le.mp (dot_bd t g)).1.trans (dot_le rfl g), ?_⟩
  apply ciSup_le
  intro y
  exact (abs_le.mp (dot_bd y.1 g)).2

private lemma width_nn {d : ℕ} (a : Simplex d → ℕ) (t : Simplex d) : 0 ≤ width a t := by
  have hi (i : Ix d) : Integrable (fun g : V d => t.1 i * g i) (gaussian d) := (eval_int i).const_mul _
  have he (i : Ix d) : (∫ g : V d, g i ∂gaussian d) = 0 := by
    simpa only [id_eq,integral_id_gaussianReal] using (proj_int i measurable_id)
  have h := integral_mono (integrable_finsetSum univ (fun i _ => hi i)) (support_int a t)
    (fun g => dot_le (a := a) (u := t) rfl g)
  simpa only [width, integral_finsetSum _ (fun i _ => hi i), integral_const_mul,he,mul_zero,sum_const_zero] using h

private lemma large_shattered {N : ℕ} (hN : 0 < N) (F : Finset (Finset (Fin (8*N))))
    (hF : 2^(7*N) ≤ F.card) : ∃ s, F.Shatters s ∧ N ≤ s.card := by
  classical
  by_contra! h
  have hc (s : Finset (Fin (8*N))) (hs : s ∈ F.shatterer) : s.card ≤ N := (h s (mem_shatterer.mp hs)).le
  have hsum : (∑ s : Finset (Fin (8*N)), 2^(8*N-s.card)) = 3^(8*N) := by
    simpa [Finset.card_compl] using (Fintype.prod_add (fun _ : Fin (8*N) => (1:ℕ)) (fun _ => 2)).symm
  have hle : F.shatterer.card * 2^(7*N) ≤ 3^(8*N) := calc
    _ = ∑ _s ∈ F.shatterer, 2^(7*N) := by simp
    _ ≤ ∑ s ∈ F.shatterer, 2^(8*N-s.card) := by
      apply sum_le_sum
      intro s hs
      exact Nat.pow_le_pow_right (by decide) (by have := hc s hs; omega)
    _ ≤ _ := hsum ▸ sum_le_sum_of_subset (subset_univ _)
  have hb : (2^(7*N))^2 ≤ 3^(8*N) :=
    (show (2^(7*N))^2 ≤ F.shatterer.card * 2^(7*N) by rw [sq]; gcongr; exact hF.trans F.card_le_card_shatterer).trans hle
  have eqn : (2^(7*N))^2 = (16384:ℕ)^N := by
    rw [← pow_mul,show 7*N*2=14*N by omega,pow_mul]
    norm_num
  rw [eqn,pow_mul] at hb
  exact (Nat.pow_lt_pow_left (by norm_num : 3^8 < 16384) hN.ne').not_ge hb

private def cube {d : ℕ} (hd : 0 < d) (s : Finset (Fin d)) : Simplex d := by
  let x : V d := fun i => match i with
    | none => 1-s.card/(d:ℝ)
    | some j => if j ∈ s then 1/(d:ℝ) else 0
  have hpos : (0:ℝ)<d := by exact_mod_cast hd
  refine ⟨x,?_,?_⟩
  · intro i
    cases i with
    | none =>
      change 0 ≤ 1-s.card/(d:ℝ)
      have hcard : (s.card:ℝ) ≤ d := by exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin d))
      exact sub_nonneg.mpr ((div_le_one hpos).mpr hcard)
    | some j => dsimp [x]; positivity
  · rw [Fintype.sum_option]
    simp [x,div_eq_mul_inv]
    <;> ring

private lemma dot_cube {d : ℕ} (hd : 0<d) (s : Finset (Fin d)) (g : V d) :
    dot (cube hd s) g = (1-s.card/(d:ℝ))*g none + (∑ i ∈ s, g (some i))/(d:ℝ) := by
  rw [dot,Fintype.sum_option]
  congr 1
  dsimp only [cube]
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum]
  ring

private def flip {d : ℕ} (s : Finset (Fin d)) (g : V d) : V d
  | none => -g none
  | some i => if i ∈ s then g (some i) else -g (some i)

private lemma flip_mp {d : ℕ} (s : Finset (Fin d)) :
    MeasurePreserving (flip s) (gaussian d) (gaussian d) := by
  let f (i : Ix d) (x : ℝ) := match i with
    | none => -x
    | some j => if j ∈ s then x else -x
  rw [show flip s = (fun (g : V d) i => f i (g i)) by funext g i; cases i <;> rfl]
  apply measurePreserving_pi
  intro i
  have hn : MeasurePreserving (fun x : ℝ => -x) std std :=
    ⟨measurable_neg,by simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))⟩
  cases i with
  | none => exact hn
  | some j => by_cases h : j ∈ s <;> simp only [f,h,if_true,if_false]
              · exact MeasurePreserving.id _
              · exact hn

private lemma paired_dot {d : ℕ} (hd : 0<d) (s u : Finset (Fin d)) (g : V d)
    (hu : s ∩ u = s.filter (fun i => 0 ≤ g (some i))) :
    dot (cube hd u) g + dot (cube hd u) (flip s g) =
      (2/(d:ℝ)) * ∑ i ∈ s, max (g (some i)) 0 := by
  have hs : (∑ i ∈ u, g (some i)) + (∑ i ∈ u, flip s g (some i)) =
      2 * ∑ i ∈ s, max (g (some i)) 0 := by
    rw [← sum_add_distrib,Finset.mul_sum]
    calc
      _ = ∑ i ∈ u, if i ∈ s then 2*g (some i) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases h : i ∈ s <;> simp [flip,h,two_mul]
      _ = ∑ i ∈ s.filter (fun i => 0 ≤ g (some i)), 2*g (some i) := by
        rw [sum_ite_mem,Finset.inter_comm,hu]
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : 0 ≤ g (some i) <;> simp [h,max_eq_left,max_eq_right,le_of_not_ge]
  rw [dot_cube,dot_cube]
  change _ + _ + ((1-(u.card:ℝ)/d)*(-g none) + _) = _
  linear_combination (1/(d:ℝ))*hs

private lemma shattered_width {d : ℕ} (hd : 0 < d) (a : Simplex d → ℕ) (t : Simplex d)
    (F : Finset (Finset (Fin d))) (hF : ∀ u ∈ F, a (cube hd u) = a t)
    {s : Finset (Fin d)} (hs : F.Shatters s) :
    (s.card:ℝ)/(d:ℝ) * meanPos ≤ width a t := by
  have hm := flip_mp s
  have hi := support_int a t
  have hi' := hm.integrable_comp_of_integrable hi
  have hp (i : Fin d) : Integrable (fun g : V d => max (g (some i)) 0) (gaussian d) := (eval_int (some i)).pos_part
  have pe (i : Fin d) : (∫ g : V d, max (g (some i)) 0 ∂gaussian d) = meanPos :=
    proj_int (some i) (measurable_id.max measurable_const)
  have href : (∫ g : V d, supportValue a t (flip s g) ∂gaussian d) = width a t := by
    change _ = ∫ g, supportValue a t g ∂gaussian d
    calc _ = ∫ g, supportValue a t g ∂(gaussian d).map (flip s) :=
               (integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hi.aestronglyMeasurable)).symm
         _ = _ := by rw [hm.map_eq]
  have h (g : V d) : (2/(d:ℝ)) * (∑ i ∈ s, max (g (some i)) 0) ≤
      supportValue a t g + supportValue a t (flip s g) := by
    obtain ⟨u,hu,htr⟩ := hs (filter_subset (fun i => 0 ≤ g (some i)) s)
    rw [← paired_dot hd s u g htr]
    exact add_le_add (dot_le (hF u hu) _) (dot_le (hF u hu) _)
  have hb := integral_mono ((integrable_finsetSum s (fun i _ => hp i)).const_mul _) (hi.add hi') h
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul,integral_finsetSum s (fun i _ => hp i),integral_add hi hi'] at hb
  simp only [pe,sum_const,nsmul_eq_mul] at hb
  change _ ≤ width a t + (∫ g, supportValue a t (flip s g) ∂gaussian d) at hb
  rw [href] at hb
  calc _ = (2/(d:ℝ) * ((s.card:ℝ)*meanPos))/2 := by ring
       _ ≤ _ := by linarith

private lemma bad_level (n : ℕ) (A : Labels (8*2^n)) (ha : Admissible A) :
    ∃ t, meanPos/8 ≤ width (A n) t := by
  classical
  let N := 2^n
  have hN : 0<N := pow_pos (by decide) n
  have hd : 0 < 8*N := by omega
  let f (s : Finset (Fin (8*N))) : Fin (2^N) := ⟨A n (cube hd s),ha.2.1 n _⟩
  have hc : Fintype.card (Fin (2^N)) * 2^(7*N) ≤ Fintype.card (Finset (Fin (8*N))) := by
    simp [← pow_add,show N+7*N=8*N by omega]
  obtain ⟨k,hk⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f hc
  let F := Finset.univ.filter (fun s => f s = k)
  have hF : 2^(7*N) ≤ F.card := hk
  obtain ⟨s,hs,hsN⟩ := large_shattered hN F hF
  obtain ⟨u,hu⟩ := Finset.card_pos.mp ((pow_pos (by decide : 0 < 2) _).trans_le hF)
  refine ⟨cube hd u,?_⟩
  have hlabel (v : Finset (Fin (8*N))) (hv : v ∈ F) : A n (cube hd v) = A n (cube hd u) := by
    exact congrArg Fin.val ((mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm)
  have hl := shattered_width hd (A n) (cube hd u) F hlabel hs
  have hs' : (N:ℝ) ≤ s.card := by exact_mod_cast hsN
  have hn' : (0:ℝ)<N := by exact_mod_cast hN
  apply le_trans _ hl
  push_cast
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs') mean_positive.le]

end

end OMA.P_mo_508855

open OMA.P_mo_508855 OMA.S_mo_508855 Filter Finset Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508855.main) := by
  rintro ⟨C,hC,p,h⟩
  have hbound (j : ℕ) (hj : 1 ≤ j) : meanPos/8 ≤ C*22^p*((j:ℝ)^p/2^j) := by
    let n := 2*j
    obtain ⟨A,ha,hA⟩ := h (8*2^n) (show 0 < 8*2^n by positivity)
    obtain ⟨t,ht⟩ := bad_level n A ha
    have hterm : Real.sqrt (2^n) * width (A n) t ≤
        ∑ i ∈ range (n+1), Real.sqrt (2^i) * width (A i) t :=
      single_le_sum (fun i _ => mul_nonneg (sqrt_nonneg _) (width_nn _ _)) (mem_range.mpr (by omega))
    have hr : Real.sqrt (2^n) = (2:ℝ)^j := by
      rw [show n = j*2 by dsimp [n]; omega,pow_mul,sqrt_sq (by positivity)]
    have hterm' := hterm.trans (hA t (n+1))
    rw [hr] at hterm'
    have hl : 1+log ((8:ℝ)*2^n+1) ≤ 22*(j:ℝ) := by
      have hn : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      have he := Real.log_le_log (by positivity : 0 < (8:ℝ)*2^n+1)
        (show (8:ℝ)*2^n+1 ≤ 16*2^n by linarith)
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at he
      have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
      have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
      dsimp [n] at he
      push_cast at he
      nlinarith [mul_nonneg (by positivity : (0:ℝ)≤j) (sub_nonneg.mpr h₂)]
    push_cast at hterm'
    have hh : (2:ℝ)^j * (meanPos/8) ≤ C*(22*(j:ℝ))^p := calc
      _ ≤ 2^j * width (A n) t := by gcongr
      _ ≤ _ := hterm'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by have hh : 0 ≤ log ((8:ℝ)*2^n+1) := Real.log_nonneg (by have := pow_pos (by norm_num : (0:ℝ)<2) n; linarith); linarith) hl p) hC.le)
    rw [mul_pow] at hh
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt p (by norm_num : (1:ℝ)<2)).const_mul (C*22^p)
  have hle := ge_of_tendsto ht ((eventually_ge_atTop 1).mono (fun j hj => hbound j hj))
  simp only [mul_zero] at hle
  linarith [mean_positive]


