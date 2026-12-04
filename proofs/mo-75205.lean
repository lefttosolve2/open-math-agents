import OMAStatements.S_mo_75205
open OMA.S_mo_75205

namespace RollingProof

open Complex

noncomputable def U (a : ℝ) : ℂ := I * exp ((a : ℂ) * I)

lemma norm_U (a : ℝ) : ‖U a‖ = 1 := by
  simp [U, Complex.norm_exp_ofReal_mul_I]

lemma rim (c : ℂ) (r a b : ℝ) :
    rimPoint c r a b = c - (r : ℂ) * U (a+b) := by
  unfold rimPoint U
  ring

lemma U_zero : U 0 = I := by simp [U]

lemma U_re (a : ℝ) : (U a).re = -Real.sin a := by
  rw [U, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re]

lemma U_im (a : ℝ) : (U a).im = Real.cos a := by
  rw [U, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re]

abbrev Terms := List (ℝ × ℝ)

noncomputable def value (l : Terms) (t : ℝ) :=
  (l.map (fun p => p.1 * Real.cos (p.2 * t))).sum

noncomputable def scale (a : ℝ) (l : Terms) : Terms :=
  l.map (fun p => (a * p.1, p.2))

noncomputable def prod (l k : Terms) : Terms :=
  l.flatMap (fun p => k.flatMap (fun q =>
    [(p.1*q.1/2,p.2+q.2), (p.1*q.1/2,p.2-q.2)]))

lemma value_append (l k : Terms) (t : ℝ) :
    value (l ++ k) t = value l t + value k t := by simp [value]

lemma value_scale (a : ℝ) (l : Terms) (t : ℝ) :
    value (scale a l) t = a * value l t := by
  induction l with
  | nil => simp [scale, value]
  | cons p l ih =>
    simp [scale, value] at ih ⊢
    rw [ih]
    ring

lemma value_prod (l k : Terms) (t : ℝ) :
    value (prod l k) t = value l t * value k t := by
  induction l with
  | nil => simp [prod, value]
  | cons p l ih =>
    have h (k : Terms) : value
        (k.flatMap (fun q => [(p.1*q.1/2,p.2+q.2), (p.1*q.1/2,p.2-q.2)])) t =
        p.1 * Real.cos (p.2*t) * value k t := by
      induction k with
      | nil => simp [value]
      | cons q k ih =>
        rw [List.flatMap_cons, value_append, ih]
        change p.1*q.1/2 * Real.cos ((p.2+q.2)*t) +
          (p.1*q.1/2 * Real.cos ((p.2-q.2)*t) + 0) + _ = _
        rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
        simp only [value, List.map_cons, List.sum_cons]
        ring
    rw [prod, List.flatMap_cons, value_append, h]
    change _ + value (prod l k) t = _
    rw [ih]
    simp only [value, List.map_cons, List.sum_cons]
    ring

def Good (l : Terms) : Prop := ∀ p ∈ l, 0 < p.1

lemma good_scale {l : Terms} {a : ℝ} (ha : 0 < a) (hl : Good l) : Good (scale a l) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact mul_pos ha (hl q hq)

lemma good_prod {l k : Terms} (hl : Good l) (hk : Good k) : Good (prod l k) := by
  intro p hp
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact div_pos (mul_pos (hl q hq) (hk r hr)) (by norm_num)

noncomputable def approx (w : ℝ) : ℕ → Terms
  | 0 => []
  | n+1 => scale (1/2) (prod [(1,w)] [(1,w)] ++ prod (approx w n) (approx w n))

lemma good_approx (w : ℝ) (n : ℕ) : Good (approx w n) := by
  induction n with
  | zero => simp [approx, Good]
  | succ n ih =>
    apply good_scale (by norm_num)
    have h : Good [(1,w)] := by simp [Good]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact good_prod h h p hp
    · exact good_prod ih ih p hp

lemma approx_step (w t : ℝ) (n : ℕ) :
    value (approx w (n+1)) t =
      (Real.cos (w*t)^2 + (value (approx w n) t)^2) / 2 := by
  rw [approx, value_scale, value_append, value_prod, value_prod]
  simp [value]
  ring

lemma approx_bounds (w t : ℝ) (n : ℕ) :
    let p := 1 - |Real.sin (w*t)|
    let v := value (approx w n) t
    0 ≤ v ∧ v ≤ p ∧ (n : ℝ) * (p-v) ≤ 2 := by
  dsimp only
  set p := 1 - |Real.sin (w*t)| with hp
  have hp0 : 0 ≤ p := sub_nonneg.mpr (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  have hp1 : p ≤ 1 := by dsimp [p]; linarith [abs_nonneg (Real.sin (w*t))]
  have hid : (Real.cos (w*t))^2 + p^2 = 2*p := by
    dsimp [p]
    nlinarith [Real.sin_sq_add_cos_sq (w*t), sq_abs (Real.sin (w*t))]
  induction n with
  | zero => simpa [approx, value]
  | succ n ih =>
    obtain ⟨hv,hvp,he⟩ := ih
    rw [approx_step, Nat.cast_succ]
    set v := value (approx w n) t
    set u := (Real.cos (w*t)^2 + v^2) / 2
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hup : u ≤ p := by
      have := mul_nonneg (sub_nonneg.mpr hvp) (show 0 ≤ p+v by linarith)
      dsimp [u]
      nlinarith
    have hh : p-u = (p-v)*((p+v)/2) := by dsimp [u]; nlinarith
    have hle : p-u ≤ p-v := by
      rw [hh]
      nlinarith [mul_nonneg (show 0 ≤ p-v by linarith) (show 0 ≤ 1-(p+v)/2 by linarith)]
    have hk : (p+v)/2 ≤ 1-(p-u)/2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hvp))
    have h2 := mul_le_mul_of_nonneg_right he (show 0 ≤ 1-(p-u)/2 by linarith)
    refine ⟨hu,hup,?_⟩
    calc
      ((n:ℝ)+1)*(p-u) = ((n:ℝ)*(p-v))*((p+v)/2)+(p-u) := by rw [mul_assoc, ← hh]; ring
      _ ≤ 2 := by linarith

end RollingProof
namespace RollingProof

open Complex

noncomputable def offsets (l : Terms) (t : ℝ) : ℂ :=
  (l.map (fun p => (p.1 : ℂ) * (I - U (p.2*t)))).sum

noncomputable def moment (l : Terms) : ℝ :=
  (l.map (fun p => p.1 * p.2)).sum

lemma rolling (l : Terms) (hl : Good l) (d : ℝ) (hd : 0 < d) :
    ∃ n r s c A k, 1 ≤ n ∧ (∀ i, 1 ≤ i → i < n → r (i+1) < r i) ∧
      r n = d ∧ IsRolling n r s c A ∧ d*k = -1-moment l ∧
      (∀ t, A n t = k*t) ∧ (∀ t, c n t = (t:ℂ)+(d:ℂ)*I+offsets l t) := by
  induction l generalizing d with
  | nil =>
    refine ⟨1, fun _ => d, fun _ => 1, fun _ t => (t:ℂ)+(d:ℂ)*I,
      fun _ t => (-1/d)*t, -1/d, by omega, ?_, rfl, ?_, ?_, fun _ => rfl, ?_⟩
    · omega
    · refine ⟨?_,?_,?_⟩
      · intro i hi hin
        simp
      · intro t
        simp only [one_mul, true_and, rim]
        have h : (-1/d)*t+t/d = 0 := by ring
        rw [h, U_zero]
        ring
      · omega
    · simp [moment]
      field_simp
    · simp [offsets]
  | cons p l ih =>
    have hp := hl p (by simp)
    obtain ⟨n,r,s,c,A,k,hn,hr,hrn,⟨hstart,hfirst,hstep⟩,hm,hA,hc⟩ :=
      ih (fun q hq => hl q (by simp [hq])) (d+p.1) (by linarith)
    let w := (p.2-k)*(d+p.1)
    let j := p.2-w/d
    let C : ℝ → ℂ := fun t => c n t - (p.1:ℂ)*U (p.2*t)
    have hangle (t : ℝ) : k*t+w*t/(d+p.1) = p.2*t := by
      dsimp [w]
      field_simp
      ring
    have hangle' (t : ℝ) : j*t+w*t/d = p.2*t := by dsimp [j]; ring
    have hold {α : Type} (f : ℕ → α) (v : α) (i : ℕ) (hi : i ≤ n) :
        Function.update f (n+1) v i = f i :=
      Function.update_of_ne (by omega) _ _
    refine ⟨n+1, Function.update r (n+1) d, Function.update s (n+1) w,
      Function.update c (n+1) C, Function.update A (n+1) (fun t => j*t), j,
      by omega, ?_, Function.update_self .., ?_, ?_, ?_, ?_⟩
    · intro i hi hin
      rw [hold r d i (by omega)]
      by_cases h : i = n
      · subst i
        rw [Function.update_self, hrn]
        linarith
      · rw [hold r d (i+1) (by omega)]
        exact hr i hi (by omega)
    · refine ⟨?_,?_,?_⟩
      · intro i hi hin
        by_cases h : i = n+1
        · subst i
          simp only [Function.update_self, mul_zero, and_true, eq_self]
          dsimp [C]
          rw [(hstart n hn le_rfl).1, hrn, mul_zero, U_zero, Complex.ofReal_add]
          ring
        · rw [hold c C i (by omega), hold r d i (by omega), hold A _ i (by omega)]
          exact hstart i hi (by omega)
      · intro t
        rw [hold c C 1 hn, hold r d 1 hn, hold A _ 1 hn, hold s w 1 hn]
        exact hfirst t
      · intro i hi hin t
        rw [hold c C i (by omega), hold r d i (by omega), hold A _ i (by omega)]
        by_cases h : i = n
        · subst i
          simp only [Function.update_self]
          rw [rim, rim, hA, hrn, hangle, hangle']
          constructor
          · dsimp [C]
            push_cast
            ring
          · dsimp [C]
            rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_U, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hp]
            ring
        · rw [hold c C (i+1) (by omega), hold r d (i+1) (by omega),
            hold A _ (i+1) (by omega), hold s w (i+1) (by omega)]
          exact hstep i hi (by omega) t
    · simp only [moment, List.map_cons, List.sum_cons] at hm ⊢
      dsimp [j,w]
      have hd' : d ≠ 0 := ne_of_gt hd
      field_simp
      linear_combination hm
    · intro t
      rw [Function.update_self]
    · intro t
      rw [Function.update_self]
      dsimp [C]
      rw [hc]
      simp only [offsets, List.map_cons, List.sum_cons, Complex.ofReal_add]
      ring

lemma height {n r s c A} (hn : 1 ≤ n) (hr : 0 < r n) (h : IsRolling n r s c A)
    (t : ℝ) : 0 ≤ (track n r c A t).im := by
  have hc : ∀ i, 1 ≤ i → i ≤ n → r i ≤ (c i t).im := by
    intro i hi hin
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hz : i = 0
      · subst i
        rw [(h.2.1 t).1]
        simp [Complex.add_im, Complex.mul_im]
      · have hb := ih (by omega) (by omega)
        have hd := Complex.abs_im_le_norm (c (i+1) t - c i t)
        rw [(h.2.2 i (by omega) (by omega) t).2, Complex.sub_im, abs_le] at hd
        linarith [hd.1]
  rw [track, rim, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, U_im]
  have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (A n t+0)) hr.le
  linarith [hc n hn le_rfl]

end RollingProof
namespace RollingProof

open Complex

noncomputable def balanced : Terms → Terms
  | [] => []
  | p :: l => (p.1/2,p.2) :: (p.1/2,-p.2) :: balanced l

lemma good_balanced {l : Terms} (hl : Good l) : Good (balanced l) := by
  induction l with
  | nil => simp [balanced, Good]
  | cons p l ih =>
    have hp := hl p (by simp)
    intro q hq
    simp only [balanced, List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact div_pos hp (by norm_num)
    · exact div_pos hp (by norm_num)
    · exact ih (fun q hq => hl q (by simp [hq])) q hq

lemma balanced_moment (l : Terms) : moment (balanced l) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change p.1/2*p.2 + (p.1/2 * -p.2 + moment (balanced l)) = 0
    rw [ih]
    ring

lemma balanced_re (l : Terms) (t : ℝ) : (offsets (balanced l) t).re = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (((↑(p.1/2) : ℂ) * (I - U (p.2*t))) +
      ((↑(p.1/2) : ℂ) * (I - U (-p.2*t)) + offsets (balanced l) t)).re = 0
    simp [Complex.add_re, Complex.mul_re, Complex.sub_re, U_re, ih, neg_mul, Real.sin_neg]

lemma balanced_im (l : Terms) (t : ℝ) :
    (offsets (balanced l) t).im = value l 0 - value l t := by
  induction l with
  | nil => simp [offsets, balanced, value]
  | cons p l ih =>
    change (((↑(p.1/2) : ℂ) * (I - U (p.2*t))) +
      ((↑(p.1/2) : ℂ) * (I - U (-p.2*t)) + offsets (balanced l) t)).im =
        (p.1 * Real.cos (p.2*0) + value l 0) - (p.1 * Real.cos (p.2*t) + value l t)
    simp [Complex.add_im, Complex.mul_im, Complex.sub_im, U_im, ih, neg_mul, Real.cos_neg]
    ring

lemma approx_linear (m B η : ℝ) (hm : 0 ≤ m) (hB : 0 < B) (hη : 0 < η) :
    ∃ l : Terms, Good l ∧ ∀ t ∈ Set.Icc 0 B, |value l 0 - value l t - m*t| < η := by
  rcases hm.eq_or_lt with rfl | hm
  · exact ⟨[], by simp [Good], fun t ht => by simpa [value] using hη⟩
  have hh : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have he := hh.isLittleO.def (show 0 < η/(4*m*B) by positivity)
  have he' : ∀ᶠ u in nhds (0:ℝ), |Real.sin u-u| ≤ η/(4*m*B)*|u| := by
    simpa [Real.norm_eq_abs] using he
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp he'
  let w := δ/(2*B)
  have hw : 0 < w := by positivity
  let a := m/w
  have ha : 0 < a := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (8*a/η)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  refine ⟨scale a (approx w n), good_scale ha (good_approx w n), ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have hwt : 0 ≤ w*t := mul_nonneg hw.le ht0
  have hsmall : dist (w*t) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hwt]
    have h := mul_le_mul_of_nonneg_left ht.2 hw.le
    have hh : w*B = δ/2 := by dsimp [w]; field_simp
    linarith
  have hs := hδ' hsmall
  rw [abs_of_nonneg hwt] at hs
  have hs' : abs (|Real.sin (w*t)| - w*t) ≤ η/(4*m*B)*(w*t) := by
    refine le_trans ?_ hs
    simpa only [abs_of_nonneg hwt] using abs_abs_sub_abs_le_abs_sub (Real.sin (w*t)) (w*t)
  have hs'' : a * abs (|Real.sin (w*t)| - w*t) ≤ η/4 := by
    refine (mul_le_mul_of_nonneg_left hs' ha.le).trans ?_
    have heq : a * (η/(4*m*B)*(w*t)) = (η/4/B)*t := by
      dsimp [a]
      field_simp
    rw [heq]
    apply (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ η/4/B)).trans
    field_simp
    norm_num
  have hab (u : ℝ) :
      0 ≤ 1 - |Real.sin (w*u)| - value (approx w n) u ∧
        a * (1 - |Real.sin (w*u)| - value (approx w n) u) ≤ η/4 := by
    obtain ⟨_,hv,hh⟩ := approx_bounds w u n
    have hv' := sub_nonneg.mpr hv
    refine ⟨hv',?_⟩
    have h₁ : 8*a < (n:ℝ)*η := (div_lt_iff₀ hη).mp hn
    have h₂ := mul_le_mul_of_nonneg_right h₁.le hv'
    have h₃ := mul_le_mul_of_nonneg_left hh hη.le
    nlinarith
  obtain ⟨h0,h0'⟩ := hab 0
  obtain ⟨ht',ht''⟩ := hab t
  simp only [mul_zero, Real.sin_zero, abs_zero, sub_zero] at h0 h0'
  have hat : a * (w*t) = m*t := by dsimp [a]; field_simp
  rw [abs_le] at hs'
  have hsin := (abs_le.mp (show |a*(|Real.sin (w*t)|-w*t)| ≤ η/4 by
    rw [abs_mul, abs_of_pos ha]; exact hs''))
  have h0a := mul_nonneg ha.le h0
  have hta := mul_nonneg ha.le ht'
  rw [value_scale, value_scale, abs_lt]
  constructor <;> nlinarith [hsin.1, hsin.2]

lemma travel {m X : ℝ} (hm : 0 ≤ m) (hX : 0 < X) :
    ApproximableOn (fun x => m*x) X := by
  intro ε hε
  obtain ⟨l,hl,happ⟩ := approx_linear m (X+1) (ε/2) hm (by linarith) (by positivity)
  let d := min (1/2) (ε/(4*(m+2)))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd1 : d ≤ 1/2 := min_le_left _ _
  have hd2 : (m+2)*d ≤ ε/4 := by
    have h := min_le_right (1/2:ℝ) (ε/(4*(m+2)))
    have hh := (le_div_iff₀ (show 0 < 4*(m+2) by positivity)).mp h
    linarith
  obtain ⟨n,r,s,c,A,k,hn,hr,hrn,hrl,hk,hA,hc⟩ :=
    rolling (balanced l) (good_balanced hl) d hd
  rw [balanced_moment, sub_zero] at hk
  have hk' : k = -(1/d) := by
    rw [← neg_div]
    apply (eq_div_iff (ne_of_gt hd)).2
    linarith 
  let x := fun t : ℝ => t-d*Real.sin (t/d)
  have hxy (t : ℝ) :
      (track n r c A t).re = x t ∧
      (track n r c A t).im = value l 0-value l t+d*(1-Real.cos (t/d)) := by
    rw [track, rim, hrn, hA, hc, hk', add_zero]
    have h : -(1/d)*t = -(t/d) := by ring
    rw [h]
    simp [x, Complex.add_re, Complex.sub_re, Complex.mul_re, U_re, balanced_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, U_im, balanced_im, Real.cos_neg,
      Real.sin_neg]
    ring
  have hxD (t : ℝ) : HasDerivAt x (1-Real.cos (t/d)) t := by
    have hh := (Real.hasDerivAt_sin (t/d)).comp t ((hasDerivAt_id t).div_const d)
    have h := (hasDerivAt_id t).sub (hh.const_mul d)
    change HasDerivAt x (1 - d * (Real.cos (t/d) * (1/d))) t at h
    convert h using 1
    field_simp [hd.ne']
  have hxM : Monotone x :=
    monotone_of_deriv_nonneg (fun t => (hxD t).differentiableAt) (fun t => by
      rw [(hxD t).deriv]
      exact sub_nonneg.mpr (Real.cos_le_one _))
  have hxC : Continuous x := by dsimp [x]; fun_prop
  have hx0 : x 0 = 0 := by simp [x]
  have hend : X ≤ x (X+1) := by
    have h := mul_le_mul_of_nonneg_left (Real.sin_le_one ((X+1)/d)) hd.le
    dsimp [x]
    linarith
  obtain ⟨T,hT,hTX⟩ := intermediate_value_Icc (show (0:ℝ) ≤ X+1 by linarith) hxC.continuousOn
    (show X ∈ Set.Icc (x 0) (x (X+1)) from ⟨by rw [hx0]; exact hX.le,hend⟩)
  refine ⟨n,r,s,c,A,T,hn,hr,hrn ▸ hd,hrl,hT.1,?_,(hxy T).1.trans hTX⟩
  intro t ht
  obtain ⟨hx,hy⟩ := hxy t
  rw [hx,hy]
  refine ⟨by simpa only [hx0] using hxM ht.1,by simpa only [hTX] using hxM ht.2,?_⟩
  have h := happ t ⟨ht.1,ht.2.trans hT.2⟩
  have hc := Real.cos_le_one (t/d)
  have hc' := Real.neg_one_le_cos (t/d)
  have hy0 := mul_nonneg hd.le (sub_nonneg.mpr hc)
  have hy1 := mul_le_mul_of_nonneg_left (show 1-Real.cos (t/d) ≤ 2 by linarith) hd.le
  have hs := Real.abs_sin_le_one (t/d)
  have hs' : |m*d*Real.sin (t/d)| ≤ m*d := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hm hd.le)]
    simpa using mul_le_mul_of_nonneg_left hs (mul_nonneg hm hd.le)
  dsimp [x]
  rw [abs_lt] at h ⊢
  rw [abs_le] at hs'
  constructor <;> nlinarith [h.1,h.2,hs'.1,hs'.2]

end RollingProof

theorem OMA.solution : type_of% @OMA.S_mo_75205.main := by
  intro m X hX
  constructor
  · intro h
    by_contra! hm
    obtain ⟨n,r,s,c,A,T,hn,hr,hrn,hrl,hT,ht,hend⟩ :=
      h (-m*X) (mul_pos (neg_pos.mpr hm) hX)
    have hh := (ht T ⟨hT,le_rfl⟩).2.2
    rw [hend] at hh
    have hy := RollingProof.height hn hrn hrl T
    rw [abs_of_nonneg (sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg hm.le hX.le) hy))] at hh
    linarith
  · intro hm
    exact RollingProof.travel hm hX
