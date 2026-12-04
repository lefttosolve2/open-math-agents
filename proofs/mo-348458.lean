import OMAStatements.S_mo_348458
import Mathlib
open OMA.S_mo_348458 OMA.S_mo_348458.LexTriangle OMA.S_mo_348458.LexSharp
private lemma uniqueM {S : Set Point} {s : Equiv.Perm (Fin 3)} {x y} (hx : OrderedMin S s x) (hy : OrderedMin S s y) : x = y := by
  have H (i : Fin 3) : x (s i) = y (s i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih => exact le_antisymm (hx.2 i y hy.1 (fun j h => (ih j h).symm)) (hy.2 i x hx.1 ih)
  funext j
  simpa using H (s.symm j)
private lemma bary {t u : ℝ} {z : Point} (h : z ∈ P t u) : ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ a+b+d=1 ∧ z = a • A t + b • B t + d • D u := by
  apply convexHull_min _ _ h
  · intro x hx
    rcases hx with (rfl|rfl|hx)
    · exact ⟨1,0,0,by norm_num⟩
    · exact ⟨0,1,0,by norm_num⟩
    · obtain rfl : x = D u := hx
      exact ⟨0,0,1,by norm_num⟩
  · intro x hx y hy p q hp hq hpq
    obtain ⟨a,b,d,ha,hb,hd,hs,rfl⟩ := hx
    obtain ⟨e,f,g,he,hf,hg,hr,rfl⟩ := hy
    refine ⟨p*a+q*e,p*b+q*f,p*d+q*g,by positivity,by positivity,by positivity,?_,?_⟩
    · linear_combination p*hs+q*hr+hpq
    · funext j; simp; ring

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_348458.main := by
  classical
  constructor
  · intro n S c b K t hb hK ht hn hc hall s hs hrest x hx z hz
    let k := s 0
    have hmin : x k ≤ z k := hx.2 0 z hz (by simp)
    have bound (v : Fin (n+1) → ℝ) (hv : v ∈ S) : (∑ i, c i*v i) ≤ K*(∑ i, v i)+(c k-K)*v k := by
      rw [Finset.mul_sum, ← Finset.sum_add_sum_compl ({k} : Finset _) (fun i => c i*v i), ← Finset.sum_add_sum_compl ({k} : Finset _) (fun i => K*v i)]
      simp only [Finset.sum_singleton]
      have hh := Finset.sum_le_sum (s := ({k} : Finset _)ᶜ) (fun i hi => mul_le_mul_of_nonneg_right (hrest i (by simpa using hi)) (hn v hv i))
      linarith
    have low : b*(∑ i,z i)+(c k-K)*z k ≤ ∑ i,c i*z i := by
      rw [Finset.mul_sum, ← Finset.sum_add_sum_compl ({k} : Finset _) (fun i => c i*z i), ← Finset.sum_add_sum_compl ({k} : Finset _) (fun i => b*z i)]
      simp only [Finset.sum_singleton]
      have hh := Finset.sum_le_sum (s := ({k} : Finset _)ᶜ) (fun i _ => mul_le_mul_of_nonneg_right (hc i) (hn z hz i))
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) (hn z hz k)]
    have he : 0 ≤ c k-K := sub_nonneg.mpr hs
    have htk : b ≤ t*K := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ K by linarith)]
    calc
      _ ≤ b*(K*(∑ i,x i)+(c k-K)*x k) := by gcongr; exact bound x hx.1
      _ ≤ b*(K*(t*∑ i,z i)+(c k-K)*z k) := by gcongr <;> first | linarith | exact hall s x hx z hz
      _ ≤ (t*K)*(b*(∑ i,z i)+(c k-K)*z k) := by nlinarith [mul_nonneg (sub_nonneg.mpr htk) (mul_nonneg he (hn z hz k))]
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by linarith)
  · intro b K M t C hb hk hm ht hC hgap
    have ev : ∀ᶠ u : ℝ in nhds 0, C*(M*u+K*u+b*(1-2*u)) < t*K := by
      apply ContinuousAt.eventually_lt (f := fun u : ℝ => C*(M*u+K*u+b*(1-2*u))) (g := fun _ => t*K) (by fun_prop) (by fun_prop)
      simpa using hgap
    obtain ⟨u,hu,hu2,hcost⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ nhdsWithin 0 (Set.Ioi 0)) ((eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)).and ev |>.filter_mono nhdsWithin_le_nhds)).exists
    change 0 < u at hu
    have hd : 0 < 1-2*u := by linarith
    have mem (x : Point) (h : x ∈ ({A t,B t,D u} : Set Point)) : x ∈ P t u := subset_convexHull ℝ _ h
    have ht' : 0 < t := by linarith
    have hk' : 0 < K := by linarith
    have hm' : 0 < M := by linarith
    have coords {z : Point} (hz : z ∈ P t u) : ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ a+b+d=1 ∧ z 0=a*t+d*u ∧ z 1=b*t+d*u ∧ z 2=d*(1-2*u) := by
      obtain ⟨a,b,d,ha,hb',hd',hs,rfl⟩ := bary hz
      exact ⟨a,b,d,ha,hb',hd',hs,by simp [A,B,D]⟩
    have nn (z) (hz : z ∈ P t u) (i : Fin 3) : 0 ≤ z i := by
      obtain ⟨a,b,d,ha,hb',hd',hs,h0,h1,h2⟩ := coords hz
      fin_cases i
      · change 0 ≤ z 0; rw [h0]; positivity
      · change 0 ≤ z 1; rw [h1]; positivity
      · change 0 ≤ z 2; rw [h2]; positivity
    refine ⟨u,hu,hu2,nn,mem _ (by simp),by simp [D,Fin.sum_univ_three]; ring,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨a,b,d,ha,hb',hd',hs,h0,h1,h2⟩ := coords hz
      simp [Fin.sum_univ_three,h0,h1,h2]; nlinarith [mul_nonneg (add_nonneg ha hb') (sub_nonneg.mpr ht)]
    · simp [cost,weights,D,Fin.sum_univ_three]; positivity
    all_goals intro s
    all_goals
      have build (p q : Fin 3) (hpq : s.symm p < s.symm q) (w : Point) (hw : w ∈ P t u) (zero : ∀ j, j ≠ q → w j = 0) (face : ∀ z ∈ P t u, z p = 0 → z = w) : OrderedMin (P t u) s w := by
        refine ⟨hw, fun i z hz prev => ?_⟩
        by_cases hi : s i = q
        · have hi' : i = s.symm q := by rw [← hi]; simp
          have hh := prev (s.symm p) (hi' ▸ hpq)
          simp only [Equiv.apply_symm_apply] at hh
          have hne : p ≠ q := fun e => (e ▸ hpq).false
          rw [face z hz (hh.trans (zero p hne))]
        · rw [zero _ hi]; exact nn _ hz _
      have faces (z) (hz : z ∈ P t u) : (z 0 = 0 → z = B t) ∧ (z 1 = 0 → z = A t) := by
        obtain ⟨a,e,d,ha,he,hd',hs,h0,h1,h2⟩ := coords hz
        constructor <;> intro h
        · have dd : d = 0 := by by_contra H; nlinarith [mul_nonneg ha ht'.le,mul_pos (lt_of_le_of_ne hd' (Ne.symm H)) hu]
          have aa : a=0 := by apply (mul_eq_zero.mp (show a*t=0 by rw [dd] at h0; linarith [show (0:ℝ)*u=0 by ring])).resolve_right ht'.ne'
          subst a; subst d; funext j; fin_cases j <;> simp_all [B]
        · have dd : d = 0 := by by_contra H; nlinarith [mul_nonneg he (show 0 ≤ t by linarith),mul_pos (lt_of_le_of_ne hd' (Ne.symm H)) hu]
          have ee : e=0 := by apply (mul_eq_zero.mp (show e*t=0 by rw [dd] at h1; linarith [show (0:ℝ)*u=0 by ring])).resolve_right ht'.ne'
          subst e; subst d; funext j; fin_cases j <;> simp_all [A]
      have choice : ∃ w, OrderedMin (P t u) s w ∧ (w=A t ∨ w=B t) := by
        rcases lt_or_gt_of_ne (show s.symm 0 ≠ s.symm 1 from fun h => (by decide : (0:Fin 3) ≠ 1) (s.symm.injective h)) with h|h
        · exact ⟨_,build 0 1 h _ (mem _ (by simp)) (by intro j hj; fin_cases j <;> simp_all [B]) (fun z hz => (faces z hz).1),Or.inr rfl⟩
        · exact ⟨_,build 1 0 h _ (mem _ (by simp)) (by intro j hj; fin_cases j <;> simp_all [A]) (fun z hz => (faces z hz).2),Or.inl rfl⟩
      obtain ⟨w,hw,hw'⟩ := choice
    · exact ⟨w,hw,fun y hy => uniqueM hy hw⟩
    · intro x hx; obtain rfl := uniqueM hx hw
      rcases hw' with rfl|rfl <;> simp [A,B,D,cost,weights,Fin.sum_univ_three] <;> nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ t by linarith)]
