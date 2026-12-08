import OMAStatements.S_arxiv_2301_09699
import Mathlib.Tactic.FieldSimp

open Set Filter Finset Real Polynomial Lagrange
open scoped Topology

namespace Proof_S_arxiv_2301_09699

noncomputable section

def q5 (t : ℝ) := log (Gamma t)
def q4 (N : ℕ) (t : ℝ) := BohrMollerup.logGammaSeq t N
def q9 (N : ℕ) (t : ℝ) :=
  log (N : ℝ) - ∑ i ∈ range (N + 1), (t + i)⁻¹

lemma q27 {t : ℝ} (ht : 0 < t) :
    HasDerivAt q5 (deriv Gamma t / Gamma t) t := by
  have hd : DifferentiableAt ℝ Gamma t :=
    differentiableAt_Gamma (fun i => by
      have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith)
  exact hd.hasDerivAt.log (Gamma_pos_of_pos ht).ne'

lemma q75 {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ q5 t := (q27 ht).differentiableAt

lemma q7 (N : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (q4 N) (q9 N t) t := by
  have h (i : ℕ) : HasDerivAt (fun u : ℝ => log (u + i)) (t + i)⁻¹ t := by
    have hp : 0 < t + (i : ℝ) := by positivity
    simpa [one_div] using ((hasDerivAt_id t).add_const (i : ℝ)).log hp.ne'
  change HasDerivAt (fun u : ℝ => u * log (N : ℝ) + log (N.factorial : ℝ) -
    ∑ i ∈ range (N + 1), log (u + i)) _ t
  simpa [q9] using
    (((hasDerivAt_id t).mul_const (log (N : ℝ))).add_const
      (log (N.factorial : ℝ))).fun_sub (HasDerivAt.fun_sum fun i _ => h i)

lemma q61 (N : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (q9 N) (∑ i ∈ range (N + 1), ((t + i)⁻¹)^2) t := by
  have h (i : ℕ) : HasDerivAt (fun u : ℝ => (u + i)⁻¹) (-((t + i)⁻¹)^2) t := by
    have hp : 0 < t + (i : ℝ) := by positivity
    simpa [div_eq_mul_inv, inv_pow] using ((hasDerivAt_id t).add_const (i : ℝ)).fun_inv hp.ne'
  change HasDerivAt (fun u : ℝ => log (N : ℝ) - ∑ i ∈ range (N + 1), (u + i)⁻¹) _ t
  simpa [sum_neg_distrib] using
    (hasDerivAt_const t (log (N : ℝ))).fun_sub (HasDerivAt.fun_sum fun i _ => h i)


lemma q21 (N : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun t => q4 N t + log t) := by
  have yc (i : ℕ) : ConcaveOn ℝ (Ioi 0) (fun t : ℝ => log (t + i)) := by
    refine (strictConcaveOn_log_Ioi.concaveOn.translate_left (i : ℝ)).subset ?_ (convex_Ioi _)
    intro t ht
    change 0 < (i : ℝ) + t
    have h : 0 < t := ht
    positivity
  have yx (m : ℕ) :
      ConcaveOn ℝ (Ioi 0) (fun t => ∑ i ∈ range m, log (t + (i : ℝ) + 1)) := by
    induction m with
    | zero => simpa using (concaveOn_const (c := (0 : ℝ)) (convex_Ioi (0 : ℝ)))
    | succ m hm =>
        refine (hm.add (yc (m + 1))).congr ?_
        intro t _
        simp [sum_range_succ, Nat.cast_add, add_assoc]
  have yy : ConvexOn ℝ (Ioi 0) (fun t : ℝ => t * log (N : ℝ) + log (N.factorial : ℝ)) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    linear_combination -(log (N.factorial : ℝ)) * hab
  refine (yy.sub (yx N)).congr ?_
  intro t _
  simp [q4, BohrMollerup.logGammaSeq, sum_range_succ', Nat.cast_add_one, add_assoc]
  ring

lemma q18 (N : ℕ) : StrictConvexOn ℝ (Ioi 0) (q4 N) :=
  ((q21 N).sub_strictConcaveOn strictConcaveOn_log_Ioi).congr (fun _ _ => by simp)

lemma q22 : StrictConvexOn ℝ (Ioi 0) q5 := by
  have h : ConvexOn ℝ (Ioi 0) (fun t => q5 t + log t) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
    exact le_of_tendsto_of_tendsto
      ((BohrMollerup.tendsto_log_gamma hz).add_const _)
      (((BohrMollerup.tendsto_log_gamma hx).add_const _).const_smul a |>.add
        ((BohrMollerup.tendsto_log_gamma hy).add_const _ |>.const_smul b))
      (Eventually.of_forall fun N => (q21 N).2 hx hy ha hb hab)
  exact (h.sub_strictConcaveOn strictConcaveOn_log_Ioi).congr (fun _ _ => by simp)

lemma q10 {F : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF : StrictConvexOn ℝ (Ioi 0) F)
    (hd : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ F t)
    (hc' : 0 ≤ deriv F c) :
    StrictMonoOn F (Ici c) ∧ SurjOn F (Ioi c) (Ioi (F c)) := by
  have hs {u v : ℝ} (hu : c ≤ u) (huv : u < v) : F u < F v := by
    have hc0 : c ∈ Ioi (0 : ℝ) := hc
    have hu0 : u ∈ Ioi (0 : ℝ) := hc.trans_le hu
    have hv0 : v ∈ Ioi (0 : ℝ) := hu0.trans huv
    have hd0 : 0 ≤ deriv F u :=
      hc'.trans ((hF.strictMonoOn_deriv hd).monotoneOn hc0 hu0 hu)
    have hh := hd0.trans_lt (hF.deriv_lt_slope hu0 hv0 huv (hd u hu0))
    rwa [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr huv), sub_pos] at hh
  refine ⟨fun _ hu _ _ huv => hs hu huv, ?_⟩
  intro z hz
  have hd1 : 0 < deriv F (c + 1) :=
    hc'.trans_lt (hF.strictMonoOn_deriv hd hc (by change 0 < c + 1; linarith) (by linarith))
  let v := c + 1 + (|z - F (c + 1)| + 1) / deriv F (c + 1)
  have hv : c + 1 < v := by
    dsimp [v]
    have : 0 < (|z - F (c + 1)| + 1) / deriv F (c + 1) := by positivity
    linarith
  have hp : 0 < v - (c + 1) := sub_pos.mpr hv
  have ye := hF.convexOn.deriv_le_slope (show 0 < c + 1 by linarith)
    (show 0 < v by linarith) hv (hd _ (by linarith))
  rw [slope_def_field, le_div_iff₀ hp] at ye
  have hv' : deriv F (c + 1) * (v - (c + 1)) = |z - F (c + 1)| + 1 := by
    dsimp [v]
    field_simp
    ring
  rw [hv'] at ye
  have hzv : z ≤ F v := by linarith [le_abs_self (z - F (c + 1))]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by linarith : c ≤ v)
    (fun t ht => (hd t (hc.trans_le ht.1)).continuousAt.continuousWithinAt)
    (show z ∈ Icc (F c) (F v) from ⟨hz.le, hzv⟩)
  have hct : c < t := lt_of_le_of_ne ht.1 (by
    intro h
    subst t
    exact hz.ne he)
  exact ⟨t, hct, he⟩

def q8 (F : ℝ → ℝ) (c : ℝ) := Function.invFunOn F (Ioi c)

lemma q6 {F : ℝ → ℝ} {c z : ℝ}
    (hF : SurjOn F (Ioi c) (Ioi (F c))) (hz : F c < z) :
    c < q8 F c z ∧ F (q8 F c z) = z := by
  obtain ⟨t, ht, rfl⟩ := hF hz
  exact ⟨Function.invFunOn_mem ⟨t, ht, rfl⟩, Function.invFunOn_eq ⟨t, ht, rfl⟩⟩

lemma q62 {F : ℝ → ℝ} {c z : ℝ}
    (hm : StrictMonoOn F (Ici c)) (hs : SurjOn F (Ioi c) (Ioi (F c)))
    (hz : F c < z) : ContinuousAt (q8 F c) z := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (s := Ioi (F c))
    (fun x hx y hy _ => ?_) (Ioi_mem_nhds hz)
    (mem_of_superset (Ioi_mem_nhds (q6 hs hz).1) fun t ht => ?_)
  · by_contra! h
    have := hm (q6 hs hy).1.le (q6 hs hx).1.le h
    rw [(q6 hs hx).2, (q6 hs hy).2] at this
    linarith
  · have ht' : c ≤ t := le_of_lt ht
    have h := hm self_mem_Ici ht' ht
    exact ⟨F t, h, hm.injOn (q6 hs h).1.le ht' (q6 hs h).2⟩

lemma q57 {F : ℝ → ℝ} {A : ℕ → ℝ → ℝ} {c z : ℝ}
    (hc : 0 < c) (hF : SurjOn F (Ioi c) (Ioi (F c)))
    (hm : StrictMonoOn F (Ici c)) (hz : F c < z)
    (hA : ∀ᶠ n in atTop, StrictMonoOn (A n) (Ici c) ∧ SurjOn (A n) (Ioi c) (Ioi (A n c)))
    (ht : ∀ t : ℝ, 0 < t → Tendsto (fun n => A n t) atTop (𝓝 (F t))) :
    Tendsto (fun n => q8 (A n) c z) atTop (𝓝 (q8 F c z)) := by
  have hy := q6 hF hz
  refine tendsto_order.2 ⟨fun a ha => ?_, fun v hv => ?_⟩
  · obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u, a ≤ u ∧ c < u ∧ u < q8 F c z :=
      ⟨max a ((c + q8 F c z)/2), le_max_left _ _, lt_max_of_lt_right (by linarith [hy.1]),
        max_lt ha (by linarith [hy.1])⟩
    have hFu : F u < z := hy.2 ▸ hm hu2.le hy.1.le hu3
    filter_upwards [hA, (ht u (hc.trans hu2)).eventually_lt_const hFu,
      (ht c hc).eventually_lt_const hz] with n hn hnu hnc
    have hws := q6 hn.2 hnc
    exact hu1.trans_lt (lt_of_not_ge fun hh =>
      hnu.not_ge (hws.2 ▸ hn.1.monotoneOn hws.1.le hu2.le hh))
  · have hFv : z < F v := hy.2 ▸ hm hy.1.le (hy.1.trans hv).le hv
    filter_upwards [hA, (ht v (hc.trans (hy.1.trans hv))).eventually_const_lt hFv,
      (ht c hc).eventually_lt_const hz] with n hn hnv hnc
    have hws := q6 hn.2 hnc
    exact lt_of_not_ge fun hh =>
      hnv.not_ge (hws.2 ▸ hn.1.monotoneOn (hy.1.trans hv).le hws.1.le hh)

inductive Weight
  | zero
  | recip (i : ℕ)
  | slopeInv
  | add (u v : Weight)
  | mul (u v : Weight)

def Weight.val (N : ℕ) (t : ℝ) : Weight → ℝ
  | .zero => 0
  | .recip i => (t + i)⁻¹
  | .slopeInv => (q9 N t)⁻¹
  | .add u v => u.val N t + v.val N t
  | .mul u v => u.val N t * v.val N t

def q24 : ℕ → Weight
  | 0 => .zero
  | n + 1 => .add (q24 n) (.mul (.recip n) (.recip n))

lemma q52 (N n : ℕ) (t : ℝ) :
    (q24 n).val N t = ∑ i ∈ range n, ((t + i)⁻¹)^2 := by
  induction n with
  | zero => simp [q24, Weight.val]
  | succ n ih => simp [q24, Weight.val, ih, sum_range_succ, pow_two]

def Weight.next (N : ℕ) : Weight → Weight
  | .zero => .zero
  | .recip i => .mul (.recip i) (.recip i)
  | .slopeInv => .mul (.mul .slopeInv .slopeInv) (q24 (N + 1))
  | .add u v => .add (u.next N) (v.next N)
  | .mul u v => .add (.mul (u.next N) v) (.mul u (v.next N))

lemma q53 (N : ℕ) {t : ℝ} (ht : 0 < t) (hs : 0 < q9 N t)
    (w : Weight) : 0 ≤ w.val N t := by
  induction w with
  | zero => simp [Weight.val]
  | recip i => simp only [Weight.val]; positivity
  | slopeInv => exact inv_nonneg.mpr hs.le
  | add u v hu hv => exact add_nonneg hu hv
  | mul u v hu hv => exact mul_nonneg hu hv

lemma q58 (N : ℕ) {t : ℝ} (ht : 0 < t) (hs : 0 < q9 N t)
    (w : Weight) :
    HasDerivAt (fun u => w.val N u) (-((w.next N).val N t)) t := by
  induction w with
  | zero => simpa [Weight.val, Weight.next] using hasDerivAt_const t (0 : ℝ)
  | recip i =>
      have hp : 0 < t + (i : ℝ) := by positivity
      simpa [Weight.val, Weight.next, div_eq_mul_inv, inv_pow, pow_two] using
        ((hasDerivAt_id t).add_const (i : ℝ)).fun_inv hp.ne'
  | slopeInv =>
      convert! (q61 N ht).fun_inv hs.ne' using 1
      simp only [Weight.val, Weight.next, q52, div_eq_mul_inv, pow_two]
      ring
  | add u v hu hv =>
      convert! hu.fun_add hv using 1
      simp only [Weight.val, Weight.next]
      ring
  | mul u v hu hv =>
      convert! hu.fun_mul hv using 1
      simp only [Weight.val, Weight.next]
      ring

def q19 (N : ℕ) : ℕ → Weight
  | 0 => .slopeInv
  | n + 1 => .mul ((q19 N n).next N) .slopeInv

def q3 (N : ℕ) (c : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun z => q8 (q4 N) c z - 2
  | n + 1 => fun z => (-1 : ℝ)^n * (q19 N n).val N (q8 (q4 N) c z)

lemma q71 (N : ℕ) {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ (q4 N) t :=
  (q7 N ht).differentiableAt

lemma q70 {N : ℕ} {c z : ℝ} (hc : 0 < c) (h : 0 < q9 N c) (hz : q4 N c < z) :
    (StrictMonoOn (q4 N) (Ici c) ∧ SurjOn (q4 N) (Ioi c) (Ioi (q4 N c))) ∧
      0 < q8 (q4 N) c z ∧ 0 < q9 N (q8 (q4 N) c z) := by
  have hB := q10 hc (q18 N) (fun _ => q71 N) (by rw [(q7 N hc).deriv]; exact h.le)
  have hy := (q6 hB.2 hz).1
  have hhy := hc.trans hy
  have hp := (q18 N).strictMonoOn_deriv (fun _ => q71 N) hc hhy hy
  rw [(q7 N hc).deriv, (q7 N hhy).deriv] at hp
  exact ⟨hB, hhy, h.trans hp⟩

lemma q43 {N : ℕ} {c z : ℝ} (hc : 0 < c)
    (h : 0 < q9 N c) (hz : q4 N c < z) :
    HasDerivAt (q8 (q4 N) c) (q9 N (q8 (q4 N) c z))⁻¹ z := by
  obtain ⟨hB, hhy, hp⟩ := q70 hc h hz
  exact (q7 N hhy).of_local_left_inverse (q62 hB.1 hB.2 hz)
    hp.ne' ((eventually_gt_nhds hz).mono fun _ hw => (q6 hB.2 hw).2)

lemma q46 {N : ℕ} {c z : ℝ} (hc : 0 < c)
    (h : 0 < q9 N c) (hz : q4 N c < z) (n : ℕ) :
    HasDerivAt (q3 N c n) (q3 N c (n + 1) z) z := by
  have hg := q43 hc h hz
  cases n with
  | zero => simpa [q3, q19, Weight.val] using hg.sub_const 2
  | succ n =>
      obtain ⟨_, hhy, hp⟩ := q70 hc h hz
      convert! (((q58 N hhy hp (q19 N n)).comp z hg).const_mul ((-1 : ℝ)^n)) using 1
      all_goals simp [q3, q19, Weight.val, pow_succ]

lemma q54 {N : ℕ} {c z : ℝ} (hc : 0 < c)
    (h : 0 < q9 N c) (hz : q4 N c < z) (n : ℕ) :
    0 ≤ (-1 : ℝ)^n * q3 N c (n + 1) z := by
  obtain ⟨_, hhy, hp⟩ := q70 hc h hz
  simp only [q3, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  exact q53 N hhy hp _

lemma q47 (b : ℝ) (n : ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k t, b < t → HasDerivAt (g k) (g (k + 1) t) t)
    (r : Fin (n + 1) → ℝ) (hr : StrictMono r)
    (hb : ∀ i, b < r i) (hz : ∀ i, g 0 (r i) = 0) :
    ∃ t, b < t ∧ g n t = 0 := by
  induction n generalizing g with
  | zero => exact ⟨r 0, hb 0, hz 0⟩
  | succ n ih =>
      have hex (i : Fin (n + 1)) :
          ∃ t ∈ Ioo (r i.castSucc) (r i.succ), g 1 t = 0 := by
        have hi : i.castSucc < i.succ := by exact Nat.lt_succ_self i.val
        refine exists_hasDerivAt_eq_zero (hr hi) (fun t ht => ?_)
          ((hz i.castSucc).trans (hz i.succ).symm) (fun t ht => hg 0 t ((hb _).trans ht.1))
        exact (hg 0 t ((hb _).trans_le ht.1)).continuousAt.continuousWithinAt
      choose w hw hwz using hex
      have yr : StrictMono w := by
        intro i j hij
        have hle : i.succ ≤ j.castSucc := by
          exact Nat.succ_le_of_lt hij
        exact ((hw i).2.trans_le (hr.monotone hle)).trans (hw j).1
      obtain ⟨t, ht, hz⟩ := ih (fun k => g (k + 1)) (fun k t ht => hg (k + 1) t ht)
        w yr (fun i => (hb _).trans (hw i).1) hwz
      exact ⟨t, ht, hz⟩

lemma q33 {P : ℝ[X]} {n : ℕ} (h : P.natDegree ≤ n) (t : ℝ) :
    ((derivative^[n]) P).eval t = (n.factorial : ℝ) * P.coeff n := by
  have yz : ((derivative^[n]) P).natDegree ≤ 0 :=
    (natDegree_iterate_derivative P n).trans (by omega)
  rw [eq_C_of_natDegree_le_zero yz, eval_C, coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]


lemma q25 (b : ℝ) (n : ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k t, b < t → HasDerivAt (g k) (g (k + 1) t) t)
    (y0 : ∀ t, b < t → 0 ≤ (-1 : ℝ)^n * g (n + 1) t)
    (s : Finset ℝ) (ya : s.card = n + 2) (hb : ∀ t ∈ s, b < t)
    (P : ℝ[X]) (hP : P.natDegree ≤ n + 1) (he : ∀ t ∈ s, P.eval t = g 0 t) :
    0 ≤ (-1 : ℝ)^n * P.coeff (n + 1) := by
  let G : ℕ → ℝ → ℝ := fun k t => g k t - ((derivative^[k]) P).eval t
  have hG k t (ht : b < t) : HasDerivAt (G k) (G (k + 1) t) t := by
    simpa [G, Function.iterate_succ_apply'] using
      (hg k t ht).fun_sub (((derivative^[k]) P).hasDerivAt t)
  let r := s.orderEmbOfFin ya
  have hr i : r i ∈ s := s.orderEmbOfFin_mem ya i
  obtain ⟨t, ht, yf⟩ := q47 b (n + 1) G hG r r.strictMono
    (fun i => hb _ (hr i)) (fun i => sub_eq_zero.mpr (he _ (hr i)).symm)
  have heq : g (n + 1) t = ((n + 1).factorial : ℝ) * P.coeff (n + 1) :=
    (sub_eq_zero.mp yf).trans (q33 hP t)
  have yh := y0 t ht
  rw [heq, mul_left_comm] at yh
  exact nonneg_of_mul_nonneg_right yh (by positivity)


def q1 (f : ℝ → ℝ) (s : Finset ℝ) : ℝ[X] := interpolate s id f
def q2 (f : ℝ → ℝ) (s : Finset ℝ) (n : ℕ) := (q1 f s).coeff n

lemma q28 (f : ℝ → ℝ) (s : Finset ℝ) : (q1 f s).degree < s.card :=
  degree_interpolate_lt f (injOn_id _)

lemma q44 {f : ℝ → ℝ} {s : Finset ℝ} {t : ℝ} (ht : t ∈ s) :
    (q1 f s).eval t = f t :=
  eval_interpolate_at_node f (injOn_id _) ht

lemma q49 (f : ℝ → ℝ) (s : Finset ℝ) :
    q2 f s (s.card - 1) = ∑ t ∈ s, f t / ∏ u ∈ s.erase t, (t - u) := by
  rw [q2, coeff_eq_sum (v := id) (injOn_id _) (q28 f s)]
  exact sum_congr rfl fun t ht => by simp only [id_eq, q44 ht]

lemma q64 {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {s : Finset ℝ} {n : ℕ}
    (hn : s.card = n + 1) (h : ∀ t ∈ s, Tendsto (fun N => F N t) atTop (𝓝 (f t))) :
    Tendsto (fun N => q2 (F N) s n) atTop (𝓝 (q2 f s n)) := by
  have he (g : ℝ → ℝ) := q49 g s
  have y1 : s.card - 1 = n := by omega
  simp_rw [y1] at he
  simp_rw [he]
  exact tendsto_finsetSum _ (fun t ht => (h t ht).div_const _)

lemma q29 (f : ℝ → ℝ) (s : Finset ℝ) {t : ℝ} (ht : t ∉ s) :
    q1 f (insert t s) = q1 f s + C (q2 f (insert t s) s.card) * nodal s id := by
  let Q := nodal s (id : ℝ → ℝ)
  have hQ : Q.eval t ≠ 0 :=
    eval_nodal_not_at_node (fun u hu => by exact fun h => ht (h.symm ▸ hu))
  let d := (f t - (q1 f s).eval t) / Q.eval t
  let P := q1 f s + C d * Q
  have ya : (insert t s).card = s.card + 1 := card_insert_of_notMem ht
  have hP : P.degree < ((insert t s).card : WithBot ℕ) := by
    rw [ya]
    have h : P.degree ≤ (s.card : WithBot ℕ) := by
      refine (degree_add_le _ _).trans (max_le (q28 f s).le ?_)
      simpa [Q] using degree_mul_le_of_le (degree_C_le (a := d))
        (show Q.degree ≤ (s.card : WithBot ℕ) by simp [Q])
    exact h.trans_lt (by exact_mod_cast Nat.lt_succ_self s.card)
  have heq : P = q1 f (insert t s) := by
    apply eq_interpolate_of_eval_eq (v := id) f (injOn_id _) hP
    intro u hu
    simp only [id_eq, P, eval_add, eval_mul, eval_C]
    rcases mem_insert.mp hu with rfl | hu
    · dsimp only [d]
      field_simp
      ring
    · rw [q44 hu, show Q.eval u = 0 from eval_nodal_at_node (v := id) hu,
        mul_zero, add_zero]
  have yl : P.coeff s.card = d := by
    have hQ' : Q.coeff s.card = 1 := by
      rw [← show Q.natDegree = s.card from natDegree_nodal]
      exact (show Q.Monic from nodal_monic).coeff_natDegree
    simp only [P, coeff_add, coeff_C_mul, coeff_eq_zero_of_degree_lt (q28 f s),
      hQ', mul_one, zero_add]
  have hd : q2 f (insert t s) s.card = d := by rw [q2, ← heq, yl]
  rw [hd]
  exact heq.symm

lemma q30 (f : ℝ → ℝ) (s : Finset ℝ) {t : ℝ} (ht : t ∉ s) :
    f t - (q1 f s).eval t = q2 f (insert t s) s.card * ∏ u ∈ s, (t - u) := by
  have he := congrArg (eval t) (q29 f s ht)
  rw [q44 (mem_insert_self _ _), eval_add, eval_mul, eval_C, eval_nodal] at he
  simp only [id_eq] at he
  linarith only [he]


lemma q66 (f : ℝ → ℝ) (s : Finset ℝ) {b z : ℝ}
    (hb : b ∉ s) (hz : z ∉ s) (hbz : b < z) :
    q2 f (insert z s) s.card =
      q2 f (insert b s) s.card + (z - b) * q2 f (insert z (insert b s)) (s.card + 1) := by
  have hz' : z ∉ insert b s := by simp [hbz.ne', hz]
  have hne : (∏ u ∈ s, (z - u)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun u hu => sub_ne_zero.mpr (fun h => hz (h.symm ▸ hu)))
  have h := q30 f (insert b s) hz'
  have he := congrArg (eval z) (q29 f s hb)
  simp only [eval_add, eval_mul, eval_C, eval_nodal, id_eq] at he
  rw [he, card_insert_of_notMem hb, prod_insert hb] at h
  have h' := q30 f s hz
  apply mul_right_cancel₀ hne
  linear_combination h - h'

def q14 (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (s : Finset ℝ) (n : ℕ), s.card = n + 2 → (∀ t ∈ s, b < t) →
    0 ≤ (-1 : ℝ)^n * q2 f s (n + 1)

lemma q40 {a : ℝ} (ha : 0 < a) (hd : deriv q5 a = 0) :
    q14 (q5 a) (fun z => q8 q5 a z - 2) := by
  intro s n hn hs
  have hB := q10 ha q22 (fun _ => q75) (by rw [hd])
  have hne : s.Nonempty := card_pos.mp (by omega)
  let z := s.min' hne
  have hz : q5 a < z := hs _ (min'_mem _ _)
  obtain ⟨c, hac, hcy⟩ := exists_between (q6 hB.2 hz).1
  have hc := ha.trans hac
  have hcz : q5 c < z :=
    (q6 hB.2 hz).2 ▸ hB.1 hac.le (hac.trans hcy).le hcy
  have hdc : 0 < deriv q5 c := by
    rw [← hd]
    exact q22.strictMonoOn_deriv (fun _ => q75) ha hc hac
  have hC := q10 hc q22 (fun _ => q75) hdc.le
  obtain ⟨d, had, ym⟩ := exists_between hac
  have hc0 : 0 < d := ha.trans had
  have hlt : q5 d < q5 c := hB.1 had.le hac.le ym
  have yb (t : ℝ) (ht : 0 < t) : Tendsto (fun N => q4 N t) atTop (𝓝 (q5 t)) :=
    BohrMollerup.tendsto_log_gamma ht
  have hsl : ∀ᶠ N in atTop, 0 < q9 N c := by
    filter_upwards [(yb d hc0).eventually_lt (yb c hc) hlt] with N hN
    have y2 := (q18 N).convexOn.slope_le_of_hasDerivAt hc0 hc ym (q7 N hc)
    apply lt_of_lt_of_le _ y2
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr hN) (sub_pos.mpr ym)
  have hA : ∀ᶠ N in atTop, StrictMonoOn (q4 N) (Ici c) ∧
      SurjOn (q4 N) (Ioi c) (Ioi (q4 N c)) := hsl.mono fun N hN =>
    q10 hc (q18 N) (fun _ => q71 N)
      (by rw [(q7 N hc).deriv]; exact hN.le)
  have hbr (t : ℝ) (ht : t ∈ s) :
      Tendsto (fun N => q3 N c 0 t) atTop (𝓝 (q8 q5 a t - 2)) := by
    have hct := hcz.trans_le (min'_le _ _ ht)
    have hcB := q6 hC.2 hct
    have haB := q6 hB.2 (hs _ ht)
    have heq : q8 q5 c t = q8 q5 a t :=
      hB.1.injOn (hac.trans hcB.1).le haB.1.le (hcB.2.trans haB.2.symm)
    simpa only [q3, heq] using (q57 hc hC.2 hC.1 hct hA yb).sub_const 2
  have ys := q64 (n := n + 1) (by omega : s.card = (n + 1) + 1) hbr
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (ys.const_mul ((-1 : ℝ)^n))
  filter_upwards [hsl, (yb c hc).eventually_lt_const hcz] with N hN hNz
  have hp := q28 (q3 N c 0) s
  have hp' : (q1 (q3 N c 0) s).natDegree ≤ n + 1 := by
    by_cases h0 : q1 (q3 N c 0) s = 0
    · simp [h0]
    · rw [hn] at hp
      exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h0).mpr hp)
  exact q25 (q4 N c) n (q3 N c)
    (fun k t ht => q46 hc hN ht k) (fun _ ht => q54 hc hN ht n)
    s hn (fun t ht => hNz.trans_le (min'_le _ _ ht)) _ hp' (fun _ ht => q44 ht)

def q23 (i : ℕ) : ℝ := log ((i + 1).factorial : ℝ)

lemma q11 (i : ℕ) : 0 < (i.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos i

lemma q20 : StrictMono q23 := by
  intro i j hij
  apply log_lt_log (q11 _)
  exact_mod_cast Nat.factorial_lt_of_lt (by omega : 0 < i + 1) (by omega : i + 1 < j + 1)

lemma q59 : q23 0 = 0 := by simp [q23]

lemma q16 (i : ℕ) : 0 ≤ q23 i := by
  rw [← q59]
  exact q20.monotone (Nat.zero_le _)

def q12 (n : ℕ) : Finset ℝ := (range n).image q23

lemma q13 (n : ℕ) : (q12 n).card = n := by
  simp [q12, Finset.card_image_of_injective, q20.injective]

lemma q26 (n : ℕ) : q23 n ∉ q12 n := by
  intro h
  obtain ⟨i, hi, he⟩ := mem_image.mp h
  exact (Nat.ne_of_lt (mem_range.mp hi)) (q20.injective he)

lemma q50 (n : ℕ) : q12 (n + 1) = insert (q23 n) (q12 n) := by
  simp [q12, range_add_one]

lemma q15 {n : ℕ} {u : ℝ} (hu : u ∈ q12 n) : 0 ≤ u := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu
  exact q16 i

lemma q34 (n : ℕ) (f : ℝ → ℝ) :
    ∏ u ∈ q12 n, f u = ∏ i ∈ range n, f (q23 i) :=
  prod_image (fun _ _ _ _ h => q20.injective h)

lemma q51 (s : Finset ℝ) (b : ℝ) :
    (∏ u ∈ s, (b - u)) = (-1 : ℝ)^s.card * ∏ u ∈ s, (u - b) := by
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by ring


lemma q73 {f : ℝ → ℝ} {L t : ℝ} (hf : q14 L f) {s : Finset ℝ} {k : ℕ}
    (hc : s.card = k+1) (hs : ∀ u ∈ s, L < u) (ht : L < t) (hts : t ∉ s) :
    0 ≤ (-1 : ℝ)^k * q2 f (insert t s) (k+1) :=
  hf _ k (by rw [card_insert_of_notMem hts, hc]) fun u hu =>
    (mem_insert.mp hu).elim (fun h => h ▸ ht) (hs u)

lemma q35 {f : ℝ → ℝ} {L b : ℝ} (hf : q14 L f)
    (hb : L < b) (hb0 : b < 0) (n : ℕ) (hn : 1 ≤ n) :
    f b ≤ (q1 f (q12 n)).eval b ∧ (q1 f (q12 n)).eval b ≤ f 0 := by
  have yi (k : ℕ) : b ∉ q12 k := fun h => hb0.not_ge (q15 h)
  have yj (k : ℕ) : 0 ≤ ∏ u ∈ q12 k, (u - b) :=
    prod_nonneg fun u hu => sub_nonneg.mpr (hb0.le.trans (q15 hu))
  have hs (t : ℝ) (ht : L < t) (k : ℕ) (ht' : t ∉ q12 (k+1)) :
      0 ≤ (-1 : ℝ)^k * q2 f (insert t (q12 (k+1))) (k+1) :=
    q73 hf (q13 _) (fun u hu => hb.trans (hb0.trans_le (q15 hu))) ht ht'
  constructor
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := q30 f (q12 (k+1)) (yi (k+1))
    rw [q13, q51, q13, pow_succ] at h
    linarith only [h, mul_nonneg (hs b hb k (yi (k+1))) (yj (k+1))]
  · induction n, hn using Nat.le_induction with
    | base => simp [q12, q59, q1]
    | succ k hk ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [q50]
        have h := congrArg (eval b) (q29 f (q12 (m+1)) (q26 (m+1)))
        simp only [eval_add, eval_mul, eval_C, eval_nodal, id_eq] at h
        rw [q13, q51, q13, pow_succ] at h
        linarith only [ih, h, mul_nonneg
          (hs (q23 (m+1)) (hb.trans (hb0.trans_le (q16 _))) m (q26 _)) (yj (m+1))]

def q48 (b z : ℝ) (i : ℕ) := |z - q23 i| / (q23 i - b)

lemma q45 {f : ℝ → ℝ} {L b z : ℝ} (hf : q14 L f)
    (hb : L < b) (hb0 : b < 0) (hbz : b < z) (n : ℕ) (hn : 1 ≤ n) :
    |f z - (q1 f (q12 n)).eval z| ≤
      (∏ i ∈ range n, q48 b z i) * (f 0 - f b) := by
  have yd := q35 hf hb hb0 n hn
  have y3 : 0 ≤ f 0 - f b := sub_nonneg.mpr (yd.1.trans yd.2)
  by_cases hz : z ∈ q12 n
  · rw [q44 hz, sub_self, abs_zero]
    exact mul_nonneg (prod_nonneg fun i _ => div_nonneg (abs_nonneg _) (by
      linarith [q16 i])) y3
  have hb' : b ∉ q12 n := fun h => hb0.not_ge (q15 h)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let s := q12 (k+1)
  have ya : s.card = k+1 := q13 _
  have hs (u : ℝ) (hu : u ∈ s) : b < u := hb0.trans_le (q15 hu)
  let A := q2 f (insert z s) (k+1)
  let B := q2 f (insert b s) (k+1)
  let C' := q2 f (insert z (insert b s)) (k+2)
  have hz' : z ∉ insert b s := by simp [hbz.ne', hz, s]
  have hrs : ∀ u ∈ s, L < u := fun u hu => hb.trans (hs u hu)
  have hA : 0 ≤ (-1 : ℝ)^k * A := q73 hf ya hrs (hb.trans hbz) hz
  have hB : 0 ≤ (-1 : ℝ)^k * B := q73 hf ya hrs hb hb'
  have hC : 0 ≤ (-1 : ℝ)^(k+1) * C' :=
    q73 hf (by rw [card_insert_of_notMem hb', ya]) (fun u hu =>
      (mem_insert.mp hu).elim (fun h => h ▸ hb) (hrs u)) (hb.trans hbz) hz'
  have hD := q66 f s hb' hz hbz
  rw [ya] at hD
  have hσ (X : ℝ) : |(-1 : ℝ)^k * X| = |X| := by simp [abs_mul]
  have hle : |A| ≤ |B| := by
    rw [← hσ A, ← hσ B, abs_of_nonneg hA, abs_of_nonneg hB]
    have hC' : (-1 : ℝ)^k * C' ≤ 0 := by
      linarith [hC, show (-1 : ℝ)^(k+1) * C' = -((-1 : ℝ)^k * C') by ring]
    change A = B + (z-b)*C' at hD
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbz.le) hC'
    rw [hD]
    linarith
  have hez := q30 f s hz
  have heb := q30 f s hb'
  rw [ya] at hez heb
  let P := ∏ u ∈ s, |z-u|
  let Q := ∏ u ∈ s, (u-b)
  have hP : 0 ≤ P := prod_nonneg fun _ _ => abs_nonneg _
  have hQ : 0 < Q := prod_pos fun u hu => sub_pos.mpr (hs _ hu)
  have hQ' : |f b - (q1 f s).eval b| = |B| * Q := by
    rw [heb, abs_mul, abs_prod]
    congr 1
    exact prod_congr rfl fun u hu => by rw [abs_of_neg (sub_neg.mpr (hs u hu))]; ring
  have hr : (∏ i ∈ range (k+1), q48 b z i) = P / Q := by
    change (∏ i ∈ range (k+1), |z-q23 i| / (q23 i-b)) = P / Q
    rw [prod_div_distrib, ← q34 (k+1) (fun u => |z-u|),
      ← q34 (k+1) (fun u => u-b)]
  rw [hez, abs_mul, abs_prod, hr]
  change |A| * P ≤ P / Q * (f 0 - f b)
  calc
    |A| * P ≤ |B| * P := mul_le_mul_of_nonneg_right hle hP
    _ = P / Q * (|B| * Q) := by field_simp
    _ ≤ P / Q * (f 0 - f b) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hP hQ.le)
      rw [← hQ', abs_of_nonpos (sub_nonpos.mpr yd.1)]
      linarith [yd.2]

lemma q39 : Tendsto q23 atTop atTop := by
  have yn : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_atTop_mono (fun i => ?_) (tendsto_log_atTop.comp yn)
  apply log_le_log (by positivity)
  change ((i+1 : ℕ) : ℝ) ≤ ((i+1).factorial : ℝ)
  exact_mod_cast Nat.self_le_factorial (i+1)

lemma q55 (i : ℕ) :
    q23 i ≤ (i + 2 : ℝ) * log (i + 2) := by
  have h : q23 i ≤ (i + 1 : ℝ) * log (i + 1) := by
    rw [q23, ← Nat.cast_add_one, ← log_pow]
    apply log_le_log (q11 _)
    exact_mod_cast Nat.factorial_le_pow (i+1)
  refine h.trans ?_
  apply mul_le_mul
  · linarith
  · apply log_le_log (by positivity)
    linarith
  · exact log_nonneg (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  · positivity

lemma q63 (t : ℝ) (ht : 1 < t) :
    log (log (t+1)) - log (log t) ≤ 1 / (t * log t) := by
  have ht' : 0 < t := by linarith
  have ht1 : 0 < t+1 := by positivity
  have hL : 0 < log t := log_pos ht
  have hU : 0 < log (t+1) := log_pos (by linarith)
  have yc : log (t+1) - log t ≤ 1 / t := by
    rw [← log_div ht1.ne' ht'.ne']
    refine (log_le_sub_one_of_pos (div_pos ht1 ht')).trans ?_
    field_simp
    linarith
  calc
    log (log (t+1)) - log (log t) ≤
        (log (t+1) - log t) / log t := by
      rw [← log_div hU.ne' hL.ne']
      refine (log_le_sub_one_of_pos (div_pos hU hL)).trans ?_
      field_simp
      linarith
    _ ≤ (1 / t) / log t := div_le_div_of_nonneg_right yc hL.le
    _ = 1 / (t * log t) := by ring

lemma q65 {b z : ℝ} (hb : b < 0) (hbz : b < z) (i : ℕ)
    (hi : z ≤ q23 i) (hi' : -b ≤ log (i+2 : ℝ)) :
    q48 b z i ≤ exp ((z-b)/2 *
      (log (log (i+2 : ℝ)) - log (log (i+3 : ℝ)))) := by
  let t : ℝ := i + 2
  let p := t * log t
  have ht : 1 < t := by dsimp [t]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hL := log_pos ht
  have hp : 0 < p := mul_pos (by linarith) hL
  have y4 : 0 < q23 i - b := sub_pos.mpr (hb.trans_le (q16 i))
  have yt : q23 i - b ≤ 2*p := by
    have za : log t ≤ p := by
      dsimp [p]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) hL.le]
    have yk : q23 i ≤ p := q55 i
    change -b ≤ log t at hi'
    linarith
  have y5 :
      (z-b)/2 * (log (log (t+1)) - log (log t)) ≤
        (z-b)/(q23 i-b) := by
    calc
      _ ≤ (z-b)/2 * (1 / p) :=
        mul_le_mul_of_nonneg_left (q63 t ht) (by linarith)
      _ = (z-b)/(2*p) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hbz.le) y4 yt
  have yo : q48 b z i = 1 - (z-b)/(q23 i-b) := by
    rw [q48, abs_of_nonpos (sub_nonpos.mpr hi)]
    field_simp
    ring
  rw [yo]
  have he := add_one_le_exp (-((z-b)/(q23 i-b)))
  rw [neg_add_eq_sub] at he
  refine he.trans (exp_le_exp.mpr ?_)
  have ht' : t + 1 = (i + 3 : ℝ) := by dsimp [t]; ring
  rw [← ht']
  linarith


lemma q41 {b z : ℝ} (hb : b < 0) (hbz : b < z) :
    Tendsto (fun n => ∏ i ∈ range n, q48 b z i) atTop (𝓝 0) := by
  let LL (i : ℕ) := log (log (i + 2 : ℝ))
  have yn : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have yc : Tendsto (fun n : ℕ => log (n + 2 : ℝ)) atTop atTop := by
    simpa [Function.comp_def, Nat.cast_add] using tendsto_log_atTop.comp yn
  have hLL : Tendsto LL atTop atTop := tendsto_log_atTop.comp yc
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp q39 z).and (tendsto_atTop.mp yc (-b)))
  have hn (i : ℕ) : 0 ≤ q48 b z i :=
    div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hb.le.trans (q16 i)))
  let c := (z-b)/2
  have hc : 0 < c := by dsimp [c]; linarith
  have yu (n : ℕ) : (∏ i ∈ range n, q48 b z (K+i)) ≤ exp (c*(LL K-LL (K+n))) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [prod_range_succ]
        have h := hK (K+n) (by omega)
        have yv := q65 hb hbz (K+n) h.1 h.2
        have yp : q48 b z (K+n) ≤ exp (c*(LL (K+n)-LL (K+(n+1)))) := by
          have he : ((K + (n+1) : ℕ) : ℝ) + 2 = ((K+n : ℕ) : ℝ) + 3 := by
            push_cast
            ring
          simpa only [LL, c, he] using yv
        refine (mul_le_mul ih yp (hn _) (exp_nonneg _)).trans_eq ?_
        rw [← exp_add]
        congr 1
        ring
  have y6 : Tendsto (fun n => LL (K+n)) atTop atTop := by
    simpa [Function.comp_def, Nat.add_comm] using hLL.comp (tendsto_add_atTop_nat K)
  have y7 : Tendsto (fun n => exp (c*(LL K-LL (K+n)))) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    have he : Tendsto (fun n => c * LL (K+n)) atTop atTop := y6.const_mul_atTop hc
    refine tendsto_atBot.mpr fun y => ?_
    filter_upwards [tendsto_atTop.mp he (c*LL K-y)] with n hn
    change c*(LL K-LL (K+n)) ≤ y
    linarith only [hn, show c * (LL K - LL (K+n)) = c * LL K - c * LL (K+n) by ring]
  have yw := squeeze_zero (fun n => prod_nonneg fun i _ => hn (K+i)) yu y7
  apply (tendsto_add_atTop_iff_nat K).mp
  have yb := yw.const_mul (∏ i ∈ range K, q48 b z i)
  simpa only [mul_zero, Nat.add_comm _ K, prod_range_add] using yb

lemma q60 {f : ℝ → ℝ} {L z : ℝ} (hf : q14 L f)
    (hL : L < 0) (hz : L < z) :
    Tendsto (fun n => (q1 f (q12 n)).eval z) atTop (𝓝 (f z)) := by
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hL hz)
  have hb0 := hb'.trans_le (min_le_left _ _)
  have hbz := hb'.trans_le (min_le_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have yb := ((q41 hb0 hbz).mul_const (f 0-f b)).eventually_lt_const
    (show 0*(f 0-f b) < ε by simpa)
  filter_upwards [yb, eventually_ge_atTop 1] with n hn hn'
  rw [dist_eq, abs_sub_comm]
  exact (q45 hf hb hb0 hbz _ hn').trans_lt hn

def q17 (f : ℝ → ℝ) (z : ℝ) (n : ℕ) :=
  q2 f (q12 (n+1)) n * ∏ i ∈ range n, (z - q23 i)

lemma q42 (f : ℝ → ℝ) (z : ℝ) (n : ℕ) :
    (∑ i ∈ range n, q17 f z i) = (q1 f (q12 n)).eval z := by
  induction n with
  | zero => simp [q12, q1]
  | succ n ih =>
      have h := congrArg (eval z) (q29 f (q12 n) (q26 n))
      simp only [eval_add, eval_mul, eval_C, eval_nodal, id_eq, q13,
        ← q50, q34] at h
      rw [sum_range_succ, ih, q17]
      exact h.symm


lemma q56 {f : ℝ → ℝ} {L z : ℝ} (hf : q14 L f)
    (hL : L < 0) (hz : L < z) : HasSum (q17 f z) (f z) := by
  let T := q17 f z
  have yb : Tendsto (fun n => ∑ i ∈ range n, T i) atTop (𝓝 (f z)) := by
    simpa only [T, q42] using q60 hf hL hz
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp q39 z)
  let P := ∏ i ∈ range (K+1), (z-q23 i)
  let Q (n : ℕ) := ∏ i ∈ range n, (q23 (K+1+i)-z)
  have hQ (n : ℕ) : 0 ≤ Q n := by
    exact prod_nonneg fun i _ => sub_nonneg.mpr (hK _ (by omega))
  let D (n : ℕ) := q2 f (q12 (K+1+n+1)) (K+1+n)
  have hD (n : ℕ) : 0 ≤ (-1 : ℝ)^(K+n) * D n := by
    have he : K+1+n=K+n+1 := by omega
    change 0 ≤ (-1 : ℝ)^(K+n) * q2 f (q12 (K+1+n+1)) (K+1+n)
    rw [he]
    apply hf _ (K+n)
    · rw [q13]
    · intro u hu
      exact hL.trans_le (q15 hu)
  have ht (n : ℕ) : T (n+(K+1)) = D n * (P * ((-1 : ℝ)^n * Q n)) := by
    have he : n+(K+1)=K+1+n := by omega
    rw [he]
    change D n * (∏ i ∈ range (K+1+n), (z-q23 i)) = _
    rw [prod_range_add]
    congr 2
    change (∏ i ∈ range n, (z-q23 (K+1+i))) =
      (-1 : ℝ)^n * ∏ i ∈ range n, (q23 (K+1+i)-z)
    have hp : (∏ _i ∈ range n, (-1 : ℝ)) = (-1 : ℝ)^n := by simp
    rw [← hp, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  refine (Summable.hasSum_iff_tendsto_nat ?_).mpr yb
  apply (summable_nat_add_iff (K+1)).mp
  by_cases hP : P = 0
  · change Summable (fun n => T (n+(K+1)))
    have yf : (fun n => T (n+(K+1))) = (fun _ : ℕ => (0 : ℝ)) := by
      funext n
      rw [ht, hP, zero_mul, mul_zero]
    rw [yf]
    exact summable_zero
  have yq : (-1 : ℝ)^K * P ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hP
  apply (summable_mul_left_iff yq).mp
  have hnn (n : ℕ) : 0 ≤ ((-1 : ℝ)^K * P) * T (n+(K+1)) := by
    rw [ht]
    calc
      _ = P^2 * (((-1 : ℝ)^(K+n) * D n) * Q n) := by rw [pow_add]; ring
      _ ≥ 0 := mul_nonneg (sq_nonneg P) (mul_nonneg (hD n) (hQ n))
  refine ((hasSum_iff_tendsto_nat_of_nonneg hnn
    (((-1 : ℝ)^K * P) * (f z - ∑ i ∈ range (K+1), T i))).mpr ?_).summable
  have hh := (tendsto_add_atTop_iff_nat (K+1)).mpr yb
  have hh' : Tendsto (fun n => ∑ i ∈ range n, T (i+(K+1))) atTop
      (𝓝 (f z - ∑ i ∈ range (K+1), T i)) := by
    refine (hh.sub_const _).congr (fun n => ?_)
    rw [show n+(K+1)=K+1+n from by omega, sum_range_add]
    simp [Nat.add_comm]
  simpa only [mul_sum] using hh'.const_mul ((-1 : ℝ)^K * P)

open OMA.S_arxiv_2301_09699

lemma q36 (n k : ℕ) (hk : k ≤ n) :
    (range (n+1)).erase k = range k ∪ (range (n-k)).image (fun i => k+i+1) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hi
    by_cases h : i < k
    · exact Or.inl h
    · exact Or.inr ⟨i-k-1, by omega, by omega⟩
  · rintro (hi | ⟨j, hj, rfl⟩) <;> omega

lemma q31 (k i : ℕ) :
    q23 k - q23 i =
      log (((k + 1).factorial : ℝ) / ((i + 1).factorial : ℝ)) :=
  (log_div (q11 _).ne' (q11 _).ne').symm

lemma q32 (f : ℝ → ℝ) (hf : ∀ k : ℕ, f (q23 k) = k) (n : ℕ) :
    newtonCoeff n = q2 f (q12 (n+1)) n := by
  have h := q49 f (q12 (n+1))
  rw [q13, Nat.add_sub_cancel] at h
  rw [newtonCoeff, h]
  simp only [q12]
  rw [sum_image (fun _ _ _ _ h => q20.injective h)]
  refine sum_congr rfl fun k hk => ?_
  rw [hf k, ← image_erase q20.injective, prod_image
    (fun _ _ _ _ h => q20.injective h)]
  congr 1
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hd : Disjoint (range k) ((range (n-k)).image (fun i => k+i+1)) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi'
    have := mem_range.mp hi
    omega
  rw [q36 n k hk', prod_union hd, prod_image (by
    intro i _ j _ h
    change k+i+1 = k+j+1 at h
    omega)]
  congr 1
  · exact prod_congr rfl fun i _ => (q31 k i).symm
  · exact prod_congr rfl fun i _ => (q31 k (k+i+1)).symm

lemma q37 (f : ℝ → ℝ) (hf : ∀ k : ℕ, f (q23 k) = k)
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    newtonTerm x n = q17 f (log x) n := by
  rw [newtonTerm, q17, q32 f hf]
  congr 1
  exact prod_congr rfl fun i _ =>
    log_div hx.ne' (q11 _).ne'

lemma q67 (k : ℕ) : q5 ((k : ℝ) + 2) = q23 k := by
  have h := Gamma_nat_eq_factorial (k + 1)
  unfold q5 q23
  rw [← h]
  push_cast
  ring_nf

lemma q38 {a : ℝ} (ha : 0 < a) (hd : deriv q5 a = 0) :
    a < 2 := by
  have h1 : q5 1 = 0 := by simp [q5, Gamma_one]
  have h2 : q5 2 = 0 := by simp [q5]
  have hs := q22.slope_lt_deriv (x := 1) (y := 2) (by norm_num) (by norm_num) (by norm_num)
    (q75 (by norm_num))
  have hp : 0 < deriv q5 2 := by
    simpa [slope_def_field, h1, h2] using hs
  by_contra! h
  have hm := q22.strictMonoOn_deriv (fun _ => q75)
  have hle := hm.monotoneOn (by norm_num : (2 : ℝ) ∈ Ioi (0:ℝ)) ha h
  linarith

theorem inverse_gamma_series (a : ℝ) (ha : 0 < a) (hd : deriv Gamma a = 0)
    (x : ℝ) (hx : Gamma a < x) :
    ∃ y : ℝ, a < y ∧ Gamma y = x ∧ HasSum (newtonTerm x) (y - 2) := by
  have hd' : deriv q5 a = 0 := by rw [(q27 ha).deriv, hd, zero_div]
  have ha2 := q38 ha hd'
  have hm := q10 ha q22 (fun _ => q75) (by rw [hd'])
  have hL : q5 a < 0 := by
    have h := hm.1 self_mem_Ici ha2.le ha2
    simpa [q5, Gamma_two] using h
  have hx0 := (Gamma_pos_of_pos ha).trans hx
  have yc : q5 a < log x := log_lt_log (Gamma_pos_of_pos ha) hx
  let y := q8 q5 a (log x)
  have hy : a < y ∧ q5 y = log x := q6 hm.2 yc
  have y8 : Gamma y = x :=
    strictMonoOn_log.injOn (Gamma_pos_of_pos (ha.trans hy.1)) hx0 hy.2
  let f : ℝ → ℝ := fun z => q8 q5 a z - 2
  have hf : q14 (q5 a) f := q40 ha hd'
  have yk (n : ℕ) : f (q23 n) = n := by
    have y9 : a < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hv := q6 hm.2 (hL.trans_le (q16 n))
    have he : q8 q5 a (q23 n) = (n : ℝ) + 2 :=
      hm.1.injOn hv.1.le y9.le (hv.2.trans (q67 n).symm)
    simp [f, he]
  have hs := q56 hf hL yc
  refine ⟨y, hy.1, y8, ?_⟩
  rw [show newtonTerm x = q17 f (log x) from funext (q37 f yk hx0)]
  exact hs

end
end Proof_S_arxiv_2301_09699

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_09699.main :=
  Proof_S_arxiv_2301_09699.inverse_gamma_series
