import OMAStatements.S_mo_120602
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints

-- Problem: mo-120602 (statement written in this run, statements/mo-120602.lean)
-- Credit: @julianibarz

open Set
open OMA.S_mo_120602

namespace OMA.Mo120602

lemma coord_box {n : ℕ} {u : State n} (hu : u ∈ box n) (i : Site n) :
    u i ∈ Icc (0 : ℝ) 1 :=
  ⟨hu.1 i, hu.2 i⟩

lemma denom_one_le {a v z : ℝ} (ha : 0 ≤ a) (hv : v ≤ 1) (hz : z ≤ 1) :
    1 ≤ 1+a*(1-v)*(1-z) :=
  le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hv)) (sub_nonneg.mpr hz))

lemma factor_one_le {a v z : ℝ} (ha : 0 ≤ a) (hv : v ≤ 1) (hz : z ∈ Icc 0 1) :
    1 ≤ factor a v z := by
  have hd := denom_one_le ha hv hz.2
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg ha hz.1) (by linarith))

-- Bound the increase by separating the numerator and denominator changes.
lemma factor_bounds {a v V z Z d : ℝ} (ha : 0 ≤ a) (hV : V ∈ Icc 0 1) (hz : 0 ≤ z)
    (hZ : Z ≤ 1) (hvV : v ≤ V) (hzZ : z ≤ Z) (hv : V - v ≤ d) (hd : Z - z ≤ d) :
    0 ≤ factor a V Z - factor a v z ∧
      factor a V Z - factor a v z ≤ (a+2*a^2)*d := by
  let A := 1+a*(1-v)*(1-z)
  let B := 1+a*(1-V)*(1-Z)
  have hA : 1 ≤ A := denom_one_le ha (hvV.trans hV.2) (hzZ.trans hZ)
  have hB : 1 ≤ B := denom_one_le ha hV.2 hZ
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := by linarith
  have hdiff : A-B = a*((V-v)*(1-z)+(1-V)*(Z-z)) := by dsimp [A,B]; ring
  have vz : 0 ≤ V-v := sub_nonneg.mpr hvV
  have zz : 0 ≤ Z-z := sub_nonneg.mpr hzZ
  have v1 : 0 ≤ 1-V := sub_nonneg.mpr hV.2
  have z1 : 0 ≤ 1-z := sub_nonneg.mpr (hzZ.trans hZ)
  have hdiff₀ : 0 ≤ A-B := by rw [hdiff]; positivity
  have hd₁ : (V-v)*(1-z) ≤ d := by
    calc
      _ ≤ (V-v)*1 := mul_le_mul_of_nonneg_left (by linarith) vz
      _ = V-v := mul_one _
      _ ≤ d := hv
  have hd₂ : (1-V)*(Z-z) ≤ d := by
    calc
      _ ≤ 1*(Z-z) := mul_le_mul_of_nonneg_right (by linarith [hV.1]) zz
      _ = Z-z := one_mul _
      _ ≤ d := hd
  have hdiff₁ : A-B ≤ a*(2*d) := by
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  have heq : factor a V Z - factor a v z =
      a*(Z-z)/B + (a*z*(A-B))/(A*B) := by
    change 1+a*Z/B-(1+a*z/A) = _
    field_simp [hAp.ne', hBp.ne']
    ring
  constructor
  · rw [heq]
    positivity
  · have hAB : 1 ≤ A*B := by simpa using mul_le_mul hA hB (by norm_num) hAp.le
    have b₁ : a*(Z-z)/B ≤ a*d :=
      (div_le_self (by positivity) hB).trans (mul_le_mul_of_nonneg_left hd ha)
    have b₂ : a*z*(A-B)/(A*B) ≤ a*(a*(2*d)) := by
      calc
        _ ≤ a*z*(A-B) := div_le_self (by positivity) hAB
        _ ≤ a*1*(A-B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hzZ.trans hZ) ha) hdiff₀
        _ ≤ a*(a*(2*d)) := by simpa using mul_le_mul_of_nonneg_left hdiff₁ ha
    rw [heq]
    calc
      _ ≤ a*d+a*(a*(2*d)) := add_le_add b₁ b₂
      _ = _ := by ring

lemma log_bounds {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    0 ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ y-x := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := hxp.trans_le hxy
  refine ⟨sub_nonneg.mpr (Real.log_le_log hxp hxy), ?_⟩
  calc
    _ = Real.log (y/x) := (Real.log_div hyp.ne' hxp.ne').symm
    _ ≤ y/x-1 := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
    _ = (y-x)/x := by rw [sub_div, div_self hxp.ne']
    _ ≤ y-x := div_le_self (sub_nonneg.mpr hxy) hx

lemma sigmoid_bound {x y : ℝ} (hxy : x ≤ y) :
    Real.sigmoid y - Real.sigmoid x ≤ (y-x)/4 := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sigmoid
    (fun x => Real.sigmoid x * (1 - Real.sigmoid x)) hlt
    continuous_sigmoid.continuousOn (fun x _ => Real.hasDerivAt_sigmoid x)
  have h : Real.sigmoid c * (1 - Real.sigmoid c) ≤ 1/4 := by
    nlinarith [sq_nonneg (Real.sigmoid c - 1/2)]
  rw [hc, div_le_iff₀ (sub_pos.mpr hlt)] at h
  linarith

lemma strength_nonneg (w : ℝ) : 0 ≤ strength w := by
  unfold strength
  exact sub_nonneg.mpr (Real.one_le_exp (abs_nonneg w))

section
variable {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)

noncomputable def logFactor (u : State n) (c : Site n) (j : Fin n) : ℝ :=
  Real.log (factor (strength (w c.1 j)) (u (c.1,!c.2)) (u (neighbor w c j)))

lemma step_sigmoid {u : State n} (hu : u ∈ box n) (c : Site n) :
    step w θ u c = Real.sigmoid (bias w θ c + ∑ j, logFactor w u c j) := by
  let f := fun j => factor (strength (w c.1 j)) (u (c.1,!c.2)) (u (neighbor w c j))
  have hf (j : Fin n) : 0 < f j :=
    zero_lt_one.trans_le (factor_one_le (strength_nonneg _) (hu.2 _) (coord_box hu _))
  have hp : 0 < ∏ j, f j := Finset.prod_pos (fun j _ => hf j)
  change (1 + Real.exp (-bias w θ c) / (∏ j, f j))⁻¹ =
    (1 + Real.exp (-(bias w θ c + ∑ j, Real.log (f j))))⁻¹
  rw [← Real.log_prod (fun j _ => (hf j).ne'), neg_add, ← sub_eq_add_neg,
    Real.exp_sub, Real.exp_log hp]

lemma step_maps : MapsTo (step w θ) (box n) (box n) := by
  intro u hu
  exact ⟨fun c => by rw [step_sigmoid w θ hu]; exact Real.sigmoid_nonneg _,
    fun c => by rw [step_sigmoid w θ hu]; exact Real.sigmoid_le_one _⟩

lemma logFactor_bounds {u v : State n} (hu : u ∈ box n) (hv : v ∈ box n)
    (huv : u ≤ v) {d : ℝ} (hd : ∀ i, v i - u i ≤ d) (c : Site n) (j : Fin n) :
    0 ≤ logFactor w v c j - logFactor w u c j ∧
      logFactor w v c j - logFactor w u c j ≤
        (strength (w c.1 j) + 2 * (strength (w c.1 j))^2) * d := by
  have H := factor_bounds (strength_nonneg (w c.1 j)) (coord_box hv (c.1,!c.2))
    (hu.1 (neighbor w c j)) (hv.2 (neighbor w c j)) (huv (c.1,!c.2))
    (huv (neighbor w c j)) (hd (c.1,!c.2)) (hd (neighbor w c j))
  have L := log_bounds
    (factor_one_le (strength_nonneg (w c.1 j)) (hu.2 (c.1,!c.2))
      (coord_box hu (neighbor w c j))) (sub_nonneg.mp H.1)
  exact ⟨L.1, L.2.trans H.2⟩

lemma step_mono : MonotoneOn (step w θ) (box n) := by
  intro u hu v hv huv c
  rw [step_sigmoid w θ hu, step_sigmoid w θ hv]
  apply Real.sigmoid_monotone
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  have hd (i : Site n) : v i - u i ≤ 1 :=
    (sub_le_self _ (coord_box hu i).1).trans (coord_box hv i).2
  exact sub_nonneg.mp (logFactor_bounds w hu hv huv hd c j).1

lemma step_diff {u v : State n} (hu : u ∈ box n) (hv : v ∈ box n) (huv : u ≤ v)
    {d : ℝ} (hd : ∀ i, v i - u i ≤ d) (c : Site n) :
    step w θ v c - step w θ u c ≤ rowSlope w c.1 * d := by
  rw [step_sigmoid w θ hu, step_sigmoid w θ hv]
  have hsum : (∑ j, logFactor w u c j) ≤ ∑ j, logFactor w v c j :=
    Finset.sum_le_sum (fun j _ => sub_nonneg.mp (logFactor_bounds w hu hv huv hd c j).1)
  refine (sigmoid_bound (add_le_add_right hsum _)).trans ?_
  have H := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => (logFactor_bounds w hu hv huv hd c j).2)
  unfold rowSlope
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at H
  linarith

lemma step_cont (c : Site n) : Continuous (fun u : box n => step w θ u.1 c) := by
  have hcoord (i : Site n) : Continuous (fun u : box n => u.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hf (j : Fin n) :
      Continuous (fun u : box n =>
        factor (strength (w c.1 j)) (u.1 (c.1,!c.2)) (u.1 (neighbor w c j))) := by
    unfold factor
    apply continuous_const.add
    refine (continuous_const.mul (hcoord _)).div ?_ (fun u => ?_)
    · exact continuous_const.add
        ((continuous_const.mul (continuous_const.sub (hcoord _))).mul
          (continuous_const.sub (hcoord _)))
    have := denom_one_le (strength_nonneg (w c.1 j))
      (u.2.2 (c.1,!c.2)) (u.2.2 (neighbor w c j))
    linarith
  have hp : Continuous (fun u : box n =>
      ∏ j, factor (strength (w c.1 j)) (u.1 (c.1,!c.2)) (u.1 (neighbor w c j))) :=
    continuous_finsetProd _ (fun j _ => hf j)
  have hpos (u : box n) : 0 <
      ∏ j, factor (strength (w c.1 j)) (u.1 (c.1,!c.2)) (u.1 (neighbor w c j)) :=
    Finset.prod_pos fun j _ => zero_lt_one.trans_le
      (factor_one_le (strength_nonneg _) (u.2.2 _) (coord_box u.2 _))
  unfold step
  refine (continuous_const.add (continuous_const.div hp fun u => (hpos u).ne')).inv₀ ?_
  intro u
  exact (add_pos zero_lt_one (div_pos (Real.exp_pos (-bias w θ c)) (hpos u))).ne'

end

section
variable {n : ℕ} {F : State n → State n}

lemma least_fixed (hmap : MapsTo F (box n) (box n)) (hmono : MonotoneOn F (box n)) :
    ∃ p ∈ box n, F p = p ∧ ∀ v ∈ box n, F v = v → p ≤ v := by
  let _ : Fact ((0 : State n) ≤ 1) := ⟨fun _ => zero_le_one⟩
  let G : Icc (0 : State n) 1 →o Icc (0 : State n) 1 :=
    ⟨fun u => ⟨F u.1, hmap u.2⟩, fun u v huv => hmono u.2 v.2 huv⟩
  refine ⟨G.lfp.1, G.lfp.2, congrArg Subtype.val G.map_lfp, ?_⟩
  intro v hv hfix
  exact G.lfp_le_fixed (a := ⟨v,hv⟩) (Subtype.ext hfix)

def visit (F : State n → State n) (z : State n) (i : Fin n) : State n :=
  fun c => if c.1 = i then F z c else z c

def visits (F : State n → State n) (l : List (Fin n)) (z : State n) : State n :=
  l.foldl (visit F) z

lemma visit_bounds (hmap : MapsTo F (box n) (box n)) (hmono : MonotoneOn F (box n))
    {p z : State n} (hp : p ∈ box n) (hfix : F p = p) (hz : z ∈ box n)
    (hpost : z ≤ F z) (hzp : z ≤ p) (i : Fin n) :
    visit F z i ∈ box n ∧ z ≤ visit F z i ∧
      visit F z i ≤ F (visit F z i) ∧ visit F z i ≤ p := by
  have hb : visit F z i ∈ box n := by
    refine ⟨fun c => ?_, fun c => ?_⟩ <;> unfold visit <;> split
    · exact (hmap hz).1 _
    · exact hz.1 _
    · exact (hmap hz).2 _
    · exact hz.2 _
  have hu : z ≤ visit F z i := by
    intro c
    unfold visit
    split
    · exact hpost c
    · exact le_rfl
  have hupper : visit F z i ≤ F z := by
    intro c
    unfold visit
    split
    · exact le_rfl
    · exact hpost c
  refine ⟨hb, hu, hupper.trans (hmono hz hb hu), hupper.trans ?_⟩
  simpa only [hfix] using hmono hz hp hzp

lemma visits_bounds (hmap : MapsTo F (box n) (box n)) (hmono : MonotoneOn F (box n))
    {p z : State n} (hp : p ∈ box n) (hfix : F p = p) (hz : z ∈ box n)
    (hpost : z ≤ F z) (hzp : z ≤ p) (l : List (Fin n)) :
    visits F l z ∈ box n ∧ z ≤ visits F l z ∧
      visits F l z ≤ F (visits F l z) ∧ visits F l z ≤ p ∧
      ∀ c : Site n, c.1 ∈ l → F z c ≤ visits F l z c := by
  induction l generalizing z with
  | nil =>
    exact ⟨hz, le_rfl, hpost, hzp, fun _ h => (List.not_mem_nil h).elim⟩
  | cons i l ih =>
    obtain ⟨hb, hzv, hvpost, hvp⟩ := visit_bounds hmap hmono hp hfix hz hpost hzp i
    obtain ⟨hb', hvu, hupost, hup, hu⟩ := ih hb hvpost hvp
    change visits F l (visit F z i) ∈ box n ∧ z ≤ visits F l (visit F z i) ∧
      visits F l (visit F z i) ≤ F (visits F l (visit F z i)) ∧
      visits F l (visit F z i) ≤ p ∧ _
    refine ⟨hb', hzv.trans hvu, hupost, hup, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with h | h
    · have he : visit F z i c = F z c := by simp [visit, h]
      exact he ▸ hvu c
    · exact (hmono hz hb hzv c).trans (hu c h)

-- Once every site has been visited, the sweep dominates the simultaneous update.
lemma sweep_bounds (hmap : MapsTo F (box n) (box n)) (hmono : MonotoneOn F (box n))
    {p z : State n} (hp : p ∈ box n) (hfix : F p = p) (hz : z ∈ box n)
    (hpost : z ≤ F z) (hzp : z ≤ p) :
    sweep F z ∈ box n ∧ z ≤ sweep F z ∧ sweep F z ≤ F (sweep F z) ∧
      sweep F z ≤ p ∧ F z ≤ sweep F z := by
  obtain ⟨hb, hle, hpost', hp', h⟩ :=
    visits_bounds hmap hmono hp hfix hz hpost hzp (List.finRange n)
  exact ⟨hb, hle, hpost', hp', fun c => h c (List.mem_finRange _)⟩

lemma positive_certificate
    (hcont : ∀ c : Site n, Continuous (fun z : box n => F z.1 c))
    {p : State n} (hp : p ∈ box n) (hfix : F p = p)
    (hleast : ∀ v ∈ box n, F v = v → p ≤ v) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, certificate F ε κ := by
  classical
  let _ : CompactSpace (box n) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (box n))
  have hzcont (c : Site n) : Continuous (fun z : box n => z.1 c) :=
    (continuous_apply c).comp continuous_subtype_val
  let K : Set (box n) := (⋂ c : Site n, {z | z.1 c ≤ F z.1 c}) ∩
    ⋃ c : Site n, {z | ε ≤ p c - z.1 c}
  have hc : IsCompact K := (IsClosed.inter
    (isClosed_iInter fun c => isClosed_le (hzcont c) (hcont c))
    (isClosed_iUnion_of_finite fun c => isClosed_le continuous_const
      (continuous_const.sub (hzcont c)))).isCompact
  let gain : box n → ℝ := fun z => ∑ c, (F z.1 c - z.1 c)
  have hgain : Continuous gain :=
    continuous_finsetSum _ (fun c _ => (hcont c).sub (hzcont c))
  have hpos (z : box n) (hz : z ∈ K) : 0 < gain z := by
    have hle (c : Site n) : z.1 c ≤ F z.1 c := mem_iInter.mp hz.1 c
    have hne : F z.1 ≠ z.1 := by
      intro he
      obtain ⟨c, hc⟩ := mem_iUnion.mp hz.2
      have h := hleast z.1 z.2 he c
      change ε ≤ p c - z.1 c at hc
      linarith
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
    have hterm : 0 < F z.1 c - z.1 c := sub_pos.mpr (lt_of_le_of_ne (hle c) hc.symm)
    exact hterm.trans_le (Finset.single_le_sum
      (fun i _ => sub_nonneg.mpr (hle i)) (Finset.mem_univ c))
  obtain ⟨κ, hκ, hb⟩ := hc.exists_forall_le' hgain.continuousOn hpos
  refine ⟨κ, hκ, fun z hz hpost hall => ?_⟩
  obtain ⟨c, hc⟩ := hall p hp hfix
  exact hb ⟨z,hz⟩ ⟨mem_iInter.mpr hpost, mem_iUnion.mpr ⟨c,hc⟩⟩

end
end OMA.Mo120602

open OMA.Mo120602

theorem OMA.solution : type_of% @OMA.S_mo_120602.main := by
  intro n w θ
  let F := step w θ
  have hmap : MapsTo F (box n) (box n) := step_maps w θ
  have hmono : MonotoneOn F (box n) := step_mono w θ
  obtain ⟨p, hp, hfix, hleast⟩ := least_fixed hmap hmono
  let orbit : ℕ → State n := fun k => (sweep F)^[k] 0
  have horbit (k : ℕ) : orbit (k+1) = sweep F (orbit k) :=
    Function.iterate_succ_apply' _ _ _
  have hInv (k : ℕ) : orbit k ∈ box n ∧ orbit k ≤ F (orbit k) ∧ orbit k ≤ p := by
    induction k with
    | zero =>
      have hzero : (0 : State n) ∈ box n := ⟨le_rfl, fun _ => zero_le_one⟩
      exact ⟨hzero, (hmap hzero).1, hp.1⟩
    | succ k ih =>
      obtain ⟨hb, _, hpost, hbelow, _⟩ :=
        sweep_bounds hmap hmono hp hfix ih.1 ih.2.1 ih.2.2
      rw [horbit]
      exact ⟨hb, hpost, hbelow⟩
  have hProgress (k : ℕ) : F (orbit k) ≤ orbit (k+1) := by
    rw [horbit]
    exact (sweep_bounds hmap hmono hp hfix (hInv k).1 (hInv k).2.1 (hInv k).2.2).2.2.2.2
  have hIncrease (k : ℕ) : orbit k ≤ orbit (k+1) :=
    (hInv k).2.1.trans (hProgress k)
  refine ⟨p, hp, hfix, hleast, fun k => (hInv k).2.2,
    fun ε hε => positive_certificate (step_cont w θ) hp hfix hleast hε, ?_, ?_⟩
  · intro ε κ _ _ hcert k hk c
    by_contra hbad
    have hsum (j : ℕ) (hfar : ∃ i, ε ≤ p i - orbit j i) :
        (j : ℝ)*κ ≤ ∑ i, orbit j i := by
      induction j with
      | zero => simp [orbit]
      | succ j ih =>
        obtain ⟨i, hi⟩ := hfar
        have hprev : ε ≤ p i - orbit j i := by linarith [hIncrease j i]
        have hind := ih ⟨i, hprev⟩
        have hgain := hcert (orbit j) (hInv j).1 (hInv j).2.1
          (fun v hv hfv => ⟨i, by linarith [hleast v hv hfv i]⟩)
        have hgain' : κ ≤ ∑ i, (orbit (j+1) i - orbit j i) :=
          hgain.trans (Finset.sum_le_sum (fun i _ => sub_le_sub_right (hProgress j i) _))
        rw [Finset.sum_sub_distrib] at hgain'
        push_cast
        linarith
    have hlo := hsum k ⟨c, le_of_not_gt hbad⟩
    have hhi : (∑ i, orbit k i) ≤ 2*(n : ℝ) := by
      calc
        _ ≤ ∑ _ : Site n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hInv k).1.2 i)
        _ = _ := by simp [Site, Fintype.card_prod]; ring
    linarith
  · intro q hq _ hrow k
    change ∀ i, p i - orbit k i ≤ q^k
    induction k with
    | zero =>
      intro i
      simpa [orbit] using hp.2 i
    | succ k ih =>
      intro i
      have h := step_diff w θ (hInv k).1 hp (hInv k).2.2 ih i
      change F p i - F (orbit k) i ≤ rowSlope w i.1 * q^k at h
      rw [hfix] at h
      calc
        _ ≤ p i - F (orbit k) i := sub_le_sub_left (hProgress k i) _
        _ ≤ rowSlope w i.1 * q^k := h
        _ ≤ q * q^k := mul_le_mul_of_nonneg_right (hrow i.1) (pow_nonneg hq _)
        _ = q^(k+1) := (pow_succ' _ _).symm
