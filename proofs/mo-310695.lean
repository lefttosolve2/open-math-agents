import OMAStatements.S_mo_310695

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology Pointwise ENNReal NNReal
namespace Counter
abbrev X := UnitAddTorus (Fin 2)
abbrev I := Fin 2 → ℤ
abbrev N := {i : I // i ≠ 0}
abbrev J := Fin 3 × Bool
abbrev G := FreeGroup J
noncomputable abbrev μ : Measure X := Measure.pi (fun _ => AddCircle.haarAddCircle)
universe u v w
abbrev Lifted := ∀ [act : MulAction (ULift.{u} G) (ULift.{v} X)] (ν : Measure (ULift.{v} X)) [IsProbabilityMeasure ν], OMA.S_mo_310695.StronglyErgodic (ULift.{u} G) ν → ∀ f : ℕ → ULift.{v} X → ULift.{w} ℝ, (∀ k, Measurable (f k)) → (∀ᵐ x ∂ν, ∀ g : ULift.{u} G, Tendsto (fun k => dist (f k x) (f k (@SMul.smul _ _ act.toSMul g x))) atTop (𝓝 0)) → ∀ᵐ p ∂ν.prod ν, Tendsto (fun k => dist (f k p.1) (f k p.2)) atTop (𝓝 0)
def stepI (k : ℤ) (b : Bool) (i : I) : I := if b then ![i 0, i 1 + k*i 0] else ![i 0 + k*i 1,i 1]
def hor (i : I) : Bool := decide (|i 1| ≤ |i 0|)
def num (j : Fin 3) : ℤ := 4*(j.val+1)
lemma nz (i : N) : i.val 0 ≠ 0 ∨ i.val 1 ≠ 0 := by
  by_contra! h; apply i.prop; ext n; fin_cases n <;> tauto
def child (p : Fin 3 × N) : N := ⟨stepI (num p.1) (hor p.2.val) p.2.val, by
  intro h; have h0 := congrFun h 0; have h1 := congrFun h 1; have H := nz p.2
  cases he : hor p.2.val <;> simp [stepI, he] at h0 h1 <;> simp_all⟩
lemma same_sector {a b c : ℤ} (j k : Fin 3) (ha : a ≠ 0) (hb : |b| ≤ |a|) (hc : |c| ≤ |a|) (h : b + num j * a = c + num k * a) : j = k ∧ b = c := by
  fin_cases j <;> fin_cases k <;> simp [num] at h ⊢ <;> simp only [abs_eq_max_neg] at hb hc <;> omega
lemma move_out {a b : ℤ} (j : Fin 3) (ha : a ≠ 0) (hb : |b| ≤ |a|) : |a| < |b + num j * a| := by
  fin_cases j <;> simp [num, abs_eq_max_neg] at * <;> omega
lemma non0 {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) (h' : |b| ≤ |a|) : a ≠ 0 := by rintro rfl; simp_all
lemma child_inj : Function.Injective child := by
  rintro ⟨j,x⟩ ⟨k,y⟩ h
  have Xh := nz x; have Y := nz y
  have h0 := congrArg (fun u : N => u.val 0) h
  have h1 := congrArg (fun u : N => u.val 1) h
  have hz : j = k ∧ x.val 0 = y.val 0 ∧ x.val 1 = y.val 1 := by
    by_cases u : |x.val 1| ≤ |x.val 0| <;> by_cases v : |y.val 1| ≤ |y.val 0| <;> simp [child, stepI, hor, u, v] at h0 h1
    · rw [← h0] at v h1; obtain ⟨r,s⟩ := same_sector j k (non0 Xh u) u v h1; exact ⟨r,h0,s⟩
    · have H := move_out j (non0 Xh u) u; have K := move_out k (non0 Y.symm (le_of_not_ge v)) (le_of_not_ge v); rw [h1, h0] at H; omega
    · have H := move_out k (non0 Y v) v; have K := move_out j (non0 Xh.symm (le_of_not_ge u)) (le_of_not_ge u); rw [← h1, ← h0] at H; omega
    · rw [← h1] at v h0; obtain ⟨r,s⟩ := same_sector j k (non0 Xh.symm (le_of_not_ge u)) (le_of_not_ge u) (le_of_not_ge v) h0; exact ⟨r,s,h1⟩
  rcases hz with ⟨rfl,h0,h1⟩
  have : x = y := by apply Subtype.ext; funext i; fin_cases i <;> assumption
  simp [this]
lemma bound (c : I → ℂ) (V : ℝ) (d : Fin 3 → Bool → ℝ)
    (hv : HasSum (fun i : N => ‖c i‖^2) V)
    (hd : ∀ j b, HasSum (fun i : I => ‖c i - c (stepI (num j) b i)‖^2) (d j b)) : V ≤ 2 * ∑ j, ∑ b, d j b := by
  classical
  have hfin (s : Finset N) : 3 * ∑ i ∈ s, ‖c i‖^2 ≤ 2 * V + 2 * ∑ j, ∑ b, d j b := by
    let P := (Finset.univ : Finset (Fin 3)) ×ˢ s
    have H : ∑ p ∈ P, ‖c (child p)‖^2 ≤ V := by
      rw [← Finset.sum_image (f := fun i : N => ‖c i‖^2) child_inj.injOn]; exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) hv
    have E (j : Fin 3) : ∑ i ∈ s, ‖c i - c (child (j,i))‖^2 ≤ ∑ b, d j b := by
      calc
        _ ≤ ∑ i ∈ s, ∑ b : Bool, ‖c i - c (stepI (num j) b i)‖^2 := Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun b => ‖c i - c (stepI (num j) b i)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (hor i.val))
        _ = _ := Finset.sum_comm
        _ ≤ _ := by
          apply Finset.sum_le_sum; intro b _; rw [← Finset.sum_image (f := fun i : I => ‖c i - c (stepI (num j) b i)‖^2) Subtype.val_injective.injOn]; exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) (hd j b)
    have L : ∑ p ∈ P, ‖c p.2‖^2 ≤ ∑ p ∈ P, (2 * ‖c (child p)‖^2 + 2 * ‖c p.2 - c (child p)‖^2) := by
      apply Finset.sum_le_sum; intro p _; have h := norm_le_insert' (c p.2) (c (child p)); nlinarith [sq_nonneg (‖c (child p)‖ - ‖c p.2 - c (child p)‖), norm_nonneg (c p.2)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at L
    simp only [P, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at L H
    linarith [Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => E j)]
  have HH := le_of_tendsto (tendsto_const_nhds.mul hv) (Eventually.of_forall hfin); linarith

noncomputable def mov (k : ℤ) (b : Bool) (x : X) : X := if b then ![x 0 + k • x 1,x 1] else ![x 0,x 1 + k • x 0]
lemma mov_neg (k : ℤ) (b : Bool) (x : X) : mov (-k) b (mov k b x) = x := by ext i; fin_cases i <;> cases b <;> simp [mov]
noncomputable def mvHom (k : ℤ) (b : Bool) : X →+ X where
  toFun := mov k b
  map_zero' := by ext i; fin_cases i <;> cases b <;> simp [mov]
  map_add' x y := by ext i; fin_cases i <;> cases b <;> simp [mov, smul_add, add_add_add_comm]
lemma mv_cont (k : ℤ) (b : Bool) : Continuous (mov k b) := by
  apply continuous_pi; intro i; fin_cases i <;> cases b <;> simp [mov] <;> fun_prop
lemma mv_pres (k : ℤ) (b : Bool) : MeasurePreserving (mov k b) μ μ := by
  apply (mvHom k b).measurePreserving (mv_cont k b) _ rfl
  intro y; exact ⟨mov (-k) b y, by simpa [mvHom] using mov_neg (-k) b y⟩
lemma duality (i : I) (k : ℤ) (b : Bool) (x : X) : mFourier (-i) (mov k b x) = mFourier (-stepI k b i) x := by
  cases b <;> simp [mFourier, Fin.prod_univ_two, stepI, mov, add_zsmul, mul_zsmul, smul_comm (i 0) k, smul_comm (i 1) k, AddCircle.toCircle_add, mul_comm, mul_left_comm]
noncomputable def mvPerm (k : ℤ) (b : Bool) : Equiv.Perm X := ⟨mov k b,mov (-k) b,mov_neg k b,fun x => by simpa using mov_neg (-k) b x⟩
noncomputable def ρ : G →* Equiv.Perm X := FreeGroup.lift (fun j => mvPerm (num j.1) j.2)
noncomputable instance : MulAction G X := MulAction.compHom X ρ
lemma of_val (j : J) : (fun x : X => FreeGroup.of j • x) = mov (num j.1) j.2 := by change ⇑(ρ (FreeGroup.of j)) = _; simp [ρ,mvPerm]
lemma inv_val (j : J) : (fun x : X => (FreeGroup.of j)⁻¹ • x) = mov (-num j.1) j.2 := by change ⇑(ρ (FreeGroup.of j)⁻¹) = _; simp [ρ,mvPerm, Equiv.Perm.inv_def]
lemma act_good (g : G) : Continuous (fun x : X => g • x) ∧ MeasurePreserving (fun x : X => g • x) μ μ := by
  induction g using FreeGroup.induction_on with
  | C1 => simp only [one_smul]; exact ⟨continuous_id, MeasurePreserving.id μ⟩
  | of x => rw [of_val]; exact ⟨mv_cont ..,mv_pres ..⟩
  | inv_of x => rw [inv_val]; exact ⟨mv_cont ..,mv_pres ..⟩
  | mul g h hg hh => simpa [mul_smul, Function.comp_def] using And.intro (hg.1.comp hh.1) (hg.2.comp hh.2)
instance : MeasurableConstSMul G X := ⟨fun g => (act_good g).1.measurable⟩
noncomputable abbrev c (f : X → ℂ) := mFourierCoeff f
noncomputable def ind (s : Set X) : X → ℂ := s.indicator (fun _ => 1)
lemma change_c (s : Set X) (j : J) (i : I) : c (ind (FreeGroup.of j • s)) i = c (ind s) (stepI (num j.1) j.2 i) := by
  let g := FreeGroup.of j
  change (∫ x, mFourier (-i) x • ind (g • s) x ∂μ) = ∫ x, _ ∂μ
  rw [← (act_good g).2.integral_comp (MeasurableEquiv.smul g).measurableEmbedding]
  apply integral_congr_ae; apply Eventually.of_forall; intro x
  have h (x : X) : g • x = mov (num j.1) j.2 x := congrFun (of_val j) x
  dsimp only; rw [← duality,← h]
  by_cases hx : x ∈ s <;> simp [ind,hx]
lemma pars {f : X → ℂ} (hf : MemLp f 2 μ) : HasSum (fun i => ‖c f i‖^2) (∫ x, ‖f x‖^2 ∂μ) := by
  have h := hasSum_sq_mFourierCoeff (hf.toLp f); have he := hf.coeFn_toLp
  have h' : (∫ x, ‖f x‖^2 ∂μ) = ∫ x, ‖hf.toLp f x‖^2 ∂μ := by apply integral_congr_ae; filter_upwards [he] with x hx; rw [hx]
  rw [h']; apply h.congr_fun; intro i; congr 2; apply integral_congr_ae; filter_upwards [he] with x hx; simp [hx]
lemma ind_lp {s : Set X} (hs : MeasurableSet s) : MemLp (ind s) 2 μ := memLp_const _ |>.indicator hs
lemma integral_ind (s : Set X) (hs : MeasurableSet s) : (∫ x, ‖ind s x‖^2 ∂μ) = μ.real s := by
  convert (integral_indicator_const (μ := μ) (E := ℝ) (1 : ℝ) hs) using 1
  · congr 1; funext x; by_cases h : x ∈ s <;> simp [ind, h]
  · simp
lemma integral_diff (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) : (∫ x, ‖ind s x - ind t x‖^2 ∂μ) = μ.real (symmDiff s t) := by
  rw [← integral_ind _ (hs.symmDiff ht)]; congr 1; funext x
  by_cases h : x ∈ s <;> by_cases k : x ∈ t <;> simp [ind, h, k, Set.mem_symmDiff]
lemma c_zero (s : Set X) (hs : MeasurableSet s) : c (ind s) 0 = μ.real s := by simp [c,mFourierCoeff,mFourier_zero,ind,integral_indicator hs]; rfl
lemma c_diff (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) (i : I) : c (fun x => ind s x - ind t x) i = c (ind s) i - c (ind t) i := by
  simp only [c,mFourierCoeff, smul_sub]
  have h (A : Set X) (hA : MeasurableSet A) : Integrable (fun x => mFourier (-i) x • ind A x) μ := by
    apply (((mFourier (-i)).continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)).indicator hA).congr
    apply Eventually.of_forall; intro x; by_cases hx : x ∈ A <;> simp [ind, hx]
  exact integral_sub (h s hs) (h t ht)
lemma energy {s : Set X} (hs : MeasurableSet s) : HasSum (fun i : N => ‖c (ind s) i‖^2) (μ.real s * (1-μ.real s)) := by
  have h := pars (ind_lp hs); rw [integral_ind _ hs] at h
  apply (hasSum_subtype_iff_indicator (s := {i : I | i ≠ 0}) (f := fun i => ‖c (ind s) i‖^2)).2
  rw [show μ.real s * (1-μ.real s) = μ.real s - (μ.real s)^2 by ring]
  apply (h.sub (hasSum_ite_eq (0 : I) (μ.real s^2))).congr_fun
  intro i; by_cases hi : i = 0 <;> simp [hi,Set.indicator,c_zero _ hs,abs_of_nonneg measureReal_nonneg]
lemma delta (s : Set X) (hs : MeasurableSet s) (j : J) : HasSum (fun i : I => ‖c (ind s) i - c (ind s) (stepI (num j.1) j.2 i)‖^2) (μ.real (symmDiff s (FreeGroup.of j • s))) := by
  let t := FreeGroup.of j • s; have ht : MeasurableSet t := hs.const_smul _
  have h := pars ((ind_lp hs).sub (ind_lp ht))
  change HasSum (fun i => ‖c (fun x => ind s x - ind t x) i‖^2) (∫ x, ‖ind s x - ind t x‖^2 ∂μ) at h
  rw [integral_diff s t hs ht] at h
  apply h.congr_fun; intro i; rw [c_diff _ _ hs ht]; simp only [t, change_c]
lemma strong : OMA.S_mo_310695.StronglyErgodic G μ := by
  refine ⟨fun g => (act_good g).2, ?_⟩; intro A hA h
  let d (n : ℕ) (j : Fin 3) (b : Bool) := μ.real (symmDiff (A n) (FreeGroup.of (j,b) • A n))
  have hd (j b) : Tendsto (fun n => d n j b) atTop (𝓝 0) := by simpa [d,Measure.real,Function.comp_def] using (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp (h (FreeGroup.of (j,b)))
  have hsum : Tendsto (fun n => 2 * ∑ j, ∑ b, d n j b) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (2:ℝ))).mul (tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun j _ => tendsto_finsetSum (Finset.univ : Finset Bool) (fun b _ => hd j b)))
  have hle (n) : μ.real (A n) ≤ 1 := by simpa using measureReal_mono (μ := μ) (subset_univ (A n))
  exact squeeze_zero (fun n => mul_nonneg measureReal_nonneg (sub_nonneg.mpr (hle n))) (fun n => bound _ _ (d n) (energy (hA n)) (fun j b => delta _ (hA n) (j,b))) hsum

noncomputable def F : Finset G := insert 1 ((Finset.univ.image FreeGroup.of) ∪ (Finset.univ.image (fun j : J => (FreeGroup.of j)⁻¹)))
noncomputable def B : ℕ → Finset G | 0 => 1 | n+1 => B n * F
lemma bone (n : ℕ) : 1 ∈ B n := by induction n with | zero => simp [B] | succ n h => simpa only [one_mul,B] using Finset.mul_mem_mul h (show (1 : G) ∈ F by simp [F])
def reach (n : ℕ) (s : Set X) := ⋃ g ∈ B n, (fun x : X => g • x) ⁻¹' s
lemma mem_reach {n : ℕ} {s : Set X} {x : X} : x ∈ reach n s ↔ ∃ g ∈ B n, g • x ∈ s := by simp [reach]
lemma reach_of_mem {s : Set X} {x : X} (h : x ∈ s) (n : ℕ) : x ∈ reach n s := mem_reach.mpr ⟨1,bone n,by simpa⟩
lemma reach_step {s : Set X} {x : X} {g : G} (hg : g ∈ F) (n : ℕ) (h : g • x ∈ reach n s) : x ∈ reach (n+1) s := by
  obtain ⟨a,ha,hax⟩ := mem_reach.mp h; exact mem_reach.mpr ⟨a*g,Finset.mul_mem_mul ha hg,by simpa [mul_smul]⟩
lemma reach_mono (s : Set X) : Monotone (fun n => reach n s) := monotone_nat_of_le_succ fun n x hx => reach_step (g := 1) (by simp [F]) n (by simpa)
noncomputable def bit (s : Set X) (x : X) : ℝ := s.indicator (fun _ => 1) x
noncomputable def total (s : Set X) (n : ℕ) (x : X) := ∑ j ∈ Finset.range n, bit (reach j s) x
noncomputable def avg (s : Set X) (n : ℕ) (x : X) := total s (n+1) x / (n+1)
lemma avg_one {s : Set X} {x : X} (h : x ∈ s) (n : ℕ) : avg s n x = 1 := by simp [avg,total,bit,reach_of_mem h]; positivity
lemma avg_zero {s : Set X} {n : ℕ} {x : X} (h : x ∉ reach n s) : avg s n x = 0 := by
  have H (j) (hj : j ∈ Finset.range (n+1)) : x ∉ reach j s := fun k => h (reach_mono s (by simpa using hj : j ≤ n) k)
  have E : total s (n+1) x = 0 := Finset.sum_eq_zero (fun j hj => show bit (reach j s) x = 0 by simp [bit,H j hj])
  simp [avg,E]
lemma sum_shift (s : Set X) {g : G} (hg : g ∈ F) (n : ℕ) (x : X) : total s n (g • x) ≤ total s n x + 1 := by
  have H : total s n (g • x) ≤ ∑ j ∈ Finset.range n, bit (reach (j+1) s) x := by
    apply Finset.sum_le_sum; intro j hj; by_cases h : g • x ∈ reach j s
    · simp [bit,h,reach_step hg j h]
    · by_cases hh : x ∈ reach (j+1) s <;> simp [bit,h,hh]
  have E := Finset.sum_range_succ' (fun j => bit (reach j s) x) n
  rw [Finset.sum_range_succ] at E
  have lo : 0 ≤ bit (reach 0 s) x := by by_cases h : x ∈ reach 0 s <;> simp [bit,h]
  have hi : bit (reach n s) x ≤ 1 := by by_cases h : x ∈ reach n s <;> simp [bit,h]
  dsimp [total] at *; linarith
lemma generators (g : G) (hg : g ∈ F) : g⁻¹ ∈ F := by
  simp only [F,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hg
  rcases hg with rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;> simp [F]
lemma avg_Lip {g : G} (hg : g ∈ F) (s : Set X) (n : ℕ) (x : X) : dist (avg s n x) (avg s n (g • x)) ≤ 1 / (n+1) := by
  have h1 := sum_shift s hg (n+1) x
  have h2 := sum_shift s (generators _ hg) (n+1) (g • x); rw [inv_smul_smul] at h2
  rw [Real.dist_eq,avg,avg,← sub_div, abs_div,abs_of_pos (by positivity : (0:ℝ) < n+1)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
lemma meas_reach {s : Set X} (hs : MeasurableSet s) (n : ℕ) : MeasurableSet (reach n s) := by apply MeasurableSet.biUnion (B n).countable_toSet; intro g hg; exact (measurable_const_smul g) hs
lemma meas_avg {s : Set X} (hs : MeasurableSet s) (n : ℕ) : Measurable (avg s n) := by unfold avg total bit; fun_prop (disch := apply meas_reach hs)
lemma meas_bound (s : Set X) (hs : MeasurableSet s) (n : ℕ) : μ (reach n s) ≤ (B n).card * μ s := by
  calc
    _ ≤ ∑ g ∈ B n, μ ((fun x : X => g • x) ⁻¹' s) := measure_biUnion_finset_le ..
    _ = _ := by simp [((act_good _).2).measure_preimage hs.nullMeasurableSet, nsmul_eq_mul]
instance nulls : NullSingletonClass μ := by
  constructor; intro x; rw [Measure.addHaar_singleton]; by_contra hn
  have hI : (Ioc (0:ℝ) (0+1)).Infinite := Set.Ioc_infinite (by norm_num)
  have := hI.to_subtype
  have : Infinite UnitAddCircle := Infinite.of_injective _ (AddCircle.equivIoc (1:ℝ) 0).symm.injective
  have : Infinite X := Infinite.of_injective (fun a : UnitAddCircle => (fun _ => a : X)) (fun _ _ h => congrFun h 0)
  exact (measure_ne_top μ univ) ((infinite_univ : (univ : Set X).Infinite).meas_eq_top ⟨_,hn,fun a _ => (Measure.addHaar_singleton μ a).ge⟩)
lemma cover (δ : ℝ≥0∞) (hδ : 0 < δ) : ∃ (s : Finset (Set X)), (∀ t ∈ s, IsOpen t ∧ μ t ≤ δ) ∧ ∀ x, ∃ t ∈ s, x ∈ t := by
  classical
  choose U hU ho hm using fun x : X => ({x} : Set X).exists_isOpen_lt_of_lt (μ := μ) δ (by simpa using hδ)
  obtain ⟨a,ha⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr ⟨x,hU x (mem_singleton x)⟩)
  refine ⟨a.image U, ?_, ?_⟩
  · intro t ht; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht; exact ⟨ho x,(hm x).le⟩
  · intro x; obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ha (mem_univ x)); exact ⟨_,Finset.mem_image_of_mem U hy,hxy⟩
lemma all_inv (σ : ℕ → X → ℝ) (h : ∀ g ∈ F, ∀ x, Tendsto (fun k => dist (σ k x) (σ k (g • x))) atTop (𝓝 0)) (g : G) : ∀ x, Tendsto (fun k => dist (σ k x) (σ k (g • x))) atTop (𝓝 0) := by
  induction g using FreeGroup.induction_on with
  | C1 => exact h _ (by simp [F])
  | of j => exact h _ (by simp [F])
  | inv_of j => exact h _ (by simp [F])
  | mul g a hg ha => intro x; simp_rw [mul_smul]; exact squeeze_zero (fun _ => dist_nonneg) (fun k => dist_triangle _ (σ k (a • x)) _) (by simpa using (ha x).add (hg (a • x)))
lemma levels {a : ℕ → Type*} [∀ n, Finite (a n)] : Tendsto (fun p : Σ n, a n => p.1) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]; apply Tendsto.cofinite_of_finite_preimage_singleton; intro n
  apply (finite_range (Sigma.mk n : a n → Σ j, a j)).subset; rintro ⟨j,i⟩ (rfl : j = n); exact ⟨i,rfl⟩
lemma enum {a : ℕ → Type*} [∀ n, Nonempty (a n)] [∀ n, Finite (a n)] : Nonempty (ℕ ≃ Σ n, a n) := by
  have : Infinite (Σ n, a n) := Infinite.of_injective (fun n => Sigma.mk n (Classical.choice (inferInstance : Nonempty (a n)))) (fun _ _ h => congrArg Sigma.fst h)
  letI := Encodable.ofCountable (Σ n, a n); letI := Denumerable.ofEncodableOfInfinite (Σ n, a n); exact ⟨(Denumerable.eqv _).symm⟩
lemma separate (C : ℕ → Finset (Set X)) (e : ℕ ≃ Σ n, ↥(C n)) (f : Set X → ℕ → X → ℝ) (R : ℕ → Set X → Set X) (h1 : ∀ {s : Set X} {x : X}, x ∈ s → ∀ n, f s n x = 1) (h0 : ∀ {s n y}, y ∉ R n s → f s n y = 0) (hc : ∀ n (x : X), ∃ s ∈ C n, x ∈ s) (ε : ℕ → ℝ≥0∞) (hε : (∑' n, ε n) < ⊤) (hb : ∀ n s, s ∈ C n → μ (R n s) ≤ ε n) : ¬ ∀ᵐ p ∂μ.prod μ, Tendsto (fun k => dist (f (e k).2.val (e k).1 p.1) (f (e k).2.val (e k).1 p.2)) atTop (𝓝 0) := by
  intro H; obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod H).exists
  choose s hs hxs using fun n => hc n x
  let p (n : ℕ) : Σ j, ↥(C j) := ⟨n,s n,hs n⟩
  let k (n) := e.symm (p n)
  have hk : Function.Injective k := fun a b h => congrArg Sigma.fst (e.symm.injective h)
  have hsum : (∑' n, μ (R n (s n))) ≠ ⊤ := ne_top_of_le_ne_top hε.ne (ENNReal.tsum_le_tsum fun n => hb n _ (hs n))
  obtain ⟨y, hy, hy'⟩ := (hx.and (ae_eventually_notMem hsum)).exists
  have hh := (hy.comp hk.nat_tendsto_atTop).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨n,hlt,hn⟩ := (hh.and hy').exists
  change dist (f (e (e.symm (p n))).2.val (e (e.symm (p n))).1 x) (f (e (e.symm (p n))).2.val (e (e.symm (p n))).1 y) < 1 at hlt
  rw [e.apply_symm_apply] at hlt
  change dist (f (s n) n x) (f (s n) n y) < 1 at hlt
  rw [h1 (hxs n),h0 hn] at hlt; norm_num [Real.dist_eq] at hlt
lemma failSeq : ∃ σ : ℕ → X → ℝ, (∀ k, Measurable (σ k)) ∧ (∀ x, ∀ g : G, Tendsto (fun k => dist (σ k x) (σ k (g • x))) atTop (𝓝 0)) ∧ ¬ ∀ᵐ p ∂μ.prod μ, Tendsto (fun k => dist (σ k p.1) (σ k p.2)) atTop (𝓝 0) := by
  classical
  obtain ⟨δ,hδ,hε⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable (ε := ⊤) (by simp) (fun n => ((B n).card : ℝ≥0∞)) (by simp)
  choose C hC hcover using fun n => cover (δ n) (by exact_mod_cast hδ n)
  have hne : ∀ n, Nonempty ↥(C n) := by intro n; obtain ⟨s,hs,_⟩ := hcover n 0; exact ⟨s,hs⟩
  obtain ⟨e⟩ := enum (a := fun n => ↥(C n))
  let σ (k : ℕ) := avg (e k).2.val (e k).1
  refine ⟨σ, fun k => meas_avg (hC _ _ (e k).2.prop).1.measurableSet _, ?_, ?_⟩
  · have ht : Tendsto (fun k => (e k).1) atTop atTop := levels.comp (Nat.cofinite_eq_atTop ▸ e.injective.tendsto_cofinite)
    intro x g; apply all_inv σ _ g x; intro a ha y
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => avg_Lip ha _ _ y) (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht)
  · exact separate C e avg reach @avg_one @avg_zero hcover _ hε (fun n s hs => (meas_bound s (hC n s hs).1.measurableSet n).trans (mul_le_mul_of_nonneg_left (hC n s hs).2 zero_le))

lemma lifted_false : ¬ Lifted.{u,v,w} := by
  intro H
  obtain ⟨σ,hm,hi,hf⟩ := failSeq
  let e : X ≃ᵐ ULift.{v} X := MeasurableEquiv.ulift.symm
  let ν := μ.map e
  have ep : MeasurePreserving e μ ν := e.measurable.measurePreserving _
  have : IsProbabilityMeasure ν := ⟨by simp [ν,Measure.map_apply e.measurable]⟩
  letI : MulAction (ULift.{u} G) (ULift.{v} X) := { smul := fun g x => ⟨g.down • x.down⟩, one_smul := fun x => by cases x; simp, mul_smul := fun g h x => by cases x; simp [mul_smul] }
  have he' : OMA.S_mo_310695.StronglyErgodic (ULift.{u} G) ν := by
    constructor
    · intro g; exact ep.comp ((strong.1 g.down).comp ep.symm)
    · intro A hA ha
      let A' := fun n => e ⁻¹' A n
      have eqm (s : Set (ULift.{v} X)) : μ (e ⁻¹' s) = ν s := ep.measure_preimage_emb e.measurableEmbedding _
      have eqr (n) : μ.real (A' n) = ν.real (A n) := congrArg ENNReal.toReal (eqm _)
      simp_rw [← eqr]
      apply strong.2 A' (fun n => e.measurable (hA n)); intro g
      convert ha (ULift.up g) using 1
      funext n; rw [← eqm]; congr 1; ext x
      simp only [mem_symmDiff, mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, A']; rfl
  let f (k : ℕ) (x : ULift.{v} X) : ULift.{w} ℝ := ⟨σ k x.down⟩
  have K := H ν he' f (fun k => MeasurableEquiv.ulift.symm.measurable.comp ((hm k).comp e.symm.measurable)) (Eventually.of_forall (fun x g => hi x.down g.down))
  exact hf ((ep.prod ep).quasiMeasurePreserving.ae K)
end Counter
open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310695.main) := by
  intro H; apply lifted_false; intro a ν hν; exact H (ULift G) (ULift X) (ULift ℝ) ν