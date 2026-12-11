import OMAStatements.S_mo_366817

namespace MarketConvergence
open Finset OMA.S_mo_366817
private theorem scalar (a y v : ℝ) (ha : 0<a) (hy : 0<y) (hv : 0<v) :
    0 ≤ (y - a * Real.log (y/v)) - (a - a * Real.log (a/v)) ∧
    (y ≠ a → 0 < (y - a * Real.log (y/v)) - (a - a * Real.log (a/v))) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy ha)
  rw [Real.log_div hy.ne' ha.ne'] at h
  rw [Real.log_div hy.ne' hv.ne',Real.log_div ha.ne' hv.ne']
  have hh := mul_le_mul_of_nonneg_left h ha.le
  have id : a * (y / a - 1) = y-a := by field_simp
  rw [id] at hh
  refine ⟨by linarith, fun hne => ?_⟩
  have h' := Real.log_lt_sub_one_of_pos (div_pos hy ha) (by intro he; apply hne; exact (div_eq_one_iff_eq ha.ne').mp he)
  rw [Real.log_div hy.ne' ha.ne'] at h'
  have h'' := mul_lt_mul_of_pos_left h' ha
  rw [id] at h''
  linarith

private theorem diag_cert {n : ℕ} [NeZero n] (V : Fin n → Vec n) (b : Vec n)
    (vpos : ∀ i j, 0 < V i j) (bpos : Pos b)
    (best : ∀ i j, b i / V i i ≤ b j / V i j) : ∀ p, Opt V b p ↔ p=b := by
  let sep := fun p : Vec n => ∑ i, (p i-b i*Real.log (p i/V i i))
  have ub (p : Vec n) (hp : Pos p) : sep p ≤ objective V b p := by
    unfold sep objective
    rw [Finset.sum_sub_distrib]
    apply sub_le_sub_left
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (bpos i).le
    apply Real.log_le_log
    · exact (Finset.lt_inf'_iff _).2 (fun j _ => div_pos (hp j) (vpos i j))
    · exact Finset.inf'_le _ (Finset.mem_univ i)
  have eqb : sep b = objective V b b := by
    unfold sep objective
    rw [Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have he : univ.inf' univ_nonempty (fun j => b j/V i j) = b i/V i i :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ i)) ((Finset.le_inf'_iff _ _).2 fun j _ => best i j)
    rw [he]
  have strict (p : Vec n) (hp : Pos p) (ne : p≠b) : sep b < sep p := by
    obtain ⟨j,hj⟩ : ∃ j, p j ≠ b j := by by_contra! h; exact ne (funext h)
    apply Finset.sum_lt_sum
    · intro i _
      linarith [(scalar _ _ _ (bpos i) (hp i) (vpos i i)).1]
    · exact ⟨j,Finset.mem_univ _,by linarith [(scalar _ _ _ (bpos j) (hp j) (vpos j j)).2 hj]⟩
  intro p
  constructor
  · intro h
    by_contra ne
    have := (strict p h.1 ne).trans_le (ub p h.1)
    rw [eqb] at this
    exact (not_lt_of_ge (h.2 b bpos)) this
  · intro heq
    subst p
    refine ⟨bpos, fun y hy => ?_⟩
    by_cases he : y=b
    · rw [he]
    · rw [←eqb]; exact (strict y hy he).le.trans (ub y hy)

theorem two_cycle :
    unif ≠ other ∧ (∀ p, Opt val3 (spend end3 unif) p ↔ p=other) ∧
    (∀ p, Opt val3 (spend end3 other) p ↔ p=unif) := by
  have ea : spend end3 unif = other := by
    funext i; fin_cases i <;> norm_num [spend,end3,unif,other,Fin.sum_univ_succ]
  have eb : spend end3 other = unif := by
    funext i; fin_cases i <;> norm_num [spend,end3,unif,other,Fin.sum_univ_succ]
  have pos : ∀ i j, 0 < val3 i j := by intro i j; unfold val3; split <;> norm_num
  rw [ea,eb]
  refine ⟨?_,diag_cert _ _ pos ?_ ?_,diag_cert _ _ pos ?_ ?_⟩
  · intro h; have := congrFun h 0; norm_num [unif,other] at this
  · intro i; fin_cases i <;> norm_num [other]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [val3,other,Fin.isValue]
  · intro i; norm_num [unif]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [val3,unif,Fin.isValue]

private theorem l1_nonexp {n m : ℕ} (P : Vec n → Vec m)
    (order : ∀ b c, Pos b → Pos c → b ≤ c → P b ≤ P c)
    (mass : ∀ b, Pos b → ∑ i, P b i = ∑ j, b j) (b c : Vec n) (hb : Pos b) (hc : Pos c) :
    dist₁ (P b) (P c) ≤ dist₁ b c := by
  have hd : Pos (b ⊔ c) := fun i => lt_of_lt_of_le (hb i) (le_max_left _ _)
  have hl := order b (b⊔c) hb hd le_sup_left
  have hr := order c (b⊔c) hc hd le_sup_right
  calc
    dist₁ (P b) (P c) ≤ ∑ i, (2*P (b⊔c) i - P b i - P c i) := by
      apply Finset.sum_le_sum; intro i _
      exact abs_le.mpr ⟨by linarith [hl i,hr i],by linarith [hl i,hr i]⟩
    _ = ∑ i, (2*(b ⊔ c) i-b i-c i) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mass _ hd,mass _ hb,mass _ hc]
    _ = dist₁ b c := by
      apply Finset.sum_congr rfl; intro i _
      change 2*max (b i) (c i)-b i-c i=|b i-c i|
      rcases le_total (b i) (c i) with h|h
      · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

private theorem mix {n m : ℕ} [NeZero m] (E : Fin n → Vec m) (h : Vec n)
    (floor : ∀ i j, h i ≤ E i j) (cols : ∀ j, ∑ i, E i j = 1)
    (q s : Vec m) (hq : Simplex q) (hs : Simplex s) :
    dist₁ (spend E q) (spend E s) ≤ (1-∑ i, h i)*dist₁ q s := by
  have cancel (i : Fin n) : spend E q i - spend E s i = ∑ j, (E i j-h i)*(q j-s j) := by
    simp only [spend,sub_mul,mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum,hq.2,hs.2]
    ring
  calc
    dist₁ (spend E q) (spend E s) ≤ ∑ i, ∑ j, (E i j-h i)*|q j-s j| := by
      apply Finset.sum_le_sum; intro i _
      rw [cancel]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (floor i j))])
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,Finset.sum_sub_distrib,cols,dist₁,Finset.mul_sum]

private theorem income_pos {n m : ℕ} (E : Fin n → Vec m) (he : ∀ i j, 0 < E i j)
    {q : Vec m} (hq : Simplex q) : Pos (spend E q) := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < q j := by
    by_contra! h
    have hz : ∀ j, q j = 0 := fun j => le_antisymm (h j) (hq.1 j)
    simpa [hz] using hq.2
  intro i
  exact Finset.sum_pos' (fun j _ => mul_nonneg (he i j).le (hq.1 j)) ⟨j,mem_univ _,mul_pos (he i j) hj⟩

private theorem income_sum {n m : ℕ} (E : Fin n → Vec m) (cols : ∀ j, ∑ i, E i j = 1)
    (q : Vec m) : (∑ i, spend E q i) = ∑ j, q j := by
  unfold spend; rw [Finset.sum_comm]; simp [←Finset.sum_mul,cols]

private theorem cross_cost {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (vpos : ∀ i j, 0<V i j)
    (b c : Vec n) (hb : Pos b) (bc : b ≤ c) (x y : Vec m) (hx : Pos x) (hy : Pos y) :
    objective V b (x⊓y) + objective V c (x⊔y) ≤ objective V b x + objective V c y := by
  let r := fun (i : Fin n) (p : Vec m) => univ.inf' univ_nonempty (fun j => p j / V i j)
  have pos (i : Fin n) {p : Vec m} (hp : Pos p) : 0 < r i p :=
    (Finset.lt_inf'_iff _).2 fun j _ => div_pos (hp j) (vpos i j)
  have mono (i : Fin n) {p s : Vec m} (h : p ≤ s) : r i p ≤ r i s := by
    apply (Finset.le_inf'_iff _ _).2
    intro j _
    exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (div_le_div_of_nonneg_right (h j) (vpos i j).le)
  have mn (i : Fin n) : r i (x⊓y) = min (r i x) (r i y) := by
    refine le_antisymm (le_min (mono i inf_le_left) (mono i inf_le_right)) ?_
    apply (Finset.le_inf'_iff _ _).2
    intro j _
    change _ ≤ min (x j) (y j) / V i j
    rcases le_total (x j) (y j) with hh|hh
    · rw [min_eq_left hh]; exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    · rw [min_eq_right hh]; exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  have gain (i : Fin n) :
      b i*Real.log (r i x) + c i*Real.log (r i y) ≤
        b i*Real.log (r i (x⊓y)) + c i*Real.log (r i (x⊔y)) := by
    rw [mn]
    have hcx := (hb i).trans_le (bc i)
    rcases le_total (r i x) (r i y) with hh|hh
    · rw [min_eq_left hh]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (Real.log_le_log (pos i hy) (mono i le_sup_right)) hcx.le)
    · rw [min_eq_right hh]
      have sorted := mul_nonneg (sub_nonneg.mpr (bc i))
        (sub_nonneg.mpr (Real.log_le_log (pos i hy) hh))
      have hmax := mul_le_mul_of_nonneg_left (Real.log_le_log (pos i hx) (mono i (show x ≤ x⊔y from le_sup_left))) hcx.le
      linarith
  have gainSum := Finset.sum_le_sum (s:=univ) (fun i _ => gain i)
  simp only [Finset.sum_add_distrib] at gainSum
  have conserve : (∑ j, (x⊓y) j) + (∑ j, (x⊔y) j) = (∑ j, x j) + (∑ j, y j) := by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => min_add_max _ _
  unfold objective; simp only [r, Pi.inf_apply, Pi.sup_apply] at gainSum conserve ⊢
  linarith only [gainSum,conserve]

private theorem price_order {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (vpos : ∀ i j, 0<V i j)
    (P : Vec n → Vec m) (opt : ∀ b, Pos b → ∀ y, Opt V b y ↔ y=P b) :
    ∀ b c, Pos b → Pos c → b ≤ c → P b ≤ P c := by
  intro b c hb hc bc
  have xb := (opt b hb _).2 rfl
  have yc := (opt c hc _).2 rfl
  have hmin : Pos ((P b)⊓(P c)) := fun j => lt_min (xb.1 j) (yc.1 j)
  have hmax : Pos ((P b)⊔(P c)) := fun j => (xb.1 j).trans_le (le_max_left _ _)
  have h := cross_cost V vpos b c hb bc _ _ xb.1 yc.1
  have small := xb.2 _ hmin
  have large := yc.2 _ hmax
  have hEq := (opt b hb _).mp (show Opt V b ((P b)⊓(P c)) from
    ⟨hmin,fun y hy => by linarith only [h,large,xb.2 y hy]⟩)
  exact inf_eq_left.mp hEq

private theorem convergence {m : ℕ} [NeZero m] (F : State m → State m) {K : ℝ}
    (hK : 0 ≤ K) (h1 : K < 1) (c : ∀ x y, dist₁ (point (F x)) (point (F y)) ≤
        K * dist₁ (point x) (point y)) :
    ∃ s : State m, F s = s ∧ (∀ t, F t = t → t=s) ∧
      ∀ q : State m, Filter.Tendsto (fun k : ℕ => F^[k] q) Filter.atTop (nhds s) := by
  have hclosed : IsClosed {x : PiLp 1 (fun _ : Fin m => ℝ) | Simplex x.ofLp} :=
    (isClosed_stdSimplex ℝ (Fin m)).preimage (PiLp.continuous_ofLp 1 (fun _ : Fin m => ℝ))
  let _ : CompleteSpace (State m) := hclosed.completeSpace_coe
  let _ : Nonempty (State m) := ⟨⟨WithLp.toLp 1 (Pi.single (0 : Fin m) (1:ℝ)),
    single_mem_stdSimplex ℝ 0⟩⟩
  have hd (x y : State m) : dist x y = dist₁ (point x) (point y) := by
    change dist x.val y.val = _
    rw [PiLp.dist_eq_of_L1]
    simp only [dist₁,point,Real.dist_eq]
  let K' : NNReal := ⟨K,hK⟩
  have hc : ContractingWith K' F := by
    refine ⟨h1,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [hd,hd]
    change _ ≤ K * _
    exact c x y
  exact ⟨hc.fixedPoint F, hc.fixedPoint_isFixedPt, fun _ ht => hc.fixedPoint_unique ht,
    hc.tendsto_iterate_fixedPoint⟩

/-- The static Fisher optimizer for strictly positive preferences and budgets
exists and is unique. -/
def H1 : Prop := ∀ (n m : ℕ) [NeZero m] (V : Fin n → Vec m), (∀ i j, 0<V i j) →
    (0<n) → ∃ P : Vec n → Vec m, ∀ b, Pos b → ∀ y, Opt V b y ↔ y=P b

/-- Spending exhausts the budget at an exact positive price minimizer. -/
def H2 : Prop := ∀ (n m : ℕ) [NeZero m] (V : Fin n → Vec m), (∀ i j, 0<V i j) →
  ∀ b y, Pos b → Opt V b y → ∑ j, y j = ∑ i, b i

theorem positive (h1 : H1) (h2 : H2) : PositiveCase := by
  intro n m _ _ V E hv he cols
  obtain ⟨P,opt⟩ := h1 n m V hv (Nat.pos_of_ne_zero (NeZero.ne n))
  have mass (b) (hb : Pos b) := h2 n m V hv b (P b) hb ((opt b hb _).2 rfl)
  have bpos (q : State m) : Pos (spend E (point q)) := income_pos E he q.property
  let F : State m → State m := fun q =>
    ⟨WithLp.toLp 1 (P (spend E (point q))),
      fun j => (((opt _ (bpos q) _).2 rfl).1 j).le,
      (mass _ (bpos q)).trans ((income_sum _ cols _).trans q.property.2)⟩
  have contraction (h : Vec n) (floor : ∀ i j, h i ≤ E i j) (q s : State m) :
      dist₁ (point (F q)) (point (F s)) ≤ (1-∑ i, h i)*dist₁ (point q) (point s) :=
    (l1_nonexp P (price_order V hv P opt) mass _ _ (bpos q) (bpos s)).trans
      (mix E h floor cols _ _ q.property s.property)
  refine ⟨F, fun q => opt _ (bpos q), fun h _ hf => contraction h hf,?_⟩
  let h : Vec n := fun i => univ.inf' univ_nonempty (E i)
  have hf (i j) : h i ≤ E i j := Finset.inf'_le _ (Finset.mem_univ _)
  have hp (i) : 0 < h i := (Finset.lt_inf'_iff _).2 fun j _ => he i j
  have hm : (∑ i, h i) ≤ 1 := (Finset.sum_le_sum (fun i _ => hf i (0:Fin m))).trans_eq (cols 0)
  have hpos : 0 < ∑ i, h i := Finset.sum_pos (fun i _ => hp i) univ_nonempty
  exact convergence F (sub_nonneg.mpr hm) (sub_lt_self _ hpos) (contraction h hf)

theorem total_budget : H2 := by
  intro n m _ V vpos b y _ opt
  let A : ℝ := ∑ j, y j
  let B : ℝ := ∑ i, b i
  let g := fun t : ℝ => Real.exp t * A - t*B
  have ident (t : ℝ) : objective V b (fun j => Real.exp t * y j) =
      objective V b y + (g t - g 0) := by
    have hr (i : Fin n) : univ.inf' univ_nonempty (fun j => Real.exp t * y j / V i j) =
        Real.exp t * univ.inf' univ_nonempty (fun j => y j / V i j) := by
      obtain ⟨j,hj,eq⟩ := Finset.exists_mem_eq_inf' (s:=univ) univ_nonempty (fun j => y j / V i j)
      apply le_antisymm
      · rw [eq,←mul_div_assoc]
        exact Finset.inf'_le _ hj
      · apply (Finset.le_inf'_iff _ _).2; intro l hl
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hl) (Real.exp_pos t).le
    have hp (i : Fin n) : 0 < univ.inf' univ_nonempty (fun j => y j / V i j) :=
      (Finset.lt_inf'_iff _).2 fun j _ => div_pos (opt.1 j) (vpos i j)
    unfold objective
    simp only [hr, Real.log_mul (Real.exp_ne_zero _) (hp _).ne',Real.log_exp, mul_add,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,g,A,B,Real.exp_zero,one_mul,zero_mul,sub_zero]
    ring
  have hm : IsLocalMin g 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have ht := opt.2 (fun j => Real.exp t * y j) (fun j => mul_pos (Real.exp_pos t) (opt.1 j))
    rw [ident] at ht
    linarith
  have hder := hm.hasDerivAt_eq_zero (((Real.hasDerivAt_exp 0).mul_const A).sub ((hasDerivAt_id (0:ℝ)).mul_const B))
  simpa [A,B,sub_eq_zero] using hder

private noncomputable def utility {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (u : Vec m) (i : Fin n) :=
  univ.inf' univ_nonempty (fun j => u j - Real.log (V i j))

private noncomputable def loss {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (b : Vec n) (u : Vec m) :=
  (∑ j, Real.exp (u j)) - ∑ i, b i*utility V u i

private theorem loss_cont {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (b : Vec n) :
    Continuous (loss V b) := by
  have h (i : Fin n) : Continuous (fun u : Vec m => utility V u i) :=
    Continuous.finset_inf'_apply univ_nonempty (fun j _ => (continuous_apply j).sub continuous_const)
  unfold loss
  exact (continuous_finsetSum _ fun j _ => Real.continuous_exp.comp (continuous_apply j)).sub
    (continuous_finsetSum _ fun i _ => continuous_const.mul (h i))

private theorem translate_loss {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (vpos : ∀ i j, 0<V i j)
    (b : Vec n) (p : Vec m) (hp : Pos p) :
    objective V b p = loss V b (fun j => Real.log (p j)) := by
  unfold objective loss
  simp only [Real.exp_log (hp _)]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  congr 1
  obtain ⟨k,hk,e⟩ := Finset.exists_mem_eq_inf' (s:=univ) univ_nonempty (fun j => p j/V i j)
  rw [e,Real.log_div (hp k).ne' (vpos i k).ne']
  apply le_antisymm
  · apply (Finset.le_inf'_iff _ _).2
    intro j _
    have hle := Finset.inf'_le (fun j => p j/V i j) (mem_univ j)
    rw [e] at hle
    have hh := Real.log_le_log (div_pos (hp k) (vpos i k)) hle
    simpa only [Real.log_div (hp _).ne' (vpos i _).ne'] using hh
  · exact Finset.inf'_le _ (mem_univ k)

private theorem min_loss {n m : ℕ} [NeZero m] (hn : 0<n) (V : Fin n → Vec m)
    (b : Vec n) (hb : Pos b) : ∃ u : Vec m, ∀ v, loss V b u ≤ loss V b v := by
  let B := ∑ i, b i
  have Bpos : 0 < B := Finset.sum_pos (fun i _ => hb i) ⟨⟨0,hn⟩,mem_univ _⟩
  let d := fun j => ∑ i, b i*Real.log (V i j)
  let C := loss V b 0
  let lo := fun j => (d j-C)/B
  let hi := fun j => C-d j+(B+1)*(Real.log (B+1)-1)
  have sublevel {u : Vec m} (h : loss V b u ≤ C) : u ∈ Set.Icc lo hi := by
    have fj (j : Fin m) : (∑ k, Real.exp (u k)) - B*u j + d j ≤ loss V b u := by
      have t := Finset.sum_le_sum (s:=univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (Finset.inf'_le (fun k => u k - Real.log (V i k)) (mem_univ j)) (hb i).le)
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at t
      unfold loss utility; dsimp [B,d]; linarith only [t]
    constructor
    · intro j; change (d j-C)/B ≤ u j
      apply (div_le_iff₀ Bpos).2
      have expNon : 0 ≤ ∑ k, Real.exp (u k) := Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
      nlinarith only [expNon, fj j, h]
    · intro j; change u j ≤ C-d j+(B+1)*(Real.log (B+1)-1)
      have Apos : 0 < B+1 := by linarith
      have tangent := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u j-Real.log (B+1))) Apos.le
      rw [Real.exp_sub,Real.exp_log Apos,div_mul_cancel₀ _ Apos.ne'] at tangent
      have single := Finset.single_le_sum (f:=fun k => Real.exp (u k))
        (fun k _ => (Real.exp_pos _).le) (mem_univ j)
      nlinarith only [h,fj j,single,tangent]
  obtain ⟨u,hu,hm⟩ := (isCompact_Icc (a:=lo) (b:=hi)).exists_isMinOn
    ⟨0,sublevel le_rfl⟩ (loss_cont V b).continuousOn
  refine ⟨u,fun v => ?_⟩
  by_cases hv : loss V b v ≤ C
  · exact hm (sublevel hv)
  · exact (hm (sublevel (u:=0) le_rfl)).trans (le_of_not_ge hv)

private theorem unique_loss {n m : ℕ} [NeZero m] (V : Fin n → Vec m) (b : Vec n)
    (hb : Pos b) (u v : Vec m) (hu : ∀ w, loss V b u ≤ loss V b w)
    (hv : ∀ w, loss V b v ≤ loss V b w) : u=v := by
  by_contra hn
  obtain ⟨l,hl⟩ : ∃ l, u l ≠ v l := by by_contra! h; exact hn (funext h)
  let w := fun j => (1/2 : ℝ)*u j + (1/2:ℝ)*v j
  have half : (1/2:ℝ) + 1/2 = 1 := by norm_num
  have strict (j) (h : u j ≠ v j) : Real.exp (w j) < (1/2:ℝ)*Real.exp (u j)+(1/2:ℝ)*Real.exp (v j) :=
    strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) h (by norm_num) (by norm_num) half
  have es := Finset.sum_lt_sum (s:=univ) (f:=fun j => Real.exp (w j))
    (g:=fun j => (1/2:ℝ)*Real.exp (u j)+(1/2:ℝ)*Real.exp (v j))
    (fun j _ => convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num) half)
    ⟨l,mem_univ _,strict l hl⟩
  have hmid (i : Fin n) : (1/2:ℝ)*utility V u i+(1/2:ℝ)*utility V v i ≤ utility V w i := by
    apply (Finset.le_inf'_iff _ _).2
    intro j _
    have h1 := Finset.inf'_le (fun j => u j-Real.log (V i j)) (mem_univ j)
    have h2 := Finset.inf'_le (fun j => v j-Real.log (V i j)) (mem_univ j)
    unfold utility w; linarith
  have cs := Finset.sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (hmid i) (hb i).le)
  have ids (i) : b i*((1/2:ℝ)*utility V u i+1/2*utility V v i) =
      1/2*(b i*utility V u i)+1/2*(b i*utility V v i) := by ring
  simp only [ids,Finset.sum_add_distrib,←Finset.mul_sum] at cs es
  have H := hu w
  have H' := hv w
  unfold loss at H H'
  linarith

theorem static_response : H1 := by
  intro n m _ V vpos hn
  classical
  have unique (b : Vec n) (hb : Pos b) : ∃! y, Opt V b y := by
    obtain ⟨u,hu⟩ := min_loss hn V b hb
    let y := fun j => Real.exp (u j)
    have yp : Pos y := fun j => Real.exp_pos _
    have logy : (fun j => Real.log (y j))=u := by funext j; exact Real.log_exp _
    have hy : Opt V b y := by
      refine ⟨yp, fun v hv => ?_⟩
      rw [translate_loss V vpos b y yp,translate_loss V vpos b v hv,logy]
      exact hu _
    refine ⟨y,hy,?_⟩
    intro v hv
    let l := fun j => Real.log (v j)
    have hmin (w : Vec m) : loss V b l ≤ loss V b w := by
      have h := hv.2 (fun j => Real.exp (w j)) (fun j => Real.exp_pos _)
      rw [translate_loss V vpos b v hv.1,translate_loss V vpos b _ (fun j => Real.exp_pos _)] at h
      simpa only [Real.log_exp] using h
    have eq := unique_loss V b hb l u hmin hu
    funext j
    calc
      v j = Real.exp (l j) := (Real.exp_log (hv.1 j)).symm
      _ = y j := congrArg Real.exp (congrFun eq j)
  let P := fun b : Vec n => if h : Pos b then (unique b h).exists.choose else 0
  refine ⟨P, fun b hb y => ?_⟩
  have hOpt : Opt V b (P b) := by simpa [P,hb] using (unique b hb).exists.choose_spec
  exact ⟨fun hy => (unique b hb).unique hy hOpt, fun hh => hh ▸ hOpt⟩

end MarketConvergence

open MarketConvergence in
theorem OMA.solution : type_of% @OMA.S_mo_366817.main :=
  ⟨positive static_response total_budget,two_cycle⟩
