import OMAStatements.S_mo_161863

/-!
A ladder at a countable limit ordinal is an increasing cofinal
sequence below that ordinal. Put an ℓ² charge on the ladder limits
of bounded functions. The kernel of the limit map is uncomplemented
by a pressing-down argument. In a free ultrapower we can trim all
hyperladders consistently so that distinct ones are disjoint. Only
finitely many coefficients at any fixed scale then need attention.
-/

noncomputable section

open OMA.S_mo_161863 Filter Topology Set Order
open scoped ENNReal Classical Ordinal Cardinal

namespace OMA.Ladder

abbrev O := Ordinal.{0}

def w : O := Ordinal.omega 1

theorem sc {a : O} (ha : a < w) : succ a < w :=
  (Cardinal.isSuccLimit_omega 1).succ_lt ha

theorem small {a : O} (ha : a < w) : (Iic a).Countable := by
  have e := Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp (sc ha))
  have h : (Iio (succ a)).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal]
    simpa using Cardinal.lift_le.{1}.mpr e
  exact h.mono (show Iic a ⊆ Iio (succ a) from fun x h' => (show x ≤ a from h').trans_lt (lt_succ a))

abbrev A := {a : O // a < w ∧ ∃ f : ℕ → O, StrictMono f ∧ (⨆ n, f n) = a}

def ladder (a : A) := a.property.2.choose

theorem inc (a : A) : StrictMono (ladder a) := a.property.2.choose_spec.1

theorem bound (a : A) : (⨆ n, ladder a n) = a.val := a.property.2.choose_spec.2

theorem below (a : A) (n : ℕ) : ladder a n < a.val := by
  exact ((inc a (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup (ladder a) (n+1))).trans_eq (bound a)

theorem past {o : O} {a : A} (h : o < a.val) : ∀ᶠ n in atTop, o < ladder a n := by
  rw [← bound, Ordinal.lt_iSup_iff] at h
  obtain ⟨n, hn⟩ := h
  exact (eventually_ge_atTop n).mono fun _ hm => hn.trans_le ((inc a).monotone hm)

theorem club (g : O → Set A) (hg : ∀ o, (g o).Countable) :
    ∃ a : A, ∀ o < a.val, a ∉ g o := by
  let B := Iio w
  have step (b : B) : ∃ c : B, b < c ∧ ∀ o ≤ b.val, ∀ a ∈ g o, a.val ≤ c.val := by
    let s := ⋃ o ∈ Iic b.val, g o
    have hs : s.Countable := (small b.property).biUnion (fun o _ => hg o)
    have : Countable s := hs
    let z : O := ⨆ i : s, i.val.val
    have hz : z < w := Ordinal.iSup_lt_omega_one (fun i : s => i.val.property.1)
    refine ⟨⟨max (succ b.val) z, max_lt (sc b.property) hz⟩,
      (lt_succ b.val).trans_le (le_max_left _ _), ?_⟩
    intro o ho a ha
    let i : s := ⟨a, mem_biUnion ho ha⟩
    exact (Ordinal.le_iSup (fun i : s => i.val.val) i).trans (le_max_right _ _)
  choose next hnext hn using step
  let f : ℕ → B := Nat.rec ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
    (fun _ b => next b)
  let r (n : ℕ) := (f n).val
  have hr : StrictMono r := strictMono_nat_of_lt_succ fun n => hnext (f n)
  let a : A := ⟨⨆ n, r n, Ordinal.iSup_lt_omega_one (fun n => (f n).property), r, hr, rfl⟩
  refine ⟨a, ?_⟩
  intro o ho ha
  obtain ⟨n, hn'⟩ := Ordinal.lt_iSup_iff.mp (show o < ⨆ n, r n from ho)
  have hh : a.val ≤ r (n+1) := hn (f n) o hn'.le a ha
  exact (not_lt_of_ge hh) ((hr (Nat.lt_succ_self (n+1))).trans_le (Ordinal.le_iSup r (n+2)))

def tail (a : A) (k : ℕ) : Set O := {o | ∃ m ≥ k, ladder a m = o}

theorem tail_lt {a : A} {k : ℕ} {o : O} (h : o ∈ tail a k) : o < a.val := by
  obtain ⟨m, _, rfl⟩ := h
  exact below a m

theorem tail_mono {a : A} {j k : ℕ} (h : j ≤ k) : tail a k ⊆ tail a j := by
  rintro o ⟨m,hm,e⟩
  exact ⟨m,h.trans hm,e⟩

theorem avoid_one (a : A) (o : O) : ∀ᶠ n in atTop, ladder a n ≠ o := by
  by_cases h : o < a.val
  · exact (past h).mono fun _ h' => h'.ne'
  exact Eventually.of_forall fun n => (below a n).trans_le (not_lt.mp h) |>.ne

theorem avoid {a b : A} (h : a ≠ b) : ∀ᶠ n in atTop, ladder a n ∉ tail b 0 := by
  rcases lt_or_gt_of_ne h with hab | hba
  · obtain ⟨m, hm⟩ := eventually_atTop.1 (past (show a.val < b.val from hab))
    have hh : ∀ᶠ n in atTop, ∀ i ∈ Finset.range m, ladder a n ≠ ladder b i :=
      (Finset.eventually_all _).mpr (fun i _ => avoid_one _ _)
    filter_upwards [hh] with n hn
    rintro ⟨i, _, hi⟩
    rcases lt_or_ge i m with him|him
    · exact hn i (Finset.mem_range.mpr him) hi.symm
    exact (below a n).not_ge (hi ▸ (hm i him).le)
  filter_upwards [past (show b.val < a.val from hba)] with n hn
  exact fun h' => hn.not_ge (tail_lt h').le

theorem separate {s : Set A} (hs : s.Countable) :
    ∃ d : A → ℕ, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (tail a (d a)) (tail b (d b)) := by
  have : Countable s := hs
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat s
  have h (a : s) : ∃ k, ∀ b : s, r b < r a → Disjoint (tail a.val k) (tail b.val 0) := by
    have hf : {b : s | r b < r a}.Finite :=
      (finite_lt_nat (r a)).preimage hr.injOn
    have e : ∀ᶠ n in atTop, ∀ b ∈ {b : s | r b < r a}, ladder a.val n ∉ tail b.val 0 :=
      hf.eventually_all.mpr fun b hb => avoid (fun he =>
        (show r b < r a from hb).ne (congrArg r (Subtype.ext he.symm)))
    obtain ⟨k,hk⟩ := eventually_atTop.1 e
    refine ⟨k, ?_⟩
    intro b hb
    apply Set.disjoint_left.mpr
    rintro _ ⟨n,hn,rfl⟩
    exact hk n hn b hb
  choose g hg using h
  refine ⟨fun a => if h : a ∈ s then g ⟨a,h⟩ else 0, ?_⟩
  intro a ha b hb hab
  dsimp only
  rw [dif_pos ha, dif_pos hb]
  let u : s := ⟨a,ha⟩
  let v : s := ⟨b,hb⟩
  rcases lt_or_gt_of_ne (hr.ne (show u ≠ v from fun e => hab (congrArg Subtype.val e))) with l|l
  · exact (hg v u l).symm.mono_left (tail_mono (Nat.zero_le _))
  exact (hg u v l).mono_right (tail_mono (Nat.zero_le _))

abbrev Level := Iio w

theorem choose_cut (l : Level) :
    ∃ d : ℕ → A → ℕ,
      (∀ n a b, a.val ≤ l.val → b.val ≤ l.val → a ≠ b →
        Disjoint (tail a (d n a)) (tail b (d n b))) ∧
      (∀ o < l.val, ∀ᶠ n in atTop, ∀ a : A, o < a.val → o < ladder a (d n a)) := by
  have hl := small l.property
  have ha : {a : A | a.val ≤ l.val}.Countable :=
    hl.preimage Subtype.val_injective
  obtain ⟨g,hg⟩ := separate ha
  have : Countable (Iic l.val) := hl
  obtain ⟨r,hr⟩ := Countable.exists_injective_nat (Iic l.val)
  have hx (n : ℕ) (a : A) : ∃ k ≥ g a, ∀ i : Iic l.val,
      r i < n → i.val < a.val → i.val < ladder a k := by
    have hf : {i : Iic l.val | r i < n}.Finite := (finite_lt_nat n).preimage hr.injOn
    have ev : ∀ᶠ k in atTop, ∀ i ∈ {i : Iic l.val | r i < n},
        i.val < a.val → i.val < ladder a k := by
      apply hf.eventually_all.mpr
      intro i _
      by_cases h : i.val < a.val
      · exact (past h).mono fun _ h' _ => h'
      exact Eventually.of_forall fun _ hi => (h hi).elim
    exact ((eventually_ge_atTop (g a)).and ev).exists
  choose d hd he using hx
  refine ⟨d, ?_, ?_⟩
  · intro n a b ha hb h
    exact (hg a ha b hb h).mono (tail_mono (hd n a)) (tail_mono (hd n b))
  intro o ho
  let x : Iic l.val := ⟨o,ho.le⟩
  filter_upwards [eventually_gt_atTop (r x)] with n hn a ha
  exact he n a x hn ha

def trim (l : Level) := (choose_cut l).choose

variable (U : Ultrafilter ℕ)
abbrev Filt := (U : Filter ℕ)

def bounds (x : ℕ → A) : Set O := {o | ∀ᶠ n in Filt U, (x n).val ≤ o}

theorem min_level (x : ℕ → A) : ∃ l : Level, IsLeast (bounds U x) l.val := by
  let z := ⨆ n, (x n).val
  have hz : z ∈ bounds U x := Eventually.of_forall fun n => Ordinal.le_iSup _ n
  have h : sInf (bounds U x) ∈ bounds U x := csInf_mem ⟨z,hz⟩
  have hl : IsLeast (bounds U x) (sInf (bounds U x)) :=
    ⟨h, fun _ h' => csInf_le (OrderBot.bddBelow _) h'⟩
  exact ⟨⟨_, (hl.2 hz).trans_lt (Ordinal.iSup_lt_omega_one (fun n => (x n).property.1))⟩, hl⟩

def level (x : ℕ → A) := (min_level U x).choose

theorem to_level (x : ℕ → A) : ∀ᶠ n in Filt U, (x n).val ≤ (level U x).val :=
  (min_level U x).choose_spec.1

theorem dominates {x : ℕ → A} {o : O} (h : o < (level U x).val) :
    ∀ᶠ n in Filt U, o < (x n).val := by
  by_contra he
  have hn : ∃ᶠ n in Filt U, ¬ o < (x n).val := not_eventually.mp he
  exact h.not_ge ((min_level U x).choose_spec.2
    (Ultrafilter.frequently_iff_eventually.mp hn |>.mono fun _ e => not_lt.mp e))

def box (x : ℕ → A) (n : ℕ) : Set O :=
  tail (x n) (trim (level U x) n (x n))

def Seen (x : ℕ → A) (b : ℕ → O) := ∀ᶠ n in Filt U, b n ∈ box U x n

theorem box_eq {x y : ℕ → A} (e : ∀ᶠ n in Filt U, x n = y n) :
    ∀ᶠ n in Filt U, box U x n = box U y n := by
  have h : level U x = level U y := by
    apply Subtype.ext
    apply le_antisymm
    · apply (min_level U x).choose_spec.2
      exact (e.and (to_level U y)).mono fun n hn => hn.1.symm ▸ hn.2
    apply (min_level U y).choose_spec.2
    exact (e.and (to_level U x)).mono fun n hn => hn.1 ▸ hn.2
  filter_upwards [e] with n hn
  rw [box, box, h, hn]

variable {U}
theorem higher (hu : Filt U ≤ atTop) {x y : ℕ → A} (e : level U x < level U y) :
    ∀ᶠ n in Filt U, Disjoint (box U x n) (box U y n) := by
  have h := (choose_cut (level U y)).choose_spec.2 (level U x).val e
  filter_upwards [to_level U x, dominates U (x := y) e, h.filter_mono hu] with n hn hn' hcut
  apply Set.disjoint_left.mpr
  intro o ho ho'
  obtain ⟨m, hm, rfl⟩ := ho'
  exact ((tail_lt ho).trans_le hn).not_ge ((hcut (y n) hn').le.trans ((inc (y n)).monotone hm))

theorem apart (hu : Filt U ≤ atTop) {x y : ℕ → A}
    (h : ∀ᶠ n in Filt U, x n ≠ y n) :
    ∀ᶠ n in Filt U, Disjoint (box U x n) (box U y n) := by
  rcases lt_trichotomy (level U x) (level U y) with l|e|l
  · exact higher hu l
  · filter_upwards [h, to_level U x, to_level U y] with n hn hx hy
    unfold box
    rw [e] at hx ⊢
    exact (choose_cut (level U y)).choose_spec.1 _ _ _ hx hy hn
  exact (higher hu l).mono fun _ hn => hn.symm

theorem dichotomy (U : Ultrafilter ℕ) (p : ℕ → Prop) :
    (∀ᶠ n in Filt U, p n) ∨ ∀ᶠ n in Filt U, ¬p n :=
  Ultrafilter.eventually_or.mp (Eventually.of_forall fun n => Classical.em (p n))

theorem seen_eq (hu : Filt U ≤ atTop) {x y : ℕ → A} {b : ℕ → O}
    (hx : Seen U x b) (hy : Seen U y b) : ∀ᶠ n in Filt U, x n = y n := by
  rcases dichotomy U (fun n => x n = y n) with h|h
  · exact h
  obtain ⟨n,hn,hb⟩ := ((apart hu (x := x) (y := y) h).and (Eventually.and hx hy)).exists
  exact (Set.disjoint_left.mp hn hb.1 hb.2).elim

/-! A finite list captures all large coefficients on a large set. -/

abbrev H := lp (fun _ : A => ℝ) 2
abbrev B := lp (fun _ : O => ℝ) ∞

theorem sq_le (v : H) (s : Finset A) :
    ∑ i ∈ s, |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
  simpa [Real.norm_eq_abs] using lp.sum_rpow_le_norm_rpow
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v s

theorem large_bound (v : H) {s : Finset (ℕ → A)} {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hi : InjOn (fun a => a n) (s : Set (ℕ → A)))
    (hb : ∀ a ∈ s, r < |v (a n)|) :
    s.card * r^2 ≤ ‖v‖^2 := by
  have e := sq_le v (s.image (fun a => a n))
  rw [Finset.sum_image hi] at e
  apply le_trans _ e
  calc
    _ = ∑ _i ∈ s, r^2 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i h => pow_le_pow_left₀ hr.le (hb i h).le _)

theorem pick {I : Type*} [Nonempty I] {P : ℕ → I → Prop}
    (h : ∀ᶠ n in Filt U, ∃ i, P n i) : ∃ f : ℕ → I, ∀ᶠ n in Filt U, P n (f n) := by
  refine ⟨fun n => if h : ∃ i, P n i then h.choose else Classical.arbitrary I, ?_⟩
  filter_upwards [h] with n hn
  rw [dif_pos hn]
  exact hn.choose_spec

abbrev Apart (U : Ultrafilter ℕ) (s : Finset (ℕ → A)) :=
  ∀ᶠ n in Filt U, InjOn (fun a => a n) (s : Set (ℕ → A))

def Covers (s : Finset (ℕ → A)) (v : H) (r : ℝ) (n : ℕ) :=
  ∀ i, r < |v i| → ∃ a ∈ s, a n = i

theorem pack (U : Ultrafilter ℕ) (v : ℕ → H) (C : ℝ) (hv : ∀ n, ‖v n‖ ≤ C)
    {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (ℕ → A), Apart U s ∧ ∀ᶠ n in Filt U, Covers s (v n) r n := by
  by_contra no
  have ne : Nonempty A := by
    obtain ⟨a,_⟩ := club (fun _ => ∅) (fun _ => countable_empty)
    exact ⟨a⟩
  have many (k : ℕ) : ∃ s : Finset (ℕ → A), s.card = k ∧ Apart U s ∧
      ∀ᶠ n in Filt U, ∀ a ∈ s, r < |v n (a n)| := by
    induction k with
    | zero => exact ⟨∅, rfl, Eventually.of_forall fun _ => by simp,
        Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim⟩
    | succ k ih =>
      obtain ⟨s, hcard, hs, hbig⟩ := ih
      have missing : ∀ᶠ n in Filt U, ∃ i, r < |v n i| ∧ ∀ a ∈ s, a n ≠ i := by
        rcases dichotomy U (fun n => Covers s (v n) r n) with h|h
        · exact (no ⟨s,hs,h⟩).elim
        filter_upwards [h] with n hn
        unfold Covers at hn
        push Not at hn
        exact hn
      obtain ⟨b,hb⟩ := pick (U := U) missing
      have hbs : b ∉ s := by
        intro h
        obtain ⟨n, _, hn⟩ := hb.exists
        exact hn b h rfl
      refine ⟨insert b s, by rw [Finset.card_insert_of_notMem hbs,hcard], ?_, ?_⟩
      · filter_upwards [hs,hb] with n hn hnew x hx y hy he
        change x n = y n at he
        rcases Finset.mem_insert.mp hx with rfl|hx' <;> rcases Finset.mem_insert.mp hy with rfl|hy'
        · rfl
        · exact (hnew.2 _ hy' he.symm).elim
        · exact (hnew.2 _ hx' he).elim
        · exact hn hx' hy' he
      filter_upwards [hbig,hb] with n hn hnew x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hnew.1
      exact hn _ hx
  obtain ⟨k,hk⟩ := exists_nat_gt (C^2 / r^2)
  obtain ⟨s,hcard,hi,hb⟩ := many k
  obtain ⟨n,hin,hbn⟩ := (hi.and hb).exists
  have h := (large_bound (v n) hr hin hbn).trans (pow_le_pow_left₀ (norm_nonneg _) (hv n) 2)
  rw [hcard] at h
  exact (not_lt_of_ge h) ((div_lt_iff₀ (by positivity : 0 < r^2)).mp hk)

/-! Banach space of bounded functions with square-summable ladder limits. -/

abbrev Ambient := B × H

def Space : Submodule ℝ Ambient where
  carrier := {x | ∀ a, Tendsto (fun m => x.1 (ladder a m)) atTop (𝓝 (x.2 a))}
  zero_mem' := fun _ => tendsto_const_nhds
  add_mem' := fun {x y} hx hy a => (hx a).add (hy a)
  smul_mem' := by
    intro c x hx a
    exact (tendsto_const_nhds (x := c)).smul (hx a)

abbrev E := ↥Space

theorem b_le (x : Ambient) (o : O) : |x.1 o| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _).trans (norm_fst_le x)

theorem h_le (x : Ambient) (a : A) : |x.2 a| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _).trans (norm_snd_le x)

theorem closed : IsClosed (Space : Set Ambient) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx a
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨y,hy,hyx⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  rw [dist_eq_norm] at hyx
  have h : Tendsto (fun m => y.1 (ladder a m)) atTop (𝓝 (y.2 a)) := hy a
  filter_upwards [Metric.tendsto_nhds.mp h (ε/3) (by positivity)] with m hm
  rw [Real.dist_eq] at hm ⊢
  have hi : |x.1 (ladder a m) - y.1 (ladder a m)| < ε/3 := (b_le (x-y) _).trans_lt hyx
  have hj : |x.2 a - y.2 a| < ε/3 := (h_le (x-y) _).trans_lt hyx
  rw [abs_lt] at hi hj hm ⊢
  constructor <;> linarith

instance complete : CompleteSpace E := closed.completeSpace_coe

def Kernel : Submodule ℝ E where
  carrier := {x | x.val.2 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    exact (congrArg₂ (· + ·) (show x.val.2 = 0 from hx) (show y.val.2 = 0 from hy)).trans
      (zero_add _)
  smul_mem' := by
    intro c x hx
    exact (congrArg (c • ·) (show x.val.2 = 0 from hx)).trans (smul_zero _)

theorem k_closed : IsClosed (Kernel : Set E) :=
  isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

def val (x : E) (o : O) : ℝ := x.val.1 o

def coef (x : E) : H := x.val.2

theorem lim (x : E) (a : A) :
    Tendsto (fun n => val x (ladder a n)) atTop (𝓝 (coef x a)) := x.property a

theorem norm_kernel {x : E} (h : x ∈ Kernel) : ‖x‖ = ‖x.val.1‖ := by
  change max ‖x.val.1‖ ‖x.val.2‖ = _
  rw [show x.val.2 = 0 from h, norm_zero, max_eq_left (norm_nonneg _)]

variable {I : Type*}

def mark (s : Finset I) (f : I → A) (d : I → ℕ) (v : H) (o : O) : ℝ :=
  if h : ∃ a ∈ s, o ∈ tail (f a) (d a) then v (f h.choose) else 0

def Nice (s : Finset I) (f : I → A) (d : I → ℕ) :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (tail (f a) (d a)) (tail (f b) (d b))

variable {s : Finset I} {f : I → A} {d : I → ℕ}

theorem mark_le (s : Finset I) (f : I → A) (d : I → ℕ) (v : H) (o : O) :
    |mark s f d v o| ≤ ‖v‖ := by
  unfold mark
  split
  · rw [← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm (by norm_num) _ _
  simp

theorem marked (h : Nice s f d) {a : I} (ha : a ∈ s) {o : O}
    (ho : o ∈ tail (f a) (d a)) (v : H) : mark s f d v o = v (f a) := by
  have e : ∃ i ∈ s, o ∈ tail (f i) (d i) := ⟨a,ha,ho⟩
  have eq : e.choose = a := by
    by_contra hn
    exact Set.disjoint_left.mp (h _ e.choose_spec.1 _ ha hn) e.choose_spec.2 ho
  unfold mark
  rw [dif_pos e, eq]

theorem trace (h : Nice s f d) (v : H) (a : A) :
    ∀ᶠ m in atTop, mark s f d v (ladder a m) =
      if ∃ i ∈ s, f i = a then v a else 0 := by
  split
  · next he =>
      obtain ⟨i, hi, rfl⟩ := he
      filter_upwards [eventually_ge_atTop (d i)] with m hm
      exact marked h hi ⟨m,hm,rfl⟩ v
  next he =>
    have e : ∀ᶠ m in atTop, ∀ i ∈ s, ladder a m ∉ tail (f i) 0 :=
      (Finset.eventually_all _).mpr fun i hi => avoid (fun eq => he ⟨i,hi,eq.symm⟩)
    filter_upwards [e] with m hm
    refine dif_neg ?_
    rintro ⟨i, hi, h'⟩
    exact hm i hi (tail_mono (Nat.zero_le _) h')

def bounded (g : O → ℝ) {C : ℝ} (hg : ∀ o, |g o| ≤ C) : B :=
  ⟨g, memℓp_infty ⟨C, by
    rintro _ ⟨o, rfl⟩
    exact (Real.norm_eq_abs _).le.trans (hg o)⟩⟩

theorem lift_finite (s : Finset A) (v : H) (hv : ∀ a ∉ s, v a = 0) :
    ∃ x : E, coef x = v ∧ ‖x‖ ≤ ‖v‖ := by
  obtain ⟨d, hd⟩ := separate s.finite_toSet.countable
  have h : Nice s id d := hd
  let g := bounded _ (mark_le s id d v)
  have hx : (g,v) ∈ Space := by
    intro a
    refine tendsto_const_nhds.congr' ?_
    change ∀ᶠ m in atTop, v a = mark s id d v (ladder a m)
    filter_upwards [trace h v a] with m hm
    rw [hm]
    by_cases e : a ∈ s
    · exact (if_pos (show ∃ i ∈ s, id i = a from ⟨a,e,rfl⟩)).symm
    simp [e, hv a e]
  refine ⟨⟨_,hx⟩, rfl, ?_⟩
  change max ‖g‖ ‖v‖ ≤ ‖v‖
  refine max_le (lp.norm_le_of_forall_le (norm_nonneg _) ?_) le_rfl
  intro o
  rw [Real.norm_eq_abs]
  exact mark_le _ _ _ _ _

def charges : E →ₗ[ℝ] H where
  toFun := coef
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def read (o : O) : E →ₗ[ℝ] ℝ where
  toFun x := val x o
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vec (a : A) : H := lp.single 2 a 1

theorem test (s : Finset A) :
    ∃ x : E, charges x = ∑ a ∈ s, vec a ∧ ‖x‖ ^ 2 ≤ (s.card : ℝ) := by
  let v := ∑ a ∈ s, vec a
  have e (a : A) : v a = if a ∈ s then 1 else 0 := by
    unfold v
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp [vec, Pi.single_apply]
  have h (a : A) (ha : a ∉ s) : v a = 0 := by simp [e,ha]
  obtain ⟨x,hx,hv⟩ := lift_finite s v h
  refine ⟨x, hx, (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_⟩
  have ht : ‖v‖^2 = ∑' a, |v a|^2 := by
    simpa [Real.norm_eq_abs] using lp.norm_rpow_eq_tsum
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  rw [ht, tsum_eq_sum (s := s) (fun a ha => by simp [h a ha])]
  apply le_of_eq
  calc
    _ = ∑ _a ∈ s, (1:ℝ) := Finset.sum_congr rfl fun a ha => by simp [e,ha]
    _ = _ := by simp

theorem no_split : ¬ ∃ P : E →L[ℝ] E, Projects (· ∈ Kernel) P := by
  rintro ⟨P, hp, hid⟩
  let R := ContinuousLinearMap.id ℝ E - P
  have charge (x : E) : charges (R x) = charges x := by
    change charges (x - P x) = _
    rw [map_sub, show charges (P x) = 0 from hp x, sub_zero]
  have factor {x y : E} (h : charges x = charges y) : R x = R y := by
    have hz : R (x-y) = 0 := sub_eq_zero.mpr (hid _ (show x-y ∈ Kernel from
      show charges (x-y) = 0 by rw [map_sub,h,sub_self])).symm
    exact sub_eq_zero.mp ((map_sub R x y).symm.trans hz)
  have choose_one (a : A) : ∃ x, charges x = vec a := by
    obtain ⟨x,hx,_⟩ := test {a}
    exact ⟨x, by simpa using hx⟩
  choose w hw using choose_one
  let g (o : O) := {a : A | (1:ℝ)/2 < read o (R (w a))}
  have hf (o : O) : (g o).Finite := by
    by_contra hi
    obtain ⟨n,hn⟩ := exists_nat_gt (4 * ‖R‖^2)
    obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq (show (g o).Infinite from hi) n
    obtain ⟨x,hx,hb⟩ := test s
    have e : R x = R (∑ a ∈ s, w a) := factor (by rw [hx,map_sum]; simp_rw [hw])
    have h : (n : ℝ)/2 ≤ ‖R‖ * ‖x‖ := calc
      _ = ∑ _a ∈ s, (1:ℝ)/2 := by simp [hcard]; ring
      _ ≤ ∑ a ∈ s, read o (R (w a)) := Finset.sum_le_sum fun a ha =>
        le_of_lt (show (1:ℝ)/2 < _ from hs ha)
      _ = read o (R x) := by rw [e, map_sum, map_sum]
      _ ≤ ‖R x‖ := (le_abs_self _).trans (b_le (R x).val o)
      _ ≤ _ := R.le_opNorm x
    rw [hcard] at hb
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n / 2) h 2
    rw [mul_pow] at hh
    have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg ‖R‖), mul_lt_mul_of_pos_right hn hn']
  obtain ⟨a,ha⟩ := club g fun o => (hf o).countable
  have h : coef (R (w a)) a = 1 := by
    change charges (R (w a)) a = 1
    rw [charge,hw,vec,lp.single_apply_self]
  have hl := lim (R (w a)) a
  rw [h] at hl
  obtain ⟨m,hm⟩ := (hl.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).exists
  exact ha _ (below a m) hm

/-! Removing the large coefficients at a single ordinary index. -/

theorem erase (h : Nice s f d) (x : E) {r : ℝ} (hr : 0 < r)
    (cover : ∀ a, r < |coef x a| → ∃ i ∈ s, f i = a) :
    ∃ y : E, y ∈ Kernel ∧ ‖y‖ ≤ 2 * ‖x‖ ∧
      ∀ o, |val y o - (val x o - mark s f d (coef x) o)| ≤ 2*r := by
  let z (o : O) := val x o - mark s f d (coef x) o
  let g (o : O) := if |z o| < 2*r then (0:ℝ) else z o
  have hg (o : O) : |g o| ≤ 2 * ‖x‖ := by
    unfold g
    split
    · rw [abs_zero]
      positivity
    apply (abs_sub _ _).trans
    have ha : |val x o| ≤ ‖x‖ := b_le x.val _
    have hb : ‖coef x‖ ≤ ‖x‖ := norm_snd_le x.val
    linarith [(mark_le s f d (coef x) o).trans hb]
  have hy : (bounded g hg, (0:H)) ∈ Space := by
    intro a
    have e : ∀ᶠ m in atTop, |z (ladder a m)| < 2*r := by
      filter_upwards [trace h (coef x) a, Metric.tendsto_nhds.mp (lim x a) r hr] with m hm hm'
      rw [Real.dist_eq] at hm'
      unfold z
      rw [hm]
      split
      · linarith
      next hn =>
        have ht : |coef x a| ≤ r := le_of_not_gt fun h' => hn (cover a h')
        rw [sub_zero]
        rw [abs_lt] at hm' ⊢
        rw [abs_le] at ht
        constructor <;> linarith
    change Tendsto (fun m => g (ladder a m)) atTop (𝓝 0)
    exact tendsto_const_nhds.congr' (e.mono fun _ h' => (if_pos h').symm)
  let y : E := ⟨_,hy⟩
  have hk : y ∈ Kernel := rfl
  refine ⟨y, hk, ?_, ?_⟩
  · rw [norm_kernel hk]
    exact lp.norm_le_of_forall_le (by positivity) fun o => (Real.norm_eq_abs _).le.trans (hg o)
  intro o
  change |g o - z o| ≤ _
  unfold g
  split
  · next ht => simpa using ht.le
  simp [hr.le]

def index (n : ℕ) (a : ℕ → A) := a n

def offset (U : Ultrafilter ℕ) (n : ℕ) (a : ℕ → A) := trim (level U a) n (a n)

def takeAt (U : Ultrafilter ℕ) (b : ℕ → O) (n : ℕ) (v : H) : ℝ :=
  if h : ∃ a, Seen U a b then v (h.choose n) else 0

theorem nice_ev (hu : Filt U ≤ atTop) {s : Finset (ℕ → A)} (hi : Apart U s) :
    ∀ᶠ n in Filt U, Nice s (index n) (offset U n) := by
  unfold Nice
  refine (Finset.eventually_all _).mpr fun a ha => ?_
  refine (Finset.eventually_all _).mpr fun b hb => ?_
  by_cases h : a = b
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  have hx : ∀ᶠ n in Filt U, a n ≠ b n :=
    hi.mono fun _ hn he => h (hn ha hb he)
  exact (apart hu hx).mono fun _ he _ => he

theorem mark_approximates (hu : Filt U ≤ atTop) (b : ℕ → O) {s : Finset (ℕ → A)}
    {r : ℝ} (hr : 0 < r) (v : ℕ → H)
    (hnice : ∀ᶠ n in Filt U, Nice s (index n) (offset U n))
    (hc : ∀ᶠ n in Filt U, Covers s (v n) r n) :
    ∀ᶠ n in Filt U, |mark s (index n) (offset U n) (v n) (b n) - takeAt U b n (v n)| ≤ r := by
  by_cases hit : ∃ a ∈ s, Seen U a b
  · obtain ⟨a, ha, h⟩ := hit
    have ha' : ∃ a, Seen U a b := ⟨a,h⟩
    have he := seen_eq hu h ha'.choose_spec
    filter_upwards [hnice,h,he] with n hn hm he'
    rw [marked hn ha hm, takeAt, dif_pos ha', index, he', sub_self, abs_zero]
    exact hr.le
  have miss : ∀ᶠ n in Filt U, ∀ a ∈ s, b n ∉ box U a n := by
    refine (Finset.eventually_all _).mpr fun a ha => ?_
    exact (dichotomy U (fun n => b n ∈ box U a n)).resolve_left fun h => hit ⟨a,ha,h⟩
  have small : ∀ᶠ n in Filt U, |takeAt U b n (v n)| ≤ r := by
    by_cases any : ∃ x, Seen U x b
    · let x := any.choose
      have hx : Seen U x b := any.choose_spec
      have un : ∀ᶠ n in Filt U, ∀ a ∈ s, a n ≠ x n := by
        refine (Finset.eventually_all _).mpr fun a ha => ?_
        rcases dichotomy U (fun n => a n = x n) with eq|neq
        · apply False.elim
          apply hit
          refine ⟨a,ha,?_⟩
          exact ((box_eq U eq).and hx).mono fun n he => he.1.symm ▸ he.2
        exact neq
      filter_upwards [un, hc] with n hn hcov
      rw [takeAt, dif_pos any]
      apply le_of_not_gt
      intro h
      obtain ⟨a, ha, he⟩ := hcov _ h
      exact hn a ha he
    filter_upwards with n
    rw [takeAt, dif_neg any, abs_zero]
    exact hr.le
  filter_upwards [small, miss] with n h hn
  have no : ¬ ∃ a ∈ s, b n ∈ tail (index n a) (offset U n a) := by
    rintro ⟨a, ha, he⟩
    exact hn a ha he
  rw [mark, dif_neg no, zero_sub, abs_neg]
  exact h

def target (U : Ultrafilter ℕ) (x : Seq E) (b : ℕ → O) (n : ℕ) :=
  val (x n) (b n) - takeAt U b n (coef (x n))

def InK (y : Seq E) : Prop := ∀ n, y n ∈ Kernel

def Approx (U : Ultrafilter ℕ) (x y : Seq E) (r : ℝ) : Prop :=
  ∀ b, ∀ᶠ n in Filt U, |val (y n) (b n) - target U x b n| ≤ r

theorem getApprox (hu : Filt U ≤ atTop) (x : Seq E) {r : ℝ} (hr : 0 < r) :
    ∃ y : Seq E, InK y ∧ ‖y‖ ≤ 2 * ‖x‖ ∧ Approx U x y (3*r) := by
  let v (n : ℕ) := coef (x n)
  have hv (n) : ‖v n‖ ≤ ‖x‖ :=
    (norm_snd_le (x n).val).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x n)
  obtain ⟨s, hi, hc⟩ := pack U v _ hv hr
  have hn := nice_ev hu hi
  have aux (n : ℕ) : ∃ z : E, z ∈ Kernel ∧ ‖z‖ ≤ 2 * ‖x‖ ∧
      (Nice s (index n) (offset U n) → Covers s (v n) r n →
       ∀ o, |val z o - (val (x n) o - mark s (index n) (offset U n) (v n) o)| ≤ 2*r) := by
    by_cases h : Nice s (index n) (offset U n) ∧ Covers s (v n) r n
    · obtain ⟨z, hz, hb, h'⟩ := erase h.1 (x n) hr h.2
      exact ⟨z,hz,hb.trans (mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm ENNReal.top_ne_zero x n) (by norm_num)),fun _ _ => h'⟩
    exact ⟨0, Kernel.zero_mem, by simp, fun a c => (h ⟨a,c⟩).elim⟩
  choose g hg hb he using aux
  let y : Seq E := ⟨g, memℓp_infty ⟨_, by rintro _ ⟨n,rfl⟩; exact hb n⟩⟩
  refine ⟨y, hg, lp.norm_le_of_forall_le (by positivity) hb, ?_⟩
  intro b
  filter_upwards [hc,hn,mark_approximates hu b hr v hn hc] with n hcov hnice hm
  have h := he n hnice hcov (b n)
  change |val (g n) (b n) - (val (x n) (b n) - takeAt U b n (v n))| ≤ 3*r
  rw [abs_le] at h hm ⊢
  constructor <;> linarith

/-- A bound tested on every hyperindex is uniform on a large set. -/
theorem uniform {P : ℕ → O → Prop}
    (h : ∀ b : ℕ → O, ∀ᶠ n in Filt U, P n (b n)) :
    ∀ᶠ n in Filt U, ∀ o, P n o := by
  rcases dichotomy U (fun n => ∀ o, P n o) with e|e
  · exact e
  obtain ⟨b,hb⟩ := pick (U := U) (P := fun n o => ¬P n o)
    (e.mono fun _ he => not_forall.mp he)
  obtain ⟨_,hn,he⟩ := (hb.and (h b)).exists
  exact (hn he).elim

def Matches (U : Ultrafilter ℕ) (x y : Seq E) :=
  ∀ b : ℕ → O, Tendsto (fun n => val (y n) (b n) - target U x b n) (Filt U) (𝓝 0)

/-- Diagonalization uses only countable incompleteness. The comparison
between approximants is first made uniform in the coordinate. -/
theorem realize (hu : Filt U ≤ atTop) (x : Seq E) :
    ∃ y : Seq E, InK y ∧ ‖y‖ ≤ 2 * ‖x‖ ∧ Matches U x y := by
  let r (j : ℕ) := (1:ℝ)/(j+1)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  choose g hg hb ha using fun j => getApprox hu x (hr j)
  let good (k n : ℕ) := ∀ j ∈ Finset.range (k+1), ∀ o,
    |val (g k n) o - val (g j n) o| ≤ 6*r j
  have eg (k : ℕ) : ∀ᶠ n in Filt U, good k n := by
    refine (Finset.eventually_all _).mpr fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have e : r k ≤ r j := by unfold r; gcongr
    apply uniform
    intro b
    filter_upwards [ha j b,ha k b] with n hn hm
    rw [abs_le] at hn hm ⊢
    constructor <;> linarith
  let m (n : ℕ) := Nat.findGreatest (fun k => good k n) n
  let y : Seq E := ⟨fun n => g (m n) n, memℓp_infty ⟨2 * ‖x‖, by
    rintro _ ⟨n, rfl⟩
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (g (m n)) n).trans (hb _)⟩⟩
  refine ⟨y, (fun n => hg _ _), ?_, ?_⟩
  · exact lp.norm_le_of_forall_le (by positivity) fun n =>
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (g (m n)) n).trans (hb _)
  intro b
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < ε/9 by positivity)
  change r j < ε/9 at hj
  filter_upwards [eg j,ha j b,(eventually_ge_atTop j).filter_mono hu] with n hn hm hnj
  have h₁ : good (m n) n := Nat.findGreatest_spec (P := fun k => good k n) hnj hn
  have h₂ : j ≤ m n := Nat.le_findGreatest (P := fun k => good k n) hnj hn
  have h₃ := h₁ j (Finset.mem_range.mpr (Nat.lt_succ_of_le h₂)) (b n)
  rw [Real.dist_eq, sub_zero]
  change |val (g (m n) n) (b n) - target U x b n| < _
  rw [abs_le] at h₃ hm
  rw [abs_lt]
  constructor <;> linarith

def cls (U : Ultrafilter ℕ) (x : Seq E) : Ultra E U := Submodule.Quotient.mk x

theorem consistent {x y z : Seq E} (hy : InK y) (hz : InK z)
    (e : Matches U x y) (e' : Matches U x z) : cls U y = cls U z := by
  apply (Submodule.Quotient.eq _).mpr
  change Tendsto (fun n => y n - z n) (Filt U) (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε he
  have h : ∀ᶠ n in Filt U, ∀ o, |val (y n) o - val (z n) o| < ε/2 := by
    apply uniform
    intro b
    have h' := (e b).sub (e' b)
    simp only [sub_zero, sub_sub_sub_cancel_right] at h'
    simpa only [Real.dist_eq,sub_zero] using
      Metric.tendsto_nhds.mp h' (ε/2) (by positivity)
  filter_upwards [h] with n hn
  rw [dist_zero_right, norm_kernel (Kernel.sub_mem (hy n) (hz n))]
  apply lt_of_le_of_lt _ (half_lt_self he)
  refine lp.norm_le_of_forall_le (by positivity) ?_
  intro o
  rw [Real.norm_eq_abs]
  exact (hn o).le

theorem matches_add {x y z w : Seq E} (hx : Matches U x y) (hz : Matches U z w) :
    Matches U (x+z) (y+w) := by
  intro b
  have h := (hx b).add (hz b)
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have e : takeAt U b n (coef ((x+z) n)) =
      takeAt U b n (coef (x n)) + takeAt U b n (coef (z n)) := by
    unfold takeAt
    split
    · rfl
    exact (add_zero 0).symm
  have ha (p q : Seq E) : val ((p+q) n) (b n) = val (p n) (b n) + val (q n) (b n) := rfl
  simp only [target,e,ha]
  ring

theorem matches_smul {x y : Seq E} (hx : Matches U x y) (c : ℝ) :
    Matches U (c • x) (c • y) := by
  intro b
  have h := (tendsto_const_nhds (x := c)).mul (hx b)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have e : takeAt U b n (coef ((c • x) n)) = c * takeAt U b n (coef (x n)) := by
    unfold takeAt
    split
    · rfl
    exact (mul_zero _).symm
  have ha (p : Seq E) : val ((c • p) n) (b n) = c * val (p n) (b n) := rfl
  simp only [target,e,ha]
  ring

theorem matches_self {x : Seq E} (hx : InK x) : Matches U x x := by
  intro b
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  have e : takeAt U b n (coef (x n)) = 0 := by
    rw [show coef (x n) = 0 from hx n]
    unfold takeAt
    split <;> rfl
  simp only [target,e,sub_zero,sub_self]

theorem matches_null {x : Seq E} (hx : x ∈ nullSeq E U) : Matches U x 0 := by
  intro b
  change Tendsto (fun n => x n) (Filt U) (𝓝 0) at hx
  rw [Metric.tendsto_nhds] at hx ⊢
  intro ε he
  filter_upwards [hx (ε/2) (by positivity)] with n hn
  rw [dist_zero_right] at hn ⊢
  have ht : |takeAt U b n (coef (x n))| ≤ ‖x n‖ := by
    unfold takeAt
    split
    · exact h_le (x n).val _
    rw [abs_zero]
    exact norm_nonneg _
  have e : |val (x n) (b n)| ≤ ‖x n‖ := b_le (x n).val _
  rw [Real.norm_eq_abs, show val ((0:Seq E) n) (b n) = 0 from rfl, zero_sub, abs_neg, target]
  exact lt_of_le_of_lt (abs_sub _ _) (by linarith)

theorem projection (hu : Filt U ≤ atTop) :
    ∃ P : Ultra E U →L[ℝ] Ultra E U, Projects (Copy Kernel U) P ∧ ‖P‖ ≤ 2 := by
  choose p hk hb hp using realize hu
  let g : Seq E →ₗ[ℝ] Ultra E U := {
    toFun := fun x => cls U (p x)
    map_add' := by
      intro x y
      exact consistent (hk _) (show InK (p x + p y) from fun n =>
        Kernel.add_mem (hk x n) (hk y n)) (hp _) (matches_add (hp x) (hp y))
    map_smul' := by
      intro c x
      exact consistent (hk _) (show InK (c • p x) from fun n =>
        Kernel.smul_mem c (hk x n)) (hp _) (matches_smul (hp x) c) }
  have hker : nullSeq E U ≤ LinearMap.ker g := by
    intro x hx
    exact consistent (hk x) (show InK 0 from fun _ => Kernel.zero_mem)
      (hp x) (matches_null hx)
  let L : Ultra E U →ₗ[ℝ] Ultra E U := (nullSeq E U).liftQ g hker
  have beta (x : Seq E) : L (cls U x) = cls U (p x) := rfl
  have hL (z : Ultra E U) : ‖L z‖ ≤ 2 * ‖z‖ := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨x,hx,hx'⟩ := Submodule.Quotient.norm_mk_lt z (show 0 < ε/2 by positivity)
    have e : L z = cls U (p x) := hx ▸ beta x
    rw [e]
    exact (Submodule.Quotient.norm_mk_le (nullSeq E U) _).trans ((hb x).trans (by linarith))
  refine ⟨L.mkContinuous 2 hL, ⟨?_, ?_⟩, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hL⟩
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (nullSeq E U) z
    exact ⟨p x, hk x, (beta x).symm⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (beta x).trans (consistent (hk x) hx (hp x) (matches_self hx))

end OMA.Ladder

open OMA.Ladder

theorem OMA.solution : type_of% @OMA.S_mo_161863.main := by
  exact ⟨E, inferInstance, inferInstance, complete, Kernel, k_closed, no_split, fun _ h =>
    projection h⟩

end
