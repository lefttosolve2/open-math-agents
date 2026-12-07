import OMAStatements.S_oeis_a165565
import Mathlib

namespace OMA.S_oeis_a165565

lemma sle d n : seq d n ≤ n := (bounded d n).2
lemma sinit d n (h : n < d + 1) : seq d n = 0 := by unfold seq; rw [bounded, dif_pos h]
lemma sstep d n (h : d + 1 ≤ n) : seq d n = n - seq d (seq d (seq d (n - (d + 1)))) := by
  change (bounded d n).1 = _; rw [bounded, dif_neg (by omega)]; rfl
lemma f0 : F 0 = 0 := sinit 0 0 (by decide)
lemma fst n : F (n + 1) = n + 1 - F (F (F n)) := by simpa [F] using sstep 0 (n + 1) (by omega)
lemma fle n : F n ≤ n := sle _ _

lemma fsl n : F n ≤ F (n + 1) ∧ F (n + 1) ≤ F n + 1 := by
  have adj {f : ℕ → ℕ} {a b} (s : f a ≤ f (a + 1) ∧ f (a + 1) ≤ f a + 1) (l : a ≤ b) (u : b ≤ a + 1) : f a ≤ f b ∧ f b ≤ f a + 1 :=
    l.eq_or_lt.elim (fun e => e ▸ ⟨le_rfl, by omega⟩) fun _ => by
      obtain rfl : b = a + 1 := by omega
      exact s
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [fst, f0]
    | succ n =>
      obtain ⟨a, b⟩ := ih n (by omega)
      obtain ⟨c, d⟩ := adj (ih (F n) (Nat.lt_succ_of_le (fle _))) a b
      obtain ⟨e, g⟩ := adj (ih (F (F n)) (Nat.lt_succ_of_le ((fle _).trans (fle _)))) c d
      have := (fle _).trans ((fle _).trans (fle n)); have := (fle _).trans ((fle _).trans (fle (n + 1)))
      have := fst n; have := fst (n + 1); omega

lemma dbin q : delta q = 0 ∨ delta q = 1 := by
  cases q with | zero => exact .inl (by simp [delta]) | succ q => simp only [delta, Nat.add_sub_cancel]; have := fsl q; omega
lemma d0 : delta 0 = 0 := by simp [delta]
lemma dris q : delta q = 1 ↔ Rising F q := by have := dbin q; unfold delta Rising at *; omega

lemma drule q : delta (q + 1) + delta q * delta (F q) * delta (F (F q)) = 1 := by
  have dcmp {a b e} (v : e = 0 ∨ e = 1) (eq : a = b + e) : F a = F b + e * delta a := by
    rcases v with rfl | rfl
    · simp_all
    · subst a; have := fsl b; simp [delta]; omega
  cases q with
  | zero => simp [delta, fst, f0]
  | succ q =>
    let t := q + 1
    have a : F t = F q + delta t := by have := fsl q; simp [delta, t]; omega
    have b := dcmp (dbin t) a
    have c := dcmp (by rcases dbin t with h | h <;> simp [h, dbin]) b
    have h1 := fst q; have h2 := fst t
    have := (fle _).trans ((fle _).trans (fle q)); have := (fle _).trans ((fle _).trans (fle t))
    change delta (t + 1) + delta t * delta (F t) * delta (F (F t)) = 1
    rw [delta, Nat.add_sub_cancel]; change F t = t - F (F (F q)) at h1
    rcases dbin t with d | d <;> rcases dbin (F t) with e | e <;> rcases dbin (F (F t)) with g | g <;> simp [d, e, g] at c ⊢ <;> omega

lemma dilation d q r (hr : r < d + 1) : seq d ((d + 1) * q + r) = (d + 1) * F q + r * delta q := by
  let sc k n := k * F (n / k) + (n % k) * delta (n / k)
  have sev {k q r} (hr : r < k) : sc k (k * q + r) = k * F q + r * delta q := by
    rw [show sc k (k * q + r) = k * F ((k * q + r) / k) + (k * q + r) % k * delta ((k * q + r) / k) from rfl,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have rlt {k r e} (hr : r < k) (v : e = 0 ∨ e = 1) : r * e < k := v.elim (fun h => by simp [h]; omega) fun h => by simpa [h] using hr
  have scst k n (hk : 0 < k) (hn : k ≤ n) : sc k n = n - sc k (sc k (sc k (n - k))) := by
    let q := (n - k) / k; let r := (n - k) % k
    have sp : k * q + r = n - k := Nat.div_add_mod _ _; have hr : r < k := Nat.mod_lt _ hk
    have eq : k * (q + 1) + r = n := by rw [Nat.mul_add, Nat.mul_one]; omega
    have tri : sc k (sc k (sc k (k * q + r))) = k * F (F (F q)) + r * (delta q * delta (F q) * delta (F (F q))) := by
      rw [sev hr, sev (rlt hr (dbin q)), sev (rlt (rlt hr (dbin q)) (dbin _))]; ac_rfl
    rw [← sp, ← eq, sev hr, tri]
    have eqf : F (q + 1) + F (F (F q)) = q + 1 := by have := (fle _).trans ((fle _).trans (fle q)); rw [fst]; omega
    have a := congrArg (k * ·) eqf; have b := congrArg (r * ·) (drule q); simp only [Nat.mul_add, Nat.mul_one] at a b ⊢; omega
  have allEq n : seq d n = sc (d + 1) n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases sm : n < d + 1
      · rw [sinit _ _ sm]; simp [sc, Nat.div_eq_of_lt sm, f0, d0]
      · have h0 : n - (d + 1) < n := by omega
        have h1 := (sle d _).trans_lt h0; have h2 := (sle d _).trans_lt h1
        rw [sstep d n (by omega), scst _ n (by omega) (by omega), ih _ h2, ih _ h1, ih _ h0]
  exact (allEq _).trans (sev hr)

open scoped Classical

section
variable (f : ℕ → ℕ) (zero : f 0 = 0) (step : ∀ n, f (n + 1) = n + 1 - f (f (f n))) (slow : ∀ n, f n ≤ f (n + 1) ∧ f (n + 1) ≤ f n + 1)

include zero step slow in
lemma up_val m : f (upper f m) = m ∧ f (upper f m + 1) = m + 1 := by
  have bF n : f n ≤ n := by induction n with | zero => omega | succ n ih => have := (slow n).2; omega
  have ex : ∃ t, m < f t := ⟨2 * m + 1 + 1, by have := bF (f (f (2 * m + 1))); have := bF (f (2 * m + 1)); have := (slow (2 * m + 1)).1; have := step (2 * m + 1); omega⟩
  let q := Nat.find ex
  have af : m < f q := Nat.find_spec ex
  have pos : 0 < q := by by_contra! hh; simp [show q = 0 by omega, zero] at af
  have bf : f (q - 1) ≤ m := Nat.le_of_not_gt (Nat.find_min ex (show q - 1 < q by omega))
  have one : q - 1 + 1 = q := by omega
  have d := (slow (q - 1)).2; rw [one] at d
  have old : f (q - 1) = m := by omega
  have newv : f q = m + 1 := by omega
  have it := step (q - 1); rw [one, old, newv] at it
  simpa [show upper f m = q - 1 by unfold upper; omega, one] using And.intro old newv

include zero step slow in
lemma lo_val {m} (hm : 0 < m) : f (lower f m) = m := by simpa only [lower, show m - 1 + 1 = m by omega] using (up_val f zero step slow (m - 1)).2

include zero step slow in
lemma lo_ris {m} (_ : 0 < m) : Rising f (lower f m) := by have := up_val f zero step slow (m - 1); simp only [Rising, lower, Nat.add_sub_cancel]; omega

include zero step slow in
lemma fib_iff {m q} (hm : 0 < m) : f q = m ↔ q = lower f m ∨ Branching f m ∧ q = lower f m + 1 := by
  have inc : upper f m = lower f m + if Branching f m then 1 else 0 := by
    have d := slow (m - 1); rw [show m - 1 + 1 = m by omega] at d; unfold lower upper
    by_cases yes : f (m - 1) < f m
    · have eq : f m - 1 = f (m - 1) := by omega
      have dd := slow (f (m - 1)); rw [show f (m - 1) + 1 = f m by omega] at dd
      by_cases h : Branching f m
      · rw [if_pos h]; have := h.2; rw [Rising, eq] at this; omega
      · rw [if_neg h]; have : ¬ f (f m - 1) < f (f m) := fun h' => h ⟨yes, h'⟩; rw [eq] at this; omega
    · rw [if_neg (fun h => yes h.1), show f (m - 1) = f m by omega]; omega
  have prev := up_val f zero step slow (m - 1); have ends := up_val f zero step slow m
  have low := lo_val f zero step slow hm; have mono : Monotone f := monotone_nat_of_le_succ fun n => (slow n).1
  refine ⟨fun eq => ?_, by
    rintro (rfl | ⟨h, rfl⟩)
    · exact low
    · simp only [if_pos h] at inc; exact inc ▸ ends.1⟩
  have a : lower f m ≤ q := by by_contra! hh; have := mono (show q ≤ upper f (m - 1) by unfold lower at hh; omega); omega
  have b : q ≤ upper f m := by by_contra! hh; have := mono (show upper f m + 1 ≤ q by omega); omega
  by_cases h : Branching f m <;> simp [h] at inc ⊢ <;> omega

include zero step slow in
lemma first_br {m} (hm : 0 < m) (h : Branching f m) : Branching f (lower f m) :=
  ⟨lo_ris f zero step slow hm, (lo_val f zero step slow hm).symm ▸ h.1⟩

include zero step slow in
lemma sec_ret {m} (hm : 0 < m) (h : Branching f m) :
    let y := lower f m + 1
    ¬ Branching f y ∧ ¬ Branching f (lower f y) ∧ Branching f (lower f (lower f y)) := by
  dsimp only; set y := lower f m + 1
  have py : 0 < y := Nat.zero_lt_succ _; have ply : 0 < lower f y := Nat.zero_lt_succ _
  have fl : ¬ Rising f y := by
    have v := (fib_iff f zero step slow (q := y) hm).2 (.inr ⟨h, rfl⟩)
    simp [Rising, y, v, lo_val f zero step slow hm]
  exact ⟨fun b => fl b.1, fun b => fl (by simpa only [lo_val f zero step slow py] using b.2),
    ⟨lo_ris f zero step slow ply, (lo_val f zero step slow ply).symm ▸ lo_ris f zero step slow py⟩⟩

include zero step in
lemma root_br : Branching f 1 := by
  have h1 : f 1 = 1 := by simpa [zero] using step 0
  simp [Branching, Rising, h1, zero]
end

lemma rlow {m} (hm : 0 < m) : delta (lower F m) = 1 := (dris _).2 (lo_ris F f0 fst fsl hm)
lemma fhigh {m} (hm : 0 < m) (br : Branching F m) : delta (lower F m + 1) = 0 := by
  have fl : ¬ Rising F (lower F m + 1) := by
    have v := (fib_iff F f0 fst fsl (q := lower F m + 1) hm).2 (.inr ⟨br, rfl⟩)
    simp [Rising, v, lo_val F f0 fst fsl hm]
  exact (dbin _).elim id fun e => (fl ((dris _).1 e)).elim
lemma rbd {k r} q (hr : r < k) : r * delta q < k := by rcases dbin q with h | h <;> simp [h] <;> omega
lemma bkeq {k x y u v : ℕ} (hu : u < k) (hv : v < k) : k * x + u = k * y + v ↔ x = y ∧ u = v :=
  ⟨fun h => by
    have e := congrArg (· / k) h
    simp [Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv] at e
    exact ⟨e, by rw [e] at h; omega⟩, fun ⟨hx, hu⟩ => by rw [hx, hu]⟩

lemma all_fib d m r i (hm : 0 < m) (hr : r < d + 1) :
    seq d i = (d + 1) * m + r ↔ i = (d + 1) * lower F m + r ∨ r = 0 ∧ Branching F m ∧ ∃ s < d + 1, i = (d + 1) * (lower F m + 1) + s := by
  let q := i / (d + 1); let s := i % (d + 1)
  have hs : s < d + 1 := Nat.mod_lt _ (by omega); have eq : (d + 1) * q + s = i := Nat.div_add_mod _ _
  have low := lo_val F f0 fst fsl hm; have rise := rlow hm; have fi := fib_iff F f0 fst fsl (q := q) hm
  constructor
  · intro h; rw [← eq, dilation _ _ _ hs] at h
    obtain ⟨qv, tv⟩ := (bkeq (rbd _ hs) hr).1 h
    rcases fi.1 qv with ql | ⟨br, ql⟩
    · rw [ql, rise, Nat.mul_one] at tv; exact .inl (by rw [← eq, ql, tv])
    · rw [ql, fhigh hm br, Nat.mul_zero] at tv; exact .inr ⟨tv.symm, br, s, hs, by rw [← eq, ql]⟩
  · rintro (e | ⟨rfl, br, s', hs', e⟩)
    · rw [e, dilation _ _ _ hr, low, rise, Nat.mul_one]
    · rw [e, dilation _ _ _ hs', (fib_iff F f0 fst fsl hm).2 (.inr ⟨br, rfl⟩), fhigh hm br, Nat.mul_zero]

lemma all_cr d m r j (hm : 0 < m) (rp : 0 < r) (hr : r < d + 1) :
    Crosses (seq d) ((d + 1) * lower F m + r) j ↔ Branching F m ∧ ∃ s < d + 1, j = (d + 1) * (lower F m + 1) + s := by
  have lex {k x y u v : ℕ} (hu : u < k) (hv : v < k) : k * x + u < k * y + v ↔ x < y ∨ x = y ∧ u < v := by
    have bf {a b r s : ℕ} (hr : r < k) (lt : a < b) : k * a + r < k * b + s := by
      have := Nat.mul_le_mul_left k (show a + 1 ≤ b by omega); rw [Nat.mul_add, Nat.mul_one] at this; omega
    rcases lt_trichotomy x y with h | rfl | h
    · exact ⟨fun _ => .inl h, fun _ => bf hu h⟩
    · simp
    · have := bf (s := u) hv h; omega
  let q := j / (d + 1); let s := j % (d + 1)
  have hs : s < d + 1 := Nat.mod_lt _ (by omega); have eq : (d + 1) * q + s = j := Nat.div_add_mod _ _
  have low := lo_val F f0 fst fsl hm; have rise := rlow hm; have mono : Monotone F := monotone_nat_of_le_succ fun n => (fsl n).1
  have fi := fib_iff F f0 fst fsl (q := q) hm; have slt := rbd q hs
  unfold Crosses
  rw [show seq d j = (d + 1) * F q + s * delta q by rw [← eq, dilation _ _ _ hs],
    show seq d ((d + 1) * lower F m + r) = (d + 1) * m + r by rw [dilation _ _ _ hr, low, rise, Nat.mul_one],
    ← eq, lex hr hs, lex hs hr, lex slt hr, lex hr slt]
  constructor
  · rintro (⟨lt | ⟨same, _⟩, rev⟩ | ⟨lt | ⟨same, _⟩, rev⟩)
    · have := mono lt.le; rw [low] at this
      rcases fi.1 (by omega) with _ | ⟨br, e⟩
      · omega
      · exact ⟨br, s, hs, e ▸ rfl⟩
    · rw [← same, low, rise, Nat.mul_one] at rev; omega
    · have := mono lt.le; rw [low] at this; rcases fi.1 (by omega) with _ | ⟨_, _⟩ <;> omega
    · rw [same, low, rise, Nat.mul_one] at rev; omega
  · rintro ⟨br, s', hs', same⟩; obtain ⟨qq, _⟩ := (bkeq hs hs').1 same
    rw [fi.2 (.inr ⟨br, qq⟩), qq, fhigh hm br, Nat.mul_zero]; omega

def iv (a k : ℕ) : Set ℕ := (a + ·) '' (Finset.range k : Set ℕ)
lemma mem_iv i a k : i ∈ iv a k ↔ ∃ s < k, i = a + s := by
  simp only [iv, Set.mem_image, Finset.mem_coe, Finset.mem_range]; exact ⟨fun ⟨s, h, e⟩ => ⟨s, h, e.symm⟩, fun ⟨s, h, e⟩ => ⟨s, h, e.symm⟩⟩
lemma iv_card a k : (iv a k).ncard = k := by
  rw [iv, Set.ncard_image_of_injective _ fun _ _ h => Nat.add_left_cancel h]; simp

lemma fib_card d m r (hm : 0 < m) (hr : r < d + 1) :
    {i | seq d i = (d + 1) * m + r}.ncard = if r = 0 ∧ Branching F m then d + 2 else 1 := by
  by_cases yes : r = 0 ∧ Branching F m
  · obtain ⟨rfl, br⟩ := yes
    have se : {i | seq d i = (d + 1) * m + 0} = insert ((d + 1) * lower F m) (iv ((d + 1) * (lower F m + 1)) (d + 1)) := by
      ext i; simpa [br, mem_iv] using all_fib d m 0 i hm hr
    have miss : (d + 1) * lower F m ∉ iv ((d + 1) * (lower F m + 1)) (d + 1) := fun hh => by
      obtain ⟨_, _, eq⟩ := (mem_iv _ _ _).1 hh; rw [Nat.mul_add, Nat.mul_one] at eq; omega
    rw [se, Set.ncard_insert_of_notMem miss ((Finset.range _).finite_toSet.image _), iv_card]; simp [br]
  · have se : {i | seq d i = (d + 1) * m + r} = {(d + 1) * lower F m + r} := by
      ext i; rw [Set.mem_ofPred_eq, all_fib d m r i hm hr, Set.mem_singleton_iff]; exact or_iff_left fun h => yes ⟨h.1, h.2.1⟩
    simp [se, yes]

lemma cr_card d m r (hm : 0 < m) (rp : 0 < r) (hr : r < d + 1) :
    {j | Crosses (seq d) ((d + 1) * lower F m + r) j}.ncard = if Branching F m then d + 1 else 0 := by
  by_cases br : Branching F m
  · rw [show {j | Crosses (seq d) ((d + 1) * lower F m + r) j} = iv ((d + 1) * (lower F m + 1)) (d + 1) by
      ext j; simpa [br, mem_iv] using all_cr d m r j hm rp hr]; simp [iv_card, br]
  · rw [show {j | Crosses (seq d) ((d + 1) * lower F m + r) j} = ∅ by
      ext j; simpa [br] using all_cr d m r j hm rp hr]; simp [br]

lemma fl_af d n (hn : d + 1 ≤ n) : d + 1 ≤ seq d n := by
  have := (sle d _).trans ((sle d _).trans (sle d (n - (d + 1)))); rw [sstep d n hn]; omega

lemma str_af d n (hn : 2 * (d + 1) ≤ n) : seq d n < n := by
  have := fl_af d _ (fl_af d _ (fl_af d _ (show d + 1 ≤ n - (d + 1) by omega))); rw [sstep d n (by omega)]; omega

lemma r_lo : lower F 1 = 1 := by simp [lower, upper, f0]

lemma diag_all d : Diagram d := by
  refine ⟨fun n => ⟨fun e => by by_contra! h; have := fl_af d n h; omega, sinit _ _⟩,
    fun v => ⟨fun ⟨i, e⟩ => e ▸ if h : i < d + 1 then .inl (sinit d i h) else .inr (fl_af _ _ (by omega)),
      fun h => h.elim (fun e => ⟨0, e ▸ sinit d 0 (by omega)⟩) fun hv =>
        let q := v / (d + 1); let r := v % (d + 1)
        ⟨(d + 1) * lower F q + r, (Nat.div_add_mod v (d + 1)) ▸ (all_fib d q r _ (Nat.div_pos hv (by omega)) (Nat.mod_lt _ (by omega))).2 (.inl rfl)⟩⟩,
    fun n lo hi => by rw [sstep d n lo, sinit d (n - (d + 1)) (by omega), sinit d 0 (by omega), sinit d 0 (by omega), Nat.sub_zero],
    str_af d, fun i hi => ?_, dilation d, all_fib d, fib_card d, all_cr d, cr_card d, fun i => ?_, fun s hs => ?_,
    ?_, root_br F f0 fst, fun _ => first_br F f0 fst fsl, fun _ => sec_ret F f0 fst fsl⟩
  · induction i using Nat.strong_induction_on with
    | h i ih =>
      have low := fl_af d i (by omega); have st := str_af d i hi
      have nex : seq d i = d + 1 ∨ 2 * (d + 1) ≤ seq d i := by
        by_contra! hh
        rcases (all_fib d 1 (seq d i - (d + 1)) i (by decide) (by omega)).1 (by omega) with he | ⟨_, _, _⟩
        · rw [r_lo, Nat.mul_one] at he; omega
        · omega
      rcases nex with b | m
      · exact ⟨1, by simpa using b⟩
      · obtain ⟨t, ht⟩ := ih _ st m; exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩
  · have f := all_fib d 1 0 i (by decide) (by omega); simp [root_br F f0 fst, r_lo, Nat.mul_two] at f
    exact ⟨fun ⟨e, _⟩ => by rcases f.1 e with _ | ⟨s, _, _⟩ <;> omega, fun ⟨_, _⟩ => ⟨f.2 (.inr ⟨i - 2 * (d + 1), by omega, by omega⟩), by omega⟩⟩
  · have f1 : F 1 = 1 := by simpa [f0] using fst 0
    have f2 : F 2 = 1 := by simpa [f1] using fst 1
    have f3 : F 3 = 2 := by simpa [f2, f1] using fst 2
    have f4 : F 4 = 3 := by simpa [f3, f2, f1] using fst 3
    rw [dilation d 2 s hs, dilation d 3 s hs, dilation d 4 s hs]; norm_num [delta, f1, f2, f3, f4]
  · have f1 : F 1 = 1 := by simpa [f0] using fst 0
    have f2 : F 2 = 1 := by simpa [f1] using fst 1
    simpa [lower, upper, f0, f1, f2] using sec_ret F f0 fst fsl (m := 1) (by decide) (root_br F f0 fst)

end OMA.S_oeis_a165565

theorem OMA.solution : type_of% @OMA.S_oeis_a165565.main := OMA.S_oeis_a165565.diag_all
