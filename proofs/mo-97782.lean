import OMAStatements.S_mo_97782

open MeasureTheory Finset Filter Set
open scoped BigOperators ENNReal Topology
namespace OMA.S_mo_97782

abbrev Word := List Direction
def pos (l : Word) : ℤ × ℤ := (l.map step).sum
def ret (L : ℕ) (l : Word) : Prop := (L : ℤ) ∣ (pos l).1 ∧ (L : ℤ) ∣ (pos l).2
def first (L : ℕ) (l : Word) : Prop := 0 < l.length ∧ ret L l ∧
  ∀ m, 0 < m → m < l.length → ¬ ret L (l.take m)
abbrev FW (L : ℕ) := {l : Word // first L l}
abbrev RW (L : ℕ) := {l : Word // ret L l}

def pre (ω : ℕ → Direction) (n : ℕ) : Word := List.ofFn fun i : Fin n => ω i.val
def cyl (l : Word) : Set (ℕ → Direction) := {ω | ∀ i : Fin l.length, ω i.val = l[i.val]}

@[simp] lemma pre_length (ω : ℕ → Direction) (n : ℕ) : (pre ω n).length = n := by simp [pre]
lemma pre_take (ω : ℕ → Direction) (m n : ℕ) (h : m ≤ n) : (pre ω n).take m = pre ω m := by
  apply List.ext_getElem
  · simpa using min_eq_left h
  · intro i hi hj
    simp [pre]
lemma pos_pre (ω : ℕ → Direction) (n : ℕ) : pos (pre ω n) = liftedPosition ω n := by
  rw [pos, pre, List.map_ofFn, List.sum_ofFn, liftedPosition]
  exact Fin.sum_univ_eq_sum_range (fun i => step (ω i)) n
lemma mem_cyl (ω : ℕ → Direction) (l : Word) : ω ∈ cyl l ↔ pre ω l.length = l := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simpa [pre] using h ⟨i, hi'⟩
  · intro h i
    have hh := List.getElem_of_eq h (i := i.val) (by simp)
    simpa [pre] using hh
lemma first_disjoint (L : ℕ) (l k : FW L) (h : l ≠ k) :
    Disjoint (cyl l.val) (cyl k.val) := by
  rw [Set.disjoint_left]
  intro ω hl hk
  rw [mem_cyl] at hl hk
  rcases lt_trichotomy l.val.length k.val.length with hlt | heq | hgt
  · apply k.property.2.2 _ l.property.1 hlt
    rw [← hk, pre_take _ _ _ hlt.le, hl]
    exact l.property.2.1
  · apply h
    apply Subtype.ext
    rw [← hl, ← hk, heq]
  · apply l.property.2.2 _ k.property.1 hgt
    rw [← hl, pre_take _ _ _ hgt.le, hk]
    exact k.property.2.1

instance : Nonempty Direction := ⟨⟨0, by decide⟩⟩
lemma cyl_formula (l : Word) : cyl l = Set.pi (↑(range l.length) : Set ℕ)
    (fun i => {(l[i]?).getD ⟨0, by decide⟩}) := by
  ext ω
  simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, coe_range, Set.mem_Iio, Set.mem_singleton_iff]
  constructor
  · intro h i hi
    simpa [List.getElem?_eq_getElem hi] using h ⟨i, hi⟩
  · intro h i
    simpa [List.getElem?_eq_getElem i.isLt] using h i i.isLt
lemma meas_cyl (l : Word) : MeasurableSet (cyl l) := by
  rw [cyl_formula]
  exact MeasurableSet.pi (finite_toSet _).countable (fun _ _ => measurableSet_singleton _)
lemma measure_cyl (l : Word) : walkMeasure (cyl l) = (1 / 4 : ℝ≥0∞)^l.length := by
  rw [cyl_formula, walkMeasure, Measure.infinitePi_pi]
  · norm_num [PMF.uniformOfFintype_apply, Fintype.card_coe]
  · exact fun _ _ => measurableSet_singleton _
instance : IsProbabilityMeasure walkMeasure := by
  unfold walkMeasure
  infer_instance
noncomputable def mass (l : Word) : ℝ := (1/4 : ℝ)^l.length
lemma measure_cyl_real (l : Word) : (walkMeasure (cyl l)).toReal = mass l := by
  simp [measure_cyl, mass, ENNReal.toReal_pow]
lemma first_summable (L : ℕ) : Summable fun l : FW L => mass l.val := by
  have H : walkMeasure (⋃ l : FW L, cyl l.val) = ∑' l : FW L, walkMeasure (cyl l.val) :=
    measure_iUnion (fun a b h => first_disjoint L a b h) (fun l => meas_cyl l.val)
  have H' : Summable fun l : FW L => (walkMeasure (cyl l.val)).toReal :=
    ENNReal.summable_toReal (H ▸ measure_ne_top walkMeasure _)
  exact H'.congr fun l => measure_cyl_real l.val

def wind (L : ℕ) (l : Word) : ℤ × ℤ := ((pos l).1 / L, (pos l).2 / L)
lemma pos_wind (L : ℕ) (hL : 0 < L) (l : Word) (hl : ret L l) (w : ℤ × ℤ) :
    pos l = ((L : ℤ) * w.1, (L : ℤ) * w.2) ↔ wind L l = w := by
  have hLn : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  constructor
  · intro hw
    simp [wind, hw, Int.mul_ediv_cancel_left _ hLn]
  · intro hw
    rw [← hw]
    exact Prod.ext (Int.mul_ediv_cancel' hl.1).symm (Int.mul_ediv_cancel' hl.2).symm
lemma event_union (L : ℕ) (hL : 0 < L) (w : ℤ × ℤ) : windingEvent L w =
    ⋃ l : {l : FW L // wind L l.val = w}, cyl l.val.val := by
  ext ω
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn, he, hf⟩
    have hr : ret L (pre ω n) := by
      rw [ret, pos_pre, he]
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
    refine ⟨⟨⟨pre ω n, by simpa, hr, ?_⟩, (pos_wind L hL _ hr _).mp ((pos_pre ω n).trans he)⟩, ?_⟩
    · intro m hm hmn
      rw [pre_length] at hmn
      simpa [pre_take _ _ _ hmn.le, ret, pos_pre] using hf m hm hmn
    · simp [mem_cyl]
  · rintro ⟨⟨⟨l, hn, hr, hf⟩, he⟩, hl⟩
    have hp : pre ω l.length = l := (mem_cyl _ _).mp hl
    refine ⟨l.length, hn, ?_, ?_⟩
    · rw [← pos_pre, hp]
      exact (pos_wind L hL _ hr _).mpr he
    · intro m hm hmn
      have H := hf m hm hmn
      rw [← hp, pre_take _ _ _ hmn.le, ret, pos_pre] at H
      exact H
lemma measure_event (L : ℕ) (hL : 0 < L) (w : ℤ × ℤ) :
    (walkMeasure (windingEvent L w)).toReal = ∑' l : FW L,
      if wind L l.val = w then mass l.val else 0 := by
  rw [event_union L hL, measure_iUnion, ENNReal.tsum_toReal_eq]
  · simp only [measure_cyl_real]
    refine (_root_.tsum_subtype {l : FW L | wind L l.val = w} (fun l => mass l.val)).trans ?_
    apply tsum_congr
    intro l
    by_cases h : wind L l.val = w <;> simp [Set.indicator, h]
  · exact fun _ => measure_ne_top _ _
  · intro a b h
    exact first_disjoint L a.val b.val (fun hh => h (Subtype.ext hh))
  · exact fun l => meas_cyl _

lemma pos_append (a b : Word) : pos (a ++ b) = pos a + pos b := by simp [pos]
lemma ret_append (L : ℕ) (a b : Word) (ha : ret L a) : ret L (a ++ b) ↔ ret L b := by
  simp only [ret, pos_append, Prod.fst_add, Prod.snd_add]
  rw [Int.dvd_add_right ha.1, Int.dvd_add_right ha.2]
def joinWord (L : ℕ) : Unit ⊕ (FW L × RW L) → RW L
  | .inl _ => ⟨[], by simp [ret, pos]⟩
  | .inr (a,b) => ⟨a.val ++ b.val, (ret_append _ _ _ a.property.2.1).mpr b.property⟩
lemma joinWord_inj (L : ℕ) : Function.Injective (joinWord L) := by
  intro a b h
  cases a <;> cases b
  · congr
  · rename_i b
    obtain ⟨b,c⟩ := b
    have hh := congrArg (fun l : RW L => l.val.length) h
    change 0 = (b.val ++ c.val).length at hh
    simp only [List.length_append] at hh
    have hb := b.property.1
    omega
  · rename_i a u
    obtain ⟨a,c⟩ := a
    have hh := congrArg (fun l : RW L => l.val.length) h
    change (a.val ++ c.val).length = 0 at hh
    simp only [List.length_append] at hh
    have ha := a.property.1
    omega
  · rename_i a b
    obtain ⟨a,c⟩ := a
    obtain ⟨b,d⟩ := b
    have hh : a.val ++ c.val = b.val ++ d.val := congrArg Subtype.val h
    have hle (a b : FW L) (c d : RW L) (H : a.val ++ c.val = b.val ++ d.val) :
        a.val.length ≤ b.val.length := by
      by_contra! hb
      apply a.property.2.2 _ b.property.1 hb
      have ht : a.val.take b.val.length = b.val := by
        simpa [List.take_append_of_le_length hb.le] using congrArg (List.take b.val.length) H
      rw [ht]
      exact b.property.2.1
    have ha := hle a b c d hh
    have he : a.val.length = b.val.length := le_antisymm ha (hle b a d c hh.symm)
    have hab : a = b := by
      apply Subtype.ext
      have H := congrArg (List.take a.val.length) hh
      simpa [List.take_append_of_le_length ha, he] using H
    subst b
    have hcd : c = d := Subtype.ext (List.append_cancel_left hh)
    simp [hcd]
lemma joinWord_surj (L : ℕ) : Function.Surjective (joinWord L) := by
  classical
  intro l
  by_cases hl : l.val = []
  · exact ⟨.inl (), Subtype.ext hl.symm⟩
  have hex : ∃ n, 0 < n ∧ ret L (l.val.take n) :=
    ⟨l.val.length, List.length_pos_iff.mpr hl, by simpa using l.property⟩
  let n := Nat.find hex
  have hn : 0 < n ∧ ret L (l.val.take n) := Nat.find_spec hex
  have hle : n ≤ l.val.length := Nat.find_min' hex
    ⟨List.length_pos_iff.mpr hl, by simpa using l.property⟩
  let a := l.val.take n
  let b := l.val.drop n
  have hab : a ++ b = l.val := List.take_append_drop n l.val
  have hlen : a.length = n := by simp [a, Nat.min_eq_left hle]
  have haf : first L a := by
    refine ⟨hlen ▸ hn.1, hn.2, ?_⟩
    intro m hm hmn hret
    have hlt : m < n := hlen ▸ hmn
    apply Nat.find_min hex hlt
    refine ⟨hm, ?_⟩
    simpa [a, List.take_take, Nat.min_eq_left hlt.le, Nat.min_eq_right hlt.le] using hret
  have hbr : ret L b := (ret_append L a b hn.2).mp (by rw [hab]; exact l.property)
  exact ⟨.inr (⟨a,haf⟩, ⟨b,hbr⟩), Subtype.ext hab⟩
noncomputable def joinEquiv (L : ℕ) : Unit ⊕ (FW L × RW L) ≃ RW L :=
  Equiv.ofBijective (joinWord L) ⟨joinWord_inj L, joinWord_surj L⟩

noncomputable def phase (x y : ℝ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * Complex.ofReal ((p.1 : ℝ) * x + (p.2 : ℝ) * y))
lemma phase_add (x y : ℝ) (p q : ℤ × ℤ) :
    phase x y (p+q) = phase x y p * phase x y q := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  simp [Prod.fst_add, Prod.snd_add, Int.cast_add, add_mul, mul_add]
  ring
lemma phase_norm (x y : ℝ) (p : ℤ × ℤ) : ‖phase x y p‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

noncomputable def weight (r x y : ℝ) (l : Word) : ℂ :=
  Complex.ofReal (r / 4) ^ l.length * phase x y (pos l)
lemma weight_norm (r x y : ℝ) (hr : 0 ≤ r) (l : Word) :
    ‖weight r x y l‖ = (r / 4) ^ l.length := by
  simp [weight, norm_pow, phase_norm, abs_of_nonneg hr]
lemma weight_summable (r x y : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : Summable (weight r x y) := by
  apply Summable.of_norm
  simp only [weight_norm _ _ _ hr]
  apply List.equivSigmaTuple.symm.summable_iff.mp
  simp only [Function.comp_def, List.equivSigmaTuple_symm_apply, List.length_ofFn]
  apply (summable_sigma_of_nonneg (by rintro ⟨n, f⟩; positivity)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  have H : (4 : ℝ) * (r / 4) = r := by ring
  rw [H]
  exact summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr')
lemma weight_append (r x y : ℝ) (a b : Word) : weight r x y (a ++ b) = weight r x y a * weight r x y b := by
  simp only [weight, List.length_append, pow_add, pos_append, phase_add]
  ring
lemma renew (L : ℕ) (r x y : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    (∑' l : RW L, weight r x y l.val) = 1 +
      (∑' l : FW L, weight r x y l.val) * (∑' l : RW L, weight r x y l.val) := by
  have H := weight_summable r x y hr hr'
  have Hr : Summable fun l : RW L => weight r x y l.val := H.subtype (ret L)
  have Hf : Summable fun l : FW L => weight r x y l.val := H.subtype (first L)
  let f := fun s => weight r x y ((joinEquiv L) s).val
  have Ho : Summable f := (joinEquiv L).summable_iff.mpr Hr
  have Hl : Summable (f ∘ Sum.inl) := Ho.comp_injective Sum.inl_injective
  have Hp : Summable (f ∘ Sum.inr) := Ho.comp_injective Sum.inr_injective
  have He (p : FW L × RW L) : f (Sum.inr p) = weight r x y p.1.val * weight r x y p.2.val :=
    weight_append r x y p.1.val p.2.val
  have Hp' : Summable fun p : FW L × RW L => weight r x y p.1.val * weight r x y p.2.val := Hp.congr He
  calc
    _ = ∑' s, f s := ((joinEquiv L).tsum_eq (fun l => weight r x y l.val)).symm
    _ = _ := by
      rw [Summable.tsum_sum Hl Hp, tsum_fintype, Finset.univ_unique, Finset.sum_singleton,
        Hf.tsum_mul_tsum Hr Hp']
      simp only [He]
      have H0 : f (Sum.inl default) = 1 := by change weight r x y [] = 1; simp [weight, phase, pos]
      rw [H0]

noncomputable def freq (L : ℕ) (x : ℝ) (k : Fin L) : ℝ := (x + 2 * Real.pi * (k.val : ℝ)) / L
noncomputable def rot (L : ℕ) (a : ℤ) : ℂ := Complex.exp (Complex.I * Complex.ofReal (2 * Real.pi * a / L))
lemma rot_iff (L : ℕ) (hL : 0 < L) (a : ℤ) : rot L a = 1 ↔ (L : ℤ) ∣ a := by
  have hLn : (L : ℝ) ≠ 0 := by positivity
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [rot, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hi := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.mul_re] at hi
    refine ⟨n, ?_⟩
    have hi' := (div_eq_iff hLn).mp hi
    have hh : (2 * Real.pi) * (a : ℝ) = (2 * Real.pi) * ((L : ℝ) * (n : ℝ)) := by nlinarith only [hi']
    exact_mod_cast mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hh
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp [hLn, hLc]
lemma rot_pow (L : ℕ) (hL : 0 < L) (a : ℤ) : rot L a ^ L = 1 := by
  have hLn : (L : ℝ) ≠ 0 := by positivity
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [rot, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨a, ?_⟩
  push_cast
  field_simp [hLn, hLc]
lemma root_sum (L : ℕ) (hL : 0 < L) (a : ℤ) :
    (∑ k : Fin L, rot L a ^ k.val) = if (L : ℤ) ∣ a then (L : ℂ) else 0 := by
  by_cases h : (L : ℤ) ∣ a
  · simp [h, (rot_iff L hL a).mpr h]
  · rw [if_neg h, Fin.sum_univ_eq_sum_range (fun k => rot L a ^ k)]
    have H := geom_sum_mul (rot L a) L
    rw [rot_pow L hL a, sub_self, mul_eq_zero] at H
    exact H.resolve_right (sub_ne_zero.mpr fun hh => h ((rot_iff L hL a).mp hh))
lemma phase_expand (L : ℕ) (x y : ℝ) (k j : Fin L) (p : ℤ × ℤ) :
    phase (freq L x k) (freq L y j) p =
      phase (x / L) (y / L) p * rot L p.1 ^ k.val * rot L p.2 ^ j.val := by
  rw [phase, phase, rot, rot, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [freq, add_div, mul_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_intCast, Complex.ofReal_ofNat]
  ring
lemma filter_phase (L : ℕ) (hL : 0 < L) (x y : ℝ) (p : ℤ × ℤ) :
    ((L : ℂ)^2)⁻¹ * (∑ k : Fin L, ∑ j : Fin L, phase (freq L x k) (freq L y j) p) =
      if (L : ℤ) ∣ p.1 ∧ (L : ℤ) ∣ p.2 then phase (x / L) (y / L) p else 0 := by
  simp only [phase_expand, mul_assoc, ← mul_sum, ← sum_mul, root_sum L hL]
  have hLn : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  split_ifs <;> simp_all <;> field_simp

noncomputable def q (x y : ℝ) : ℝ := (Real.cos x + Real.cos y) / 2
lemma qabs (x y : ℝ) : |q x y| ≤ 1 := by
  unfold q
  rw [abs_le]
  constructor <;> linarith [Real.cos_le_one x, Real.cos_le_one y, Real.neg_one_le_cos x, Real.neg_one_le_cos y]
lemma phase_pm (x : ℝ) : Complex.exp (Complex.I * (x : ℂ)) +
    Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) = 2 * (Real.cos x : ℂ) := by
  rw [mul_comm _ (x : ℂ), mul_comm _ ((-x : ℝ) : ℂ), Complex.exp_mul_I, Complex.exp_mul_I]
  simp
  ring
lemma steps (x y : ℝ) :
    (∑ d : Direction, (1 / 4 : ℂ) * phase x y (step d)) = Complex.ofReal (q x y) := by
  let e : Fin 4 ≃ Direction := ⟨fun i => ⟨i.val, by simp⟩,
    fun i => ⟨i.val, Finset.mem_range.mp i.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (1 / 4 : ℂ) * phase x y (1, 0) + ((1 / 4 : ℂ) * phase x y (-1, 0) +
    ((1 / 4 : ℂ) * phase x y (0, 1) + (1 / 4 : ℂ) * phase x y (0, -1))) = _
  simp only [phase, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, zero_add, add_zero, neg_one_mul]
  rw [show ∀ a b c d : ℂ, (1 / 4 : ℂ) * a + ((1 / 4 : ℂ) * b + ((1 / 4 : ℂ) * c + (1 / 4 : ℂ) * d)) =
    (1 / 4 : ℂ) * ((a+b)+(c+d)) by intros; ring, phase_pm, phase_pm]
  push_cast [q]
  ring
lemma weight_tuple (r x y : ℝ) (n : ℕ) (f : Fin n → Direction) :
    weight r x y (List.ofFn f) = ∏ i, (r : ℂ) * ((1 / 4 : ℂ) * phase x y (step (f i))) := by
  rw [weight, List.length_ofFn, pos, List.map_ofFn, List.sum_ofFn]
  have hs {m : ℕ} (g : Fin m → ℤ × ℤ) : phase x y (∑ i, g i) = ∏ i, phase x y (g i) := by
    induction m with
    | zero => simp [phase]
    | succ m ih => rw [Fin.sum_univ_succ, phase_add, ih, Fin.prod_univ_succ]
  rw [hs]
  simp only [← mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Complex.ofReal_div, Complex.ofReal_ofNat, mul_one_div, Function.comp_apply]
lemma all_words (r x y : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    (∑' l : Word, weight r x y l) = (1 - (r : ℂ) * (q x y : ℂ))⁻¹ := by
  rw [← List.equivSigmaTuple.symm.tsum_eq (weight r x y)]
  have HS := ((List.equivSigmaTuple.symm.summable_iff).mpr (weight_summable r x y hr hr')).tsum_sigma
  simp only [Function.comp_def] at HS
  rw [HS]
  have HP (n : ℕ) : (∑ f : Fin n → Direction, ∏ i, (r : ℂ) * ((1 / 4 : ℂ) * phase x y (step (f i)))) =
      ((r : ℂ) * (q x y : ℂ)) ^ n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (d : Direction) => (r : ℂ) * ((1 / 4 : ℂ) * phase x y (step d))), ← steps]
    simp only [← mul_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [List.equivSigmaTuple_symm_apply, tsum_fintype, weight_tuple, HP]
  apply (hasSum_geometric_of_norm_lt_one ?_).tsum_eq
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  exact (mul_le_of_le_one_right hr (qabs x y)).trans_lt hr'
noncomputable def dampedGreen (L : ℕ) (r x y : ℝ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑ k : Fin L, ∑ j : Fin L,
    (1 - (r : ℂ) * (q (freq L x k) (freq L y j) : ℂ))⁻¹
lemma green_words (L : ℕ) (hL : 0 < L) (r x y : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    dampedGreen L r x y = ∑' l : RW L, weight r (x/L) (y/L) l.val := by
  classical
  simp only [dampedGreen, ← all_words _ _ _ hr hr']
  simp_rw [← Summable.tsum_finsetSum (fun j _ => weight_summable r _ _ hr hr')]
  rw [← Summable.tsum_finsetSum (fun k _ => summable_sum (fun j _ => weight_summable r _ _ hr hr')), ← tsum_mul_left]
  refine Eq.trans ?_ (_root_.tsum_subtype {l : Word | ret L l} (weight r (x/L) (y/L))).symm
  apply tsum_congr
  intro l
  simp only [weight, ← mul_sum]
  rw [mul_left_comm, filter_phase L hL]
  by_cases hh : (L : ℤ) ∣ (pos l).1 ∧ (L : ℤ) ∣ (pos l).2 <;> simp [Set.indicator, ret, hh, weight]

lemma cos_freq_lt (L : ℕ) (hL : 0 < L) (x : ℝ) (hx : x ∈ Icc (-Real.pi) Real.pi)
    (hx0 : x ≠ 0) (k : Fin L) : Real.cos (freq L x k) < 1 := by
  apply lt_of_le_of_ne (Real.cos_le_one _)
  intro he
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp he
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hx' : x = ((n * (L : ℤ) - (k.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    have H := (eq_div_iff hLp.ne').mp hn
    push_cast
    linear_combination -H
  generalize hm : n * (L : ℤ) - (k.val : ℤ) = m at hx'
  have hp := Real.pi_pos
  rcases lt_trichotomy m 0 with hm' | hm' | hm'
  · have hh : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [hx.1, mul_nonpos_of_nonpos_of_nonneg (show (m : ℝ) + 1 ≤ 0 by linarith) hp.le]
  · exact hx0 (by simpa [hm'] using hx')
  · have hh : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [hx.2, mul_nonneg (show 0 ≤ (m : ℝ) - 1 by linarith) hp.le]
lemma damped_at_one (L : ℕ) (x y : ℝ) : dampedGreen L 1 x y = (green L x y : ℂ) := by
  simp only [dampedGreen, green, q, freq, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_one, one_mul]
lemma damped_lim (L : ℕ) (hL : 0 < L) (x y : ℝ) (hx : x ∈ Icc (-Real.pi) Real.pi) (hx0 : x ≠ 0) :
    Tendsto (fun r => dampedGreen L r x y) (𝓝[<] (1 : ℝ)) (𝓝 (green L x y : ℂ)) ∧ 0 < green L x y := by
  have hpos (k j : Fin L) : 0 < 1 - q (freq L x k) (freq L y j) := by
    unfold q
    linarith [cos_freq_lt L hL x hx hx0 k, Real.cos_le_one (freq L y j)]
  constructor
  · rw [← damped_at_one]
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    unfold dampedGreen
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro k hk
    apply tendsto_finsetSum
    intro j hj
    have H : ContinuousAt (fun r : ℝ => (1 : ℂ) - (r : ℂ) * (q (freq L x k) (freq L y j) : ℂ)) 1 := by
      fun_prop
    exact H.inv₀ (by simp only [Complex.ofReal_one, one_mul]; exact_mod_cast (hpos k j).ne')
  · change 0 < ((L : ℝ)^2)⁻¹ * ∑ k : Fin L, ∑ j : Fin L, (1 - q (freq L x k) (freq L y j))⁻¹
    have z : Fin L := ⟨0,hL⟩
    apply mul_pos (by positivity)
    apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun j _ => (inv_pos.mpr (hpos k j)).le)
    exact ⟨z, mem_univ z, Finset.sum_pos' (fun j _ => (inv_pos.mpr (hpos z j)).le)
      ⟨z, mem_univ z, inv_pos.mpr (hpos z z)⟩⟩
lemma first_lim (L : ℕ) (x y : ℝ) :
    Tendsto (fun r => ∑' l : FW L, weight r (x/L) (y/L) l.val) (𝓝[<] (1 : ℝ))
      (𝓝 (∑' l : FW L, weight 1 (x/L) (y/L) l.val)) := by
  apply tendsto_tsum_of_dominated_convergence (first_summable L)
  · intro l
    have H : Continuous (fun r => weight r (x/L) (y/L) l.val) := by unfold weight; fun_prop
    exact (H.tendsto 1).mono_left nhdsWithin_le_nhds
  · have ha : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [ha, self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with r hr hr' l
    rw [weight_norm _ _ _ hr.le, mass]
    exact pow_le_pow_left₀ (by positivity) (by linarith [show r < 1 from hr']) _
lemma char_series (L : ℕ) (hL : 0 < L) (x y : ℝ) (hx : x ∈ Icc (-Real.pi) Real.pi) (hx0 : x ≠ 0) :
    (windingCharacteristic L x y : ℂ) = ∑' l : FW L, weight 1 (x/L) (y/L) l.val := by
  obtain ⟨hg, hp⟩ := damped_lim L hL x y hx hx0
  have ha : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r := nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  have he : (fun r => dampedGreen L r x y) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun r => 1 + (∑' l : FW L, weight r (x/L) (y/L) l.val) * dampedGreen L r x y) := by
    filter_upwards [ha, self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with r hr hr'
    rw [green_words L hL r x y hr.le hr']
    exact renew L r (x/L) (y/L) hr.le hr'
  have H := tendsto_nhds_unique_of_eventuallyEq hg (tendsto_const_nhds.add ((first_lim L x y).mul hg)) he
  have hgn : (green L x y : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [windingCharacteristic, hx0, false_and, if_false, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]
  apply (mul_left_inj' hgn).mp
  rw [sub_mul, one_mul, inv_mul_cancel₀ hgn]
  linear_combination H

noncomputable def mode (a : ℤ) (x : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I * (x : ℂ))
lemma mode_norm (a : ℤ) (x : ℝ) : ‖mode a x‖ = 1 := by
  simp [mode, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
lemma mode_continuous (a : ℤ) : Continuous (mode a) := by unfold mode; fun_prop
lemma mode_int (a : ℤ) :
    (∫ x in (-Real.pi)..Real.pi, mode a x) = if a = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [mode, two_mul]
  · unfold mode
    rw [if_neg ha, integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast ha) Complex.I_ne_zero)]
    rw [show Complex.exp ((a : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((a : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      exact ⟨a, by push_cast; ring⟩]
    simp
lemma integral_series {α : Type*} [Countable α] (F : α → ℝ → ℂ) (b : α → ℝ) (S : Summable b)
    (HF : ∀ i, Continuous (F i)) (HB : ∀ i x, ‖F i x‖ ≤ b i) :
    (∫ x in (-Real.pi)..Real.pi, ∑' i, F i x) = ∑' i, ∫ x in (-Real.pi)..Real.pi, F i x := by
  symm
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence (F := F) (fun i _ => b i)
    (fun i => (HF i).aestronglyMeasurable) (fun i => Filter.Eventually.of_forall fun x _ => HB i x)
    (Filter.Eventually.of_forall fun _ _ => S) ?_ ?_).tsum_eq
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun x _ => (S.of_norm_bounded fun i => HB i x).hasSum
lemma series_double {α : Type*} [Countable α] (m : α → ℝ) (hm : ∀ i, 0 ≤ m i)
    (S : Summable m) (p : α → ℤ × ℤ) (w : ℤ × ℤ) :
    (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
      ∑' i, (m i : ℂ) * mode ((p i).1 - w.1) x * mode ((p i).2 - w.2) y) =
        ((2 * Real.pi : ℝ) : ℂ)^2 * (∑' i, if p i = w then (m i : ℂ) else 0) := by
  let D : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  have hD : ‖D‖ = 2 * Real.pi := by
    change ‖((2 * Real.pi : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 (x : ℝ) : (∫ y in (-Real.pi)..Real.pi,
      ∑' i, (m i : ℂ) * mode ((p i).1 - w.1) x * mode ((p i).2 - w.2) y) =
        ∑' i, (m i : ℂ) * mode ((p i).1 - w.1) x * (if (p i).2 = w.2 then D else 0) := by
    rw [integral_series (fun i y => (m i : ℂ) * mode ((p i).1 - w.1) x * mode ((p i).2 - w.2) y) m S
      (fun i => continuous_const.mul (mode_continuous _))
      (fun i y => by simp [mode_norm, abs_of_nonneg (hm i)])]
    exact tsum_congr fun i => by
      rw [intervalIntegral.integral_const_mul, mode_int]
      simp only [sub_eq_zero, D]
  simp_rw [h1]
  rw [integral_series _ (fun i => m i * (2 * Real.pi)) (S.mul_right _)]
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, mode_int]
    simp only [sub_eq_zero]
    by_cases h1 : (p i).1 = w.1 <;> by_cases h2 : (p i).2 = w.2
    · have he : p i = w := Prod.ext h1 h2
      simp only [he, if_true]
      change (m i : ℂ) * D * D = D ^ 2 * (m i : ℂ)
      ring
    · have hne : p i ≠ w := fun he => h2 (congrArg Prod.snd he)
      simp [h2, hne]
    · have hne : p i ≠ w := fun he => h1 (congrArg Prod.fst he)
      simp [h1, hne]
    · have hne : p i ≠ w := fun he => h1 (congrArg Prod.fst he)
      simp [h1, hne]
  · intro i
    exact (continuous_const.mul (mode_continuous _)).mul continuous_const
  · intro i x
    simp only [norm_mul, mode_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm i)]
    split_ifs
    · rw [hD]
    · simp only [norm_zero, mul_zero]
      exact mul_nonneg (hm i) (by positivity)

lemma weight_undamped (L : ℕ) (hL : 0 < L) (x y : ℝ) (l : FW L) :
    weight 1 (x/L) (y/L) l.val = (mass l.val : ℂ) * phase x y (wind L l.val) := by
  have hLp : (L : ℝ) ≠ 0 := by positivity
  have hp := (pos_wind L hL l.val l.property.2.1 (wind L l.val)).mpr rfl
  simp only [weight, mass, Complex.ofReal_pow, phase, hp]
  congr 4
  push_cast
  field_simp [hLp]
lemma modes_phase (x y : ℝ) (p w : ℤ × ℤ) :
    phase x y p * Complex.exp (-Complex.I * Complex.ofReal ((w.1 : ℝ) * x + (w.2 : ℝ) * y)) =
      mode (p.1 - w.1) x * mode (p.2 - w.2) y := by
  simp only [phase, mode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma integral_character (L : ℕ) (hL : 0 < L) (w : ℤ × ℤ) :
    (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
      (windingCharacteristic L x y : ℂ) * Complex.exp (-Complex.I * Complex.ofReal ((w.1 : ℝ) * x + (w.2 : ℝ) * y))) =
    ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
      ∑' l : FW L, (mass l.val : ℂ) * mode ((wind L l.val).1 - w.1) x * mode ((wind L l.val).2 - w.2) y := by
  apply intervalIntegral.integral_congr_ae
  have h : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h] with x hx hx'
  have hx'' : x ∈ Icc (-Real.pi) Real.pi := by
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hx'
    exact ⟨hx'.1.le, hx'.2⟩
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  rw [char_series L hL x y hx'' hx, ← tsum_mul_right]
  apply tsum_congr
  intro l
  rw [weight_undamped L hL, mul_assoc, modes_phase, ← mul_assoc]

end OMA.S_mo_97782

open OMA.S_mo_97782

theorem OMA.solution : type_of% @OMA.S_mo_97782.main := by
  intro L hL w
  rw [integral_character L hL w, series_double (fun l : FW L => mass l.val) (fun l => by unfold mass; positivity)
    (first_summable L) (fun l => wind L l.val) w, measure_event L hL w, Complex.ofReal_tsum]
  simp only [Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc]
  have H : ((2 * Real.pi : ℝ) : ℂ) ^ 2 ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity))
  rw [inv_mul_cancel₀ H, one_mul]
  apply tsum_congr
  intro l
  split_ifs <;> simp