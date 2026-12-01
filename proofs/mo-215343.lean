import OMAStatements.S_mo_215343

/-! Proof of the asymptotic growth formula in MathOverflow problem 215343.
The geometric-block lower bound adapts a construction of Datar, Gionis, Indyk and Motwani,
Maintaining Stream Statistics over Sliding Windows, doi:10.1137/S0097539701398363. -/

/-! Lower bound for independent binary strings. A half-word is represented
by the finite set of positions occupied by ones, with positions starting at zero. -/

namespace OMA.S_mo_215343.Lower

open Finset

def prefixCount (A : Finset ℕ) (t : ℕ) : ℕ :=
  (A.filter (· < t)).card

/-- Occupy the first m cells in reverse order and the last m in forward
order, leaving the middle cells empty. -/
def stitch (n m : ℕ) (A B : Finset ℕ) : Word n := fun x =>
  decide ((x.val < m ∧ m - 1 - x.val ∈ A) ∨
    (2*n - 1 - m ≤ x.val ∧ x.val - (2*n - 1 - m) ∈ B))

theorem left_window {n m t : ℕ} (hm : 2*m+1 ≤ n) (ht : t ≤ m)
    (A B : Finset ℕ) :
    windowCount (stitch n m A B) ⟨m-t, by omega⟩ = prefixCount A t := by
  classical
  have bit (j : Fin n) :
      stitch n m A B ⟨m-t+j.val, by have := j.isLt; omega⟩ = true ↔
        j.val < t ∧ t-1-j.val ∈ A := by
    have hj := j.isLt
    simp only [stitch, decide_eq_true_eq]
    have e : m-1-(m-t+j.val) = t-1-j.val := by omega
    rw [e]
    constructor
    · rintro (⟨h, ha⟩ | ⟨h, _⟩)
      · exact ⟨by omega, ha⟩
      · omega
    · rintro ⟨h, ha⟩
      exact Or.inl ⟨by omega, ha⟩
  unfold windowCount prefixCount
  apply Finset.card_bij (fun (j : Fin n) _ => t-1-j.val)
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    obtain ⟨hl, ha⟩ := (bit j).mp hj
    exact mem_filter.mpr ⟨ha, by omega⟩
  · intro j hj k hk eq
    simp only [mem_filter, mem_univ, true_and] at hj hk
    have hj' := ((bit j).mp hj).1
    have hk' := ((bit k).mp hk).1
    apply Fin.ext
    omega
  · intro x hx
    obtain ⟨ha, hl⟩ := mem_filter.mp hx
    let j : Fin n := ⟨t-1-x, by omega⟩
    have he : t-1-j.val = x := by dsimp [j]; omega
    refine ⟨j, ?_, he⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, (bit j).mpr ⟨?_, ?_⟩⟩
    · dsimp [j]; omega
    · simpa only [he] using ha

theorem right_window {n m t : ℕ} (hm : 2*m+1 ≤ n) (ht : t ≤ m)
    (A B : Finset ℕ) :
    windowCount (stitch n m A B) ⟨n-1-m+t, by omega⟩ = prefixCount B t := by
  classical
  have bit (j : Fin n) :
      stitch n m A B ⟨n-1-m+t+j.val, by have := j.isLt; omega⟩ = true ↔
        n ≤ t+j.val ∧ t+j.val-n ∈ B := by
    have hj := j.isLt
    simp only [stitch, decide_eq_true_eq]
    have e : n-1-m+t+j.val-(2*n-1-m) = t+j.val-n := by omega
    rw [e]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, hb⟩)
      · omega
      · exact ⟨by omega, hb⟩
    · rintro ⟨h, hb⟩
      exact Or.inr ⟨by omega, hb⟩
  unfold windowCount prefixCount
  apply Finset.card_bij (fun (j : Fin n) _ => t+j.val-n)
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    obtain ⟨hl, hb⟩ := (bit j).mp hj
    have := j.isLt
    exact mem_filter.mpr ⟨hb, by omega⟩
  · intro j hj k hk eq
    simp only [mem_filter, mem_univ, true_and] at hj hk
    have hj' := ((bit j).mp hj).1
    have hk' := ((bit k).mp hk).1
    apply Fin.ext
    omega
  · intro x hx
    obtain ⟨hb, hl⟩ := mem_filter.mp hx
    let j : Fin n := ⟨n-t+x, by omega⟩
    have he : t+j.val-n = x := by dsimp [j]; omega
    refine ⟨j, ?_, he⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, (bit j).mpr ⟨?_, ?_⟩⟩
    · dsimp [j]; omega
    · simpa only [he] using hb

def Apart (a b : ℕ) : Prop := 2*a < b ∨ 2*b < a

/-- Two independently chosen half-words give a quadratic gain, because
actual windows recover each half's prefix counts. -/
theorem square_lower {ι : Type*} [Fintype ι] {n m : ℕ} (hm : 2*m+1 ≤ n)
    (A : ι → Finset ℕ)
    (hsep : ∀ i j, i ≠ j → ∃ t ≤ m, Apart (prefixCount (A i) t) (prefixCount (A j) t)) :
    Fintype.card ι ^ 2 ≤ maxSize n := by
  classical
  let e (p : ι × ι) := stitch n m (A p.1) (A p.2)
  have sep (p q : ι × ι) (hne : p ≠ q) : ¬ Match (e p) (e q) := by
    intro h
    by_cases hfst : p.1 = q.1
    · have hsnd : p.2 ≠ q.2 := fun h' => hne (Prod.ext hfst h')
      obtain ⟨t, ht, hlt⟩ := hsep _ _ hsnd
      have hwin := h ⟨n-1-m+t, by omega⟩
      dsimp only [e] at hwin
      simp only [right_window hm ht] at hwin
      rcases hlt with hlt | hlt <;> omega
    · obtain ⟨t, ht, hlt⟩ := hsep _ _ hfst
      have hwin := h ⟨m-t, by omega⟩
      dsimp only [e] at hwin
      simp only [left_window hm ht] at hwin
      rcases hlt with hlt | hlt <;> omega
  have inj : Function.Injective e := by
    intro p q hpq
    by_contra hne
    apply sep p q hne
    rw [hpq]
    intro i
    constructor <;> omega
  let family := Finset.univ.image e
  have hc : family.card = Fintype.card ι ^ 2 := by
    dsimp only [family]
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_prod, pow_two]
  rw [← hc]
  unfold maxSize
  apply Finset.le_sup
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
  intro u hu v hv huv
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
  exact sep p q (fun hpq => huv (congrArg e hpq))

/-- A single occupied slot in block j of width w. -/
def slot (w : ℕ) (f : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  Finset.Ico (j*w+f j*2^j) (j*w+(f j+1)*2^j)

/-- The occupied slots of the first r blocks. -/
def half (w : ℕ) (f : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | r+1 => half w f r ∪ slot w f r

def Fits (w : ℕ) (f : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ j < k, (f j+1)*2^j ≤ w

theorem half_lt {w r : ℕ} {f : ℕ → ℕ}
    (hf : Fits w f r) {x : ℕ} (hx : x ∈ half w f r) : x < r*w := by
  induction r with
  | zero => simp [half] at hx
  | succ r ih =>
    have hr := hf r (by omega)
    have hf' : Fits w f r := fun j hj => hf j (by omega)
    rw [Nat.succ_mul]
    rcases Finset.mem_union.mp hx with hx | hx
    · have := ih hf' hx
      omega
    · have := (Finset.mem_Ico.mp hx).2
      omega

theorem half_card {w r : ℕ} {f : ℕ → ℕ} (hf : Fits w f r) :
    (half w f r).card + 1 = 2^r := by
  induction r with
  | zero => simp [half]
  | succ r ih =>
    have hf' : Fits w f r := fun j hj => hf j (by omega)
    have hd : Disjoint (half w f r) (slot w f r) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hs
      have := half_lt hf' hx
      have := (Finset.mem_Ico.mp hs).1
      omega
    have hcard : (slot w f r).card = 2^r := by
      simp [slot, Nat.add_mul, ← Nat.add_assoc]
    rw [half, Finset.card_union_of_disjoint hd, hcard, pow_succ]
    have := ih hf'
    omega

/-- Later blocks cannot change a prefix ending at or before block r. -/
theorem filter_stable {w r s t : ℕ} (f : ℕ → ℕ) (hrs : r ≤ s)
    (ht : t ≤ r*w) :
    (half w f s).filter (· < t) = (half w f r).filter (· < t) := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih =>
    have hsw : r*w ≤ s*w := Nat.mul_le_mul_right _ hrs
    rw [← ih]
    ext x
    simp only [half, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hxlt⟩
      · exact ⟨hx, hxlt⟩
      · have := (Finset.mem_Ico.mp hx).1
        omega
    · rintro ⟨hx, hxlt⟩
      exact ⟨Or.inl hx, hxlt⟩

/-- Cut a block after the earlier of two different occupied slots. -/
theorem separate_slots {w k r : ℕ} {f g : ℕ → ℕ}
    (hr : r < k) (hf : Fits w f k) (hg : Fits w g k) (hlt : f r < g r) :
    ∃ t ≤ k*w, Apart (prefixCount (half w f k) t) (prefixCount (half w g k) t) := by
  let t := r*w+(f r+1)*2^r
  have hf0 : Fits w f r := fun j hj => hf j (by omega)
  have hf1 : Fits w f (r+1) := fun j hj => hf j (by omega)
  have hg0 : Fits w g r := fun j hj => hg j (by omega)
  have hbase : r*w ≤ t := Nat.le_add_right _ _
  have htop : t ≤ (r+1)*w := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (hf r hr) _
  have hnext : t ≤ r*w+g r*2^r :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hlt) _
  refine ⟨t, htop.trans (Nat.mul_le_mul_right w hr), ?_⟩
  have hfc : prefixCount (half w f k) t = (half w f (r+1)).card := by
    unfold prefixCount
    rw [filter_stable f hr htop, Finset.filter_eq_self.mpr]
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (half_lt hf0 hx).trans_le hbase
    · exact (Finset.mem_Ico.mp hx).2
  have hgc : prefixCount (half w g k) t = (half w g r).card := by
    unfold prefixCount
    rw [filter_stable g hr htop]
    have he : (half w g (r+1)).filter (· < t) = half w g r := by
      ext x
      simp only [half, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxt⟩
        · exact hx
        · have := (Finset.mem_Ico.mp hx).1
          omega
      · intro hx
        exact ⟨Or.inl hx, (half_lt hg0 hx).trans_le hbase⟩
    rw [he]
  rw [hfc, hgc]
  apply Or.inr
  have Hf := half_card hf1
  have Hg := half_card hg0
  rw [pow_succ] at Hf
  omega

abbrev Choices (k : ℕ) := (j : Fin k) → Fin (2^(k-j.val))

def indexOf {k : ℕ} (p : Choices k) (j : ℕ) : ℕ :=
  if hj : j < k then (p ⟨j,hj⟩).val else 0

theorem fits_choices {k : ℕ} (p : Choices k) : Fits (2^k) (indexOf p) k := by
  intro j hj
  have h := (p ⟨j,hj⟩).isLt
  simp only [indexOf, dif_pos hj]
  calc
    _ ≤ 2^(k-j)*2^j := Nat.mul_le_mul_right _ h
    _ = 2^k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

theorem choices_separate {k : ℕ} (p q : Choices k) (hpq : p ≠ q) :
    ∃ t ≤ k*2^k, Apart (prefixCount (half (2^k) (indexOf p) k) t)
                         (prefixCount (half (2^k) (indexOf q) k) t) := by
  classical
  have h : ∃ j : Fin k, (p j).val ≠ (q j).val := by
    by_contra! he
    exact hpq (funext fun j => Fin.ext (he j))
  obtain ⟨j,hj⟩ := h
  have hd : indexOf p j.val ≠ indexOf q j.val := by simpa [indexOf, j.isLt] using hj
  rcases Nat.lt_or_gt_of_ne hd with hlt | hgt
  · exact separate_slots j.isLt (fits_choices p) (fits_choices q) hlt
  · obtain ⟨t,ht,ha⟩ := separate_slots j.isLt (fits_choices q) (fits_choices p) hgt
    exact ⟨t,ht,ha.symm⟩

theorem twice_sum_range (k : ℕ) :
    2*(∑ j ∈ Finset.range k, (k-j)) = k*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : (∑ j ∈ Finset.range k, (k+1-j)) = (∑ j ∈ Finset.range k, (k-j))+k := by
      calc
        _ = ∑ j ∈ Finset.range k, ((k-j)+1) := by
          apply Finset.sum_congr rfl
          intro j hj
          have := Finset.mem_range.mp hj
          omega
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, hs]
    have h1 : k+1-k=1 := by omega
    rw [h1]
    nlinarith only [ih]

/-- The explicit finite lower bound, valid for any k with enough room in
the original length-(2n-1) binary word. -/
theorem packing_lower {n k : ℕ} (hw : 2*(k*2^k)+1 ≤ n) :
    2^(k*(k+1)) ≤ maxSize n := by
  have hc : Fintype.card (Choices k) ^ 2 = 2^(k*(k+1)) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => k-j), Nat.mul_comm]
    exact twice_sum_range k
  rw [← hc]
  exact square_lower hw _ choices_separate

private theorem square_le_pow_two {t : ℕ} (h : 4 ≤ t) : t^2 ≤ 2^t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ (2 : ℕ) t]
    nlinarith [Nat.mul_self_le_mul_self ht, ih]

private theorem le_logb_of_pow_le {r n : ℕ} (h : 2^r ≤ n) :
    (r : ℝ) ≤ Real.logb 2 n := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

private theorem logb_le_of_le_pow {r n : ℕ} (hn : 0<n) (h : n ≤ 2^r) :
    Real.logb 2 n ≤ r := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

/-- Uniform lower estimate on all sufficiently large word lengths. An
integer base selects a logarithmic block scale without real floors. -/
theorem eventual_bound (a : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ((a:ℝ)/(a+2))^2 ≤
      Real.logb 2 (maxSize n) / (Real.logb 2 n)^2 := by
  let b : ℕ := 2^(a+1)
  have hb : 1<b := by dsimp [b]; exact Nat.one_lt_pow (by omega) (by decide)
  filter_upwards [Filter.eventually_ge_atTop (b^(2*a+4)),
                  Filter.eventually_ge_atTop 2] with n hn hn2
  let t := Nat.log b n
  have ht : 2*a+4 ≤ t := Nat.le_log_of_pow_le hb hn
  have ht4 : 4 ≤ t := by omega
  have hnlo : 2^((a+1)*t) ≤ n := by
    rw [pow_mul]
    exact Nat.pow_log_le_self b (by omega)
  have hnhi : n < 2^((a+1)*(t+1)) := by
    rw [pow_mul]
    exact Nat.lt_pow_succ_log_self hb n
  have hlin : 2*(a*t)+1 ≤ 2^t := by
    have hg := Nat.mul_le_mul_right t ht
    nlinarith only [hg, square_le_pow_two ht4, ht4]
  have hwidth : 2*(a*t*2^(a*t))+1 ≤ n := by
    calc
      _ ≤ (2*(a*t)+1)*2^(a*t) := by
        have hpos : 0 < 2^(a*t) := by positivity
        nlinarith only [hpos]
      _ ≤ 2^t*2^(a*t) := Nat.mul_le_mul_right _ hlin
      _ = 2^((a+1)*t) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := hnlo
  have hM := le_logb_of_pow_le (packing_lower hwidth)
  push_cast at hM
  have hN := logb_le_of_le_pow (by omega : 0<n) hnhi.le
  push_cast at hN
  have hNpos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1<n))
  have hsmall : (a:ℝ)/(a+2)*Real.logb 2 n ≤ a*t := by
    calc
      _ ≤ (a:ℝ)/(a+2)*((a+1)*(t+1)) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hta : (a:ℝ)+1 ≤ t := by exact_mod_cast (by omega : a+1 ≤ t)
        nlinarith [mul_le_mul_of_nonneg_left hta (Nat.cast_nonneg (α:=ℝ) a)]
  apply (le_div_iff₀ (sq_pos_of_pos hNpos)).2
  calc
    _ = ((a:ℝ)/(a+2)*Real.logb 2 n)^2 := by rw [mul_pow]
    _ ≤ ((a:ℝ)*t)^2 := by gcongr
    _ ≤ _ := by nlinarith only [hM, mul_nonneg (Nat.cast_nonneg (α:=ℝ) a)
                                             (Nat.cast_nonneg (α:=ℝ) t)]

/-- The lower half of the desired limit, in the order-topology form. -/
theorem asymptotic_lower {x : ℝ} (hx : x < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, x < Real.logb 2 (maxSize n) / (Real.logb 2 n)^2 := by
  obtain ⟨a,ha⟩ := exists_nat_gt (4/(1-x))
  have hgap := (div_lt_iff₀ (by linarith : 0<1-x)).mp ha
  have hbase : 4/((a:ℝ)+2) < 1-x := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  have hs : 1-4/((a:ℝ)+2) ≤ ((a:ℝ)/(a+2))^2 := by
    field_simp
    nlinarith
  filter_upwards [eventual_bound a] with n hn
  linarith

end OMA.S_mo_215343.Lower


/- The finite prefixOnes-code estimate for MathOverflow 215343. -/

namespace MO215343.Upper

/-- Prefix counts grow by at most one per input position. -/
structure CountPath where
  count : ℕ → ℕ
  mono : Monotone count
  step : ∀ {s t : ℕ}, s ≤ t → count t ≤ count s + (t-s)

def threshold (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * (threshold k j - threshold k j / k) + 1

def width (k j : ℕ) : ℕ := threshold k j / k + 1

theorem threshold_lt_succ {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    threshold k j < threshold k (j+1) := by
  let t := threshold k j
  have hquot : (t / k) * k ≤ t := Nat.div_mul_le_self _ _
  have htwo : (t / k) * 2 ≤ (t / k) * k := Nat.mul_le_mul_left _ hk
  change t < 2 * (t - t / k) + 1
  omega

theorem threshold_grows {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : j < threshold k j := by
  induction j with
  | zero => simp [threshold]
  | succ j ih =>
    have h := threshold_lt_succ hk j
    omega

/-- First level above the largest count on a word of length N. -/
noncomputable def levels (k N : ℕ) (hk : 2 ≤ k) : ℕ :=
  Nat.find (show ∃ j, N < threshold k j from ⟨N, threshold_grows hk N⟩)

theorem threshold_levels {k N : ℕ} (hk : 2 ≤ k) :
    N < threshold k (levels k N hk) := Nat.find_spec (show ∃ i, N < threshold k i from ⟨N, threshold_grows hk N⟩)

theorem threshold_before_levels {k N j : ℕ} (hk : 2 ≤ k) (hj : j < levels k N hk) :
    threshold k j ≤ N := by
  have h := Nat.find_min (show ∃ i, N < threshold k i from ⟨N, threshold_grows hk N⟩) hj
  omega

theorem levels_mono {k x N : ℕ} (hk : 2 ≤ k) (hx : x ≤ N) :
    levels k x hk ≤ levels k N hk := by
  apply Nat.find_min'
  exact lt_of_le_of_lt hx (threshold_levels hk)

theorem has_level {k x N : ℕ} (hk : 2 ≤ k) (hx : 0 < x) (hN : x ≤ N) :
    ∃ j : Fin (levels k N hk), threshold k j ≤ x ∧ x < threshold k (j+1 : ℕ) := by
  let J := levels k x hk
  have hgt : x < threshold k J := threshold_levels hk
  have hJ : J ≠ 0 := by
    intro h
    rw [h] at hgt
    simp [threshold] at hgt
    omega
  have hJN : J ≤ levels k N hk := levels_mono hk hN
  have hprev : J-1 < J := by omega
  refine ⟨⟨J-1, by omega⟩, threshold_before_levels hk hprev, ?_⟩
  change x < threshold k (J-1+1)
  simpa [show J-1+1 = J by omega] using hgt

/-- First hitting time on the interval [0,N]. -/
def Reaches (F : CountPath) (N T : ℕ) : Prop :=
  ∃ t : ℕ, t ≤ N ∧ T ≤ F.count t

noncomputable def hit {F : CountPath} {N T : ℕ} (h : Reaches F N T) : ℕ :=
  Nat.find h

theorem hit_spec {F : CountPath} {N T : ℕ} (h : Reaches F N T) :
    hit h ≤ N ∧ T ≤ F.count (hit h) :=
  Nat.find_spec h

theorem hit_min {F : CountPath} {N T t : ℕ} (h : Reaches F N T)
    (ht : t ≤ N) (hT : T ≤ F.count t) : hit h ≤ t :=
  Nat.find_min' h ⟨ht,hT⟩

noncomputable def tag (F : CountPath) (N T d : ℕ) : Option (Fin (N / d + 1)) := by
  classical
  exact if h : Reaches F N T then
      some ⟨hit h / d, Nat.lt_succ_of_le (Nat.div_le_div_right (hit_spec h).1)⟩
    else none

theorem same_bucket {x y d : ℕ} (hd : 0 < d) (hxy : x / d = y / d) :
    y ≤ x + (d-1) := by
  have hx := Nat.mod_add_div x d
  have hy := Nat.mod_add_div y d
  have hy' := Nat.mod_lt y hd
  rw [hxy] at hx
  omega

theorem count_lower_of_tag_eq {F G : CountPath} {N t T d : ℕ} (hd : 0 < d)
    (h : tag F N T d = tag G N T d) (ht : t ≤ N) (hT : T ≤ F.count t) :
    T - (d - 1) ≤ G.count t := by
  classical
  have hf : Reaches F N T := ⟨t,ht,hT⟩
  have hg : Reaches G N T := by
    by_contra hn
    simp [tag,hf,hn] at h
  have hs : hit hf / d = hit hg / d := by
    simpa [tag,hf,hg] using h
  have hdist := same_bucket hd hs
  have hfirst := hit_min hf ht hT
  have hval := (hit_spec hg).2
  by_cases hb : hit hg ≤ t
  · have hmono := G.mono hb
    omega
  · have hstep := G.step (s := t) (t := hit hg) (by omega)
    omega

abbrev Code (k N : ℕ) (hk : 2 ≤ k) :=
  (j : Fin (levels k N hk)) → Option (Fin (N / width k j + 1))

noncomputable def code (F : CountPath) (k N : ℕ) (hk : 2 ≤ k) : Code k N hk :=
  fun j => tag F N (threshold k j) (width k j)

theorem count_le_twice_of_code_eq {F G : CountPath} {k N t : ℕ} (hk : 2 ≤ k)
    (ht : t ≤ N) (hF : F.count t ≤ N) (hcode : code F k N hk = code G k N hk) :
    F.count t ≤ 2 * G.count t := by
  by_cases hp : 0 < F.count t
  · obtain ⟨j,hlo,hhi⟩ := has_level hk hp hF
    have htag := congrFun hcode j
    have hbound := count_lower_of_tag_eq (d := width k j)
      (by simp [width]) htag ht hlo
    change F.count t < 2 * (threshold k j - threshold k j / k) + 1 at hhi
    simp [width] at hbound
    omega
  · omega

theorem card_code (k N : ℕ) (hk : 2 ≤ k) :
    Fintype.card (Code k N hk) =
      ∏ j : Fin (levels k N hk), (N / width k j + 2) := by
  classical
  simp [Code, Fintype.card_pi, Nat.add_assoc]

open OMA.S_mo_215343

def bit {n : ℕ} (w : Word n) (t : ℕ) : ℕ :=
  if ht : t < 2*n-1 then if w ⟨t,ht⟩ then 1 else 0 else 0

theorem bit_le_one {n : ℕ} (w : Word n) (t : ℕ) : bit w t ≤ 1 := by
  unfold bit
  split
  · split <;> decide
  · decide

def prefixOnes {n : ℕ} (w : Word n) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, bit w i

theorem prefix_bounds {n : ℕ} (w : Word n) {s t : ℕ} (hst : s ≤ t) :
    prefixOnes w s ≤ prefixOnes w t ∧ prefixOnes w t ≤ prefixOnes w s + (t-s) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have hstep : prefixOnes w (t+1) = prefixOnes w t + bit w t := Finset.sum_range_succ _ t
    have hbit := bit_le_one w t
    omega

def leftPath {n : ℕ} (w : Word n) : CountPath where
  count t := prefixOnes w n - prefixOnes w (n-t)
  mono := by
    intro s t hst
    have h := (prefix_bounds w (s := n-t) (t := n-s) (by omega)).1
    dsimp only
    omega
  step := by
    intro s t hst
    have h := prefix_bounds w (s := n-t) (t := n-s) (by omega)
    have h' := (prefix_bounds w (s := n-s) (t := n) (by omega)).1
    omega

def rightPath {n : ℕ} (w : Word n) : CountPath where
  count t := prefixOnes w (n+t) - prefixOnes w n
  mono := by
    intro s t hst
    have h := (prefix_bounds w (s := n+s) (t := n+t) (by omega)).1
    dsimp only
    omega
  step := by
    intro s t hst
    have h := prefix_bounds w (s := n+s) (t := n+t) (by omega)
    have h' := (prefix_bounds w (s := n) (t := n+s) (by omega)).1
    omega

theorem left_le {n : ℕ} (w : Word n) (t : ℕ) : (leftPath w).count t ≤ t := by
  have h := (prefix_bounds w (s := n-t) (t := n) (by omega)).2
  change prefixOnes w n - prefixOnes w (n-t) ≤ t
  omega

theorem right_le {n : ℕ} (w : Word n) (t : ℕ) : (rightPath w).count t ≤ t := by
  have h := (prefix_bounds w (s := n) (t := n+t) (by omega)).2
  change prefixOnes w (n+t) - prefixOnes w n ≤ t
  omega

theorem prefix_window {n : ℕ} (w : Word n) (i : Fin n) :
    prefixOnes w (i+n) = prefixOnes w i + windowCount w i := by
  classical
  unfold prefixOnes
  rw [Finset.sum_range_add]
  congr 1
  rw [Finset.sum_range]
  unfold windowCount
  let p := fun j : Fin n => w ⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩ = true
  calc
    _ = ∑ j : Fin n, if p j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      have hi := i.isLt
      have hj := j.isLt
      simp [p,bit,show (i:ℕ)+(j:ℕ)<2*n-1 by omega]
    _ = _ := by simp [p, Finset.sum_boole]

theorem window_as_paths {n : ℕ} (w : Word n) (i : Fin n) :
    windowCount w i = (leftPath w).count (n-i.val) + (rightPath w).count i.val := by
  have hc := prefix_window w i
  have hi := i.isLt
  have hlow := (prefix_bounds w (s := i.val) (t := n) (by omega)).1
  have hhigh := (prefix_bounds w (s := n) (t := n+i.val) (by omega)).1
  rw [Nat.add_comm i.val n] at hc
  change windowCount w i =
    prefixOnes w n - prefixOnes w (n-(n-i.val)) + (prefixOnes w (n+i.val) - prefixOnes w n)
  rw [show n-(n-i.val)=i.val by omega]
  omega

noncomputable def wordCode {n : ℕ} (w : Word n) (k : ℕ) (hk : 2 ≤ k) :
    Code k n hk × Code k n hk := (code (leftPath w) k n hk, code (rightPath w) k n hk)

theorem match_of_wordCode_eq {n k : ℕ} (hk : 2 ≤ k) {u v : Word n}
    (h : wordCode u k hk = wordCode v k hk) : Match u v := by
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  intro i
  have hi := Nat.le_of_lt i.isLt
  have hi' : n-i.val ≤ n := Nat.sub_le _ _
  have hl1 := count_le_twice_of_code_eq hk hi' ((left_le u _).trans hi') hl
  have hl2 := count_le_twice_of_code_eq hk hi' ((left_le v _).trans hi') hl.symm
  have hr1 := count_le_twice_of_code_eq hk hi ((right_le u _).trans hi) hr
  have hr2 := count_le_twice_of_code_eq hk hi ((right_le v _).trans hi) hr.symm
  rw [window_as_paths,window_as_paths]
  omega

theorem maxSize_le_code_product (n k : ℕ) (hk : 2 ≤ k) :
    maxSize n ≤ (∏ j : Fin (levels k n hk), (n / width k j + 2)) ^ 2 := by
  classical
  unfold maxSize
  apply Finset.sup_le
  intro S hS
  have hInd : Independent S := (Finset.mem_filter.mp hS).2
  have hinj : Set.InjOn (fun w : Word n => wordCode w k hk) (S : Set (Word n)) := by
    intro u hu v hv h
    by_contra hne
    exact hInd u hu v hv hne (match_of_wordCode_eq hk h)
  calc
    S.card = (S.image (fun w : Word n => wordCode w k hk)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Code k n hk × Code k n hk) := Finset.card_le_univ _
    _ = _ := by rw [Fintype.card_prod, card_code, pow_two]

theorem threshold_geom {b : ℝ} {k : ℕ} (hk : 2 ≤ k) (hb : 0 ≤ b)
    (hbk : b * k ≤ 2 * ((k : ℝ)-1)) (j : ℕ) :
    b ^ j ≤ (threshold k j : ℝ) := by
  induction j with
  | zero => simp [threshold]
  | succ j ih =>
    let t := threshold k j
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hq : (t / k : ℕ) * k ≤ t := Nat.div_mul_le_self _ _
    have hq' : ((t / k : ℕ) : ℝ) * k ≤ t := by exact_mod_cast hq
    have hsub : t/k ≤ t := Nat.div_le_self _ _
    have hstep : (t : ℝ) * b ≤ 2 * (t - ((t / k : ℕ) : ℝ)) := by
      apply le_of_mul_le_mul_right (a := (k : ℝ)) _ hkpos
      have h := mul_le_mul_of_nonneg_left hbk (Nat.cast_nonneg t)
      nlinarith
    rw [pow_succ]
    calc
      _ ≤ (t : ℝ) * b := mul_le_mul_of_nonneg_right ih hb
      _ ≤ _ := by
        change (t : ℝ)*b ≤ ((2*(t-t/k)+1 : ℕ) : ℝ)
        push_cast [Nat.cast_sub hsub]
        linarith

theorem degree_times_threshold_le {k n j : ℕ} (hk : 2 ≤ k) (hT : threshold k j ≤ n) :
    (n / width k j + 2) * threshold k j ≤ (k + 2)*n := by
  let t := threshold k j
  let d := width k j
  have hdiv : t % k + k * (t / k) = t := Nat.mod_add_div _ _
  have hmod : t % k < k := Nat.mod_lt _ (by omega)
  have hwidth : t ≤ k*d := by
    change t ≤ k * (t / k + 1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hprod : (n / d)*t ≤ k*n := calc
    _ ≤ (n/d)*(k*d) := Nat.mul_le_mul_left _ hwidth
    _ = k * ((n/d)*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self n d)
  change (n/d + 2)*t ≤ (k+2)*n
  simp only [Nat.add_mul]
  omega

theorem degree_log_le {b : ℝ} {k n j : ℕ} (hk : 2 ≤ k)
    (hb : 1 < b) (hbk : b * k ≤ 2 * ((k : ℝ)-1))
    (hT : threshold k j ≤ n) :
    Real.log ((n / width k j + 2 : ℕ) : ℝ) ≤
      Real.log (((k+2)*n : ℕ) : ℝ) - (j : ℝ)*Real.log b := by
  let d : ℕ := n / width k j + 2
  have hd : 0 < d := Nat.succ_pos _
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hbpos : 0 < b := by linarith
  have hh := threshold_geom hk hbpos.le hbk j
  have hproduct : (d : ℝ)*(threshold k j : ℝ) ≤ (((k+2)*n : ℕ) : ℝ) := by
    exact_mod_cast degree_times_threshold_le hk hT
  have hle := (mul_le_mul_of_nonneg_left hh hdR.le).trans hproduct
  have hlog := Real.log_le_log (mul_pos hdR (pow_pos hbpos j)) hle
  rw [Real.log_mul hdR.ne' (pow_pos hbpos j).ne', Real.log_pow] at hlog
  change Real.log (d : ℝ) ≤ _
  linarith

def codeProduct (k n J : ℕ) : ℕ :=
  ∏ j ∈ Finset.range J, (n / width k j + 2)

theorem codeProduct_pos (k n J : ℕ) : 0 < codeProduct k n J := by
  exact Finset.prod_pos (fun _ _ => Nat.succ_pos _)

theorem codeProduct_log_le {b : ℝ} {k n : ℕ} (hk : 2 ≤ k) (hb : 1 < b)
    (hbk : b * k ≤ 2 * ((k : ℝ)-1)) (J : ℕ)
    (hJ : ∀ j, j < J → threshold k j ≤ n) :
    Real.log (codeProduct k n J : ℝ) ≤
    (J : ℝ)*Real.log (((k+2)*n : ℕ) : ℝ) -
      (J : ℝ)*((J : ℝ)-1)*Real.log b/2 := by
  induction J with
  | zero => simp [codeProduct]
  | succ J ih =>
    have hprev := ih (fun j hj => hJ j (by omega))
    have hlast := degree_log_le hk hb hbk (hJ J (by omega))
    have hprevPos : (0:ℝ) < codeProduct k n J := by exact_mod_cast codeProduct_pos k n J
    have hlastPos : (0:ℝ) < ((n / width k J + 2 : ℕ) : ℝ) := by positivity
    have hprod : codeProduct k n (J+1) = codeProduct k n J * (n / width k J + 2) :=
      Finset.prod_range_succ _ _
    rw [hprod,Nat.cast_mul,Real.log_mul hprevPos.ne' hlastPos.ne']
    push_cast at hprev hlast ⊢
    linarith

theorem maxSize_log_square {b : ℝ} {k n : ℕ} (hk : 2 ≤ k) (hb : 1 < b)
    (hbk : b * k ≤ 2 * ((k : ℝ)-1)) :
    Real.log (maxSize n : ℝ) * Real.log b ≤
      (Real.log (((k+2)*n : ℕ) : ℝ) + Real.log b / 2)^2 := by
  let J := levels k n hk
  let P := codeProduct k n J
  let L := Real.log (((k+2)*n : ℕ) : ℝ)
  let a := Real.log b
  have ha : 0 < a := Real.log_pos hb
  have hP : (0 : ℝ) < P := by exact_mod_cast codeProduct_pos k n J
  have hN : maxSize n ≤ P^2 := by
    simpa [P,J,codeProduct,Finset.sum_range,Finset.prod_range] using maxSize_le_code_product n k hk
  have hlogP : Real.log (P : ℝ) ≤ J*L - (J:ℝ)*((J:ℝ)-1)*a/2 :=
    codeProduct_log_le hk hb hbk _ (fun _ h => threshold_before_levels hk h)
  by_cases hzero : maxSize n = 0
  · rw [hzero]
    simp only [Nat.cast_zero,Real.log_zero,zero_mul]
    exact sq_nonneg _
  have hm : (0 : ℝ) < maxSize n := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hNR : (maxSize n : ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast hN
  have hlog := Real.log_le_log hm hNR
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hcombine : Real.log (maxSize n : ℝ) ≤ 2*((J:ℝ)*L-(J:ℝ)*((J:ℝ)-1)*a/2) := by
    linarith
  have hfinal := mul_le_mul_of_nonneg_right hcombine ha.le
  change Real.log (maxSize n : ℝ)*a ≤ (L+a/2)^2
  nlinarith [sq_nonneg (L+a/2-(J:ℝ)*a)]

theorem normalized_le {b : ℝ} {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hb : 1 < b)
    (hbk : b * k ≤ 2 * ((k : ℝ)-1)) :
    Real.logb 2 (maxSize n : ℝ) / (Real.logb 2 (n : ℝ))^2 ≤
      Real.log 2 / Real.log b *
      (1 + (Real.log ((k : ℝ)+2) + Real.log b/2) / Real.log (n : ℝ))^2 := by
  let x := Real.log (n : ℝ)
  let y := Real.log 2
  let z := Real.log (maxSize n : ℝ)
  let a := Real.log b
  let c := Real.log ((k : ℝ)+2) + a/2
  have hx : 0 < x := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hy : 0 < y := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.log_pos hb
  have hmul := maxSize_log_square hk (n := n) hb hbk
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  push_cast at hmul
  rw [Real.log_mul (by positivity : (k : ℝ)+2 ≠ 0) hnpos.ne'] at hmul
  have hz : z ≤ (x+c)^2/a := by
    apply (le_div_iff₀ ha).mpr
    dsimp [z,a,x,c]
    linarith
  change (z/y)/(x/y)^2 ≤ y/a*(1+c/x)^2
  calc
    _ = z*y/x^2 := by field_simp [hy.ne',hx.ne']
    _ ≤ (((x+c)^2/a)*y)/x^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz hy.le) (sq_nonneg _)
    _ = _ := by field_simp [ha.ne',hx.ne']

open Filter Topology

theorem eventually_lt_one_add (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (maxSize n : ℝ) / (Real.logb 2 (n : ℝ))^2 < 1 + ε := by
  let b := Real.exp (Real.log 2 / (1+ε/2))
  have htwo : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 1+ε/2 := by linarith
  have hb : 1 < b := (Real.one_lt_exp_iff).mpr (div_pos htwo hden)
  have hlogb : Real.log b = Real.log 2 / (1+ε/2) := Real.log_exp _
  have hlt : b < 2 := by
    rw [← Real.log_lt_log_iff (by linarith : 0 < b) (by norm_num : (0:ℝ)<2),
      hlogb, div_lt_iff₀ hden]
    nlinarith
  obtain ⟨k,hk⟩ := exists_nat_ge (max (2:ℝ) (2/(2-b)))
  have hk2 : 2 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk)
  have hbk : b*(k:ℝ) ≤ 2*((k:ℝ)-1) := by
    have h := (div_le_iff₀ (by linarith : 0 < 2-b)).mp ((le_max_right _ _).trans hk)
    linarith
  let c := Real.log ((k:ℝ)+2) + Real.log b/2
  have hlim : Tendsto (fun n : ℕ => c / Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim2 : Tendsto (fun n : ℕ => Real.log 2 / Real.log b *
      (1+c/Real.log (n:ℝ))^2) atTop (𝓝 (Real.log 2 / Real.log b)) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.log 2 / Real.log b) atTop _).mul
       (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add hlim).pow 2))
  have hratio : Real.log 2 / Real.log b = 1+ε/2 := by
    rw [hlogb]
    field_simp [htwo.ne',hden.ne']
  have hlimlt := hlim2.eventually_lt_const (show Real.log 2 / Real.log b < 1+ε by
    rw [hratio]; linarith)
  filter_upwards [hlimlt, eventually_ge_atTop (2:ℕ)] with n h hn
  exact (normalized_le hk2 hn hb hbk).trans_lt h

end MO215343.Upper

theorem OMA.solution : type_of% @OMA.S_mo_215343.main := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact OMA.S_mo_215343.Lower.asymptotic_lower ha
  · intro b hb
    have he : 0 < b - 1 := by linarith
    simpa only [show 1 + (b - 1) = b by ring] using
      MO215343.Upper.eventually_lt_one_add (b - 1) he
