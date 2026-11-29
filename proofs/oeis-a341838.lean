import OMAStatements.S_oeis_a341838

namespace OMA.A341838Proof
open Finset S_oeis_a341838

private noncomputable def cost (k : ℕ) : ℝ := k * Real.log k

private theorem count_sum {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ) :
    ∑ v ∈ range n, cnt σ v * f v = ∑ j : Fin n, f (diff σ j) := by
  have h := sum_fiberwise_of_maps_to (s := univ) (t := range n) (g := diff σ)
    (fun j _ => mem_range.mpr (Nat.mod_lt _ hn)) (fun j => f (diff σ j))
  rw [← h]
  apply sum_congr rfl
  intro v hv
  rw [cnt, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]

private theorem count_total {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    ∑ v ∈ range n, cnt σ v = n := by
  simpa using count_sum hn σ (fun _ => 1)

private theorem entropy_eq {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    entropy σ = Real.log n - (∑ v ∈ range n, cost (cnt σ v)) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp (k : ℕ) :
      Real.negMulLog ((k : ℝ) / n) = (k * Real.log n - cost k) / n := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [cost]
    rw [Real.negMulLog, Real.log_div (by exact_mod_cast hk) hn', cost]
    ring
  unfold entropy
  simp_rw [hp, ← sum_div, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, count_total hn σ]
  field_simp

private theorem count_zero {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    cnt σ 0 = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hz := (mem_filter.mp hj).2
  unfold diff at hz
  have hj' := j.isLt
  have ha := (σ j).isLt
  have hb := (σ (finRotate n j)).isLt
  have he : (σ (finRotate n j)).val = (σ j).val := by
    by_cases h : (σ (finRotate n j)).val + n - (σ j).val < n
    · rw [Nat.mod_eq_of_lt h] at hz
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hz
      omega
  have he' := congrArg Fin.val (σ.injective (Fin.ext he))
  let : NeZero n := ⟨by omega⟩
  rw [finRotate_apply] at he'
  have h1 : (1 : Fin n).val = 1 % n := rfl
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : 1 < n)] at he'
  rcases lt_or_ge (j.val + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h] at he'
    omega
  · rw [show j.val + 1 = n by omega, Nat.mod_self] at he'
    omega

private theorem diff_sum_mod {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∑ j : Fin n, diff σ j) % n = 0 := by
  have h (j : Fin n) : diff σ j + (σ j).val ≡ (σ (finRotate n j)).val [MOD n] := by
    have hlt := (σ j).isLt
    have he : (σ (finRotate n j)).val + n - (σ j).val + (σ j).val =
        (σ (finRotate n j)).val + n := by omega
    calc
      _ ≡ ((σ (finRotate n j)).val + n - (σ j).val) + (σ j).val [MOD n] :=
        (Nat.mod_modEq ..).add_right _
      _ ≡ _ [MOD n] := by rw [he]; exact Nat.add_mod_right _ _
  have hh := Nat.ModEq.sum (s := (univ : Finset (Fin n))) (fun j _ => h j)
  rw [sum_add_distrib, Equiv.sum_comp (finRotate n) (fun j => (σ j).val)] at hh
  have hh' : (∑ j : Fin n, diff σ j) + (∑ j : Fin n, (σ j).val) ≡
      0 + (∑ j : Fin n, (σ j).val) [MOD n] := by
    simpa only [zero_add] using hh
  simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' _ hh'

private theorem penalty (k : ℕ) : ((k - 1 : ℕ) : ℝ) * Real.log 4 ≤ cost k := by
  rcases k with _ | _ | _ | _ | k
  · simp [cost]
  · simp [cost]
  · have h := Real.log_pow (2 : ℝ) 2
    norm_num [cost] at *
    linarith
  · have h := Real.log_le_log (show (0 : ℝ) < 4 ^ 2 by norm_num)
      (show (4 : ℝ) ^ 2 ≤ 3 ^ 3 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num [cost] at *
    exact h
  · have h : (4 : ℝ) ≤ (k + 4 : ℕ) := by norm_cast; omega
    have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h
    apply le_trans (mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num)))
      (mul_le_mul_of_nonneg_left h' (by positivity))
    exact_mod_cast Nat.sub_le (k + 4) 1

private theorem excess {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (∑ v ∈ range n, (cnt σ v - 1)) + #((range n).filter (fun v => 0 < cnt σ v)) = n := by
  rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  trans ∑ v ∈ range n, cnt σ v
  swap
  · exact count_total (by omega) σ
  apply sum_congr rfl
  intro v _
  split <;> omega

private theorem support_bound {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    #((range n).filter (fun v => 0 < cnt σ v)) ≤ n - 1 := by
  have hsub : (range n).filter (fun v => 0 < cnt σ v) ⊆ (range n).erase 0 := by
    intro v hv
    obtain ⟨hv, hpos⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨by rintro rfl; simp [count_zero (by omega) σ] at hpos, hv⟩
  simpa [card_erase_of_mem (mem_range.mpr (by omega : 0 < n))] using card_le_card hsub

-- If every nonzero difference occurs at odd size, one occurs twice. The sum
-- of all nonzero residues is zero modulo the size, so the extra residue is impossible.
private theorem odd_support_bound {m : ℕ} (hm : 2 ≤ m) (σ : Equiv.Perm (Fin (2 * m + 1))) :
    #((range (2 * m + 1)).filter (fun v => 0 < cnt σ v)) ≤ 2 * m - 1 := by
  let n := 2 * m + 1
  let s := (range n).filter (fun v => 0 < cnt σ v)
  have hz : 0 ∈ range n := mem_range.mpr (by dsimp [n]; omega)
  have hc := support_bound (by omega : 4 ≤ 2 * m + 1) σ
  change #s ≤ n - 1 at hc
  by_contra! hh
  change 2 * m - 1 < #s at hh
  have hs : s = (range n).erase 0 := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨hv, hp⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨by rintro rfl; simp [count_zero (by omega) σ] at hp, hv⟩
    · rw [card_erase_of_mem hz, card_range]
      dsimp [n] at *
      omega
  have he := excess (by omega : 2 ≤ 2 * m + 1) σ
  change (∑ v ∈ range n, (cnt σ v - 1)) + #s = n at he
  rw [hs, card_erase_of_mem hz, card_range] at he
  have hsum : ∑ v ∈ range n, (cnt σ v - 1) = 1 := by dsimp [n] at *; omega
  obtain ⟨a, ha, hpa⟩ : ∃ a ∈ range n, 0 < cnt σ a - 1 := by
    by_contra! h
    have hz' : ∑ v ∈ range n, (cnt σ v - 1) = 0 :=
      sum_eq_zero (fun v hv => by have := h v hv; omega)
    omega
  have hca : cnt σ a = 2 := by
    have hle := single_le_sum (f := fun v => cnt σ v - 1) (fun _ _ => Nat.zero_le _) ha
    omega
  have han : a ≠ 0 := by rintro rfl; rw [count_zero (by omega) σ] at hca; omega
  have hrest : ∀ v ∈ (range n).erase a, cnt σ v - 1 = 0 := by
    have he' := sum_erase_add (range n) (fun v => cnt σ v - 1) ha
    have hzero : ∑ v ∈ (range n).erase a, (cnt σ v - 1) = 0 := by omega
    intro v hv
    have := single_le_sum (f := fun v => cnt σ v - 1) (fun _ _ => Nat.zero_le _) hv
    omega
  have hw : ∑ v ∈ range n, cnt σ v * v = (∑ v ∈ range n, v) + a := by
    rw [← sum_erase_add (range n) (fun v => cnt σ v * v) ha,
      ← sum_erase_add (range n) (fun v => v) ha, hca]
    have hi : ∑ v ∈ (range n).erase a, cnt σ v * v = ∑ v ∈ (range n).erase a, v := by
      apply sum_congr rfl
      intro v hv
      by_cases hv0 : v = 0
      · simp [hv0]
      have hmem : v ∈ s := hs.symm ▸ mem_erase.mpr ⟨hv0, (mem_erase.mp hv).2⟩
      have hp := (mem_filter.mp hmem).2
      have hle := hrest v hv
      rw [show cnt σ v = 1 by omega, one_mul]
    rw [hi]
    omega
  rw [count_sum (by omega) σ (fun v => v), sum_range_id] at hw
  have hw' : ∑ j : Fin n, diff σ j = n * m + a := by
    have hprod : n * (n - 1) = (n*m)*2 := by
      rw [show n - 1 = 2 * m by dsimp [n]]
      ring
    rw [hprod, Nat.mul_div_cancel _ (by decide : 0 < 2)] at hw
    exact hw
  have hmod := diff_sum_mod σ
  change (∑ j : Fin n, diff σ j) % n = 0 at hmod
  rw [hw', Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp ha)] at hmod
  exact han hmod

private theorem cost_lower {n k : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hs : #((range n).filter (fun v => 0 < cnt σ v)) ≤ n - k) (hk : k ≤ n) :
    (k : ℝ) * Real.log 4 ≤ ∑ v ∈ range n, cost (cnt σ v) := by
  have he := excess hn σ
  have hle : k ≤ ∑ v ∈ range n, (cnt σ v - 1) := by omega
  calc
    _ ≤ (↑(∑ v ∈ range n, (cnt σ v - 1)) : ℝ) * Real.log 4 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Real.log_nonneg (by norm_num))
    _ ≤ _ := by rw [Nat.cast_sum, sum_mul]; exact sum_le_sum (fun v _ => penalty (cnt σ v))

private def zig (n j : ℕ) : ℕ := if j % 2 = 0 then j / 2 else n - 1 - j / 2

private theorem zig_lt {n j : ℕ} (hj : j < n) : zig n j < n := by
  unfold zig
  split <;> omega

private theorem zig_inj {n i j : ℕ} (hi : i < n) (hj : j < n)
    (h : zig n i = zig n j) : i = j := by
  unfold zig at h
  split at h <;> split at h <;> omega

private noncomputable def permOf {n : ℕ} (f : ℕ → ℕ) (hf : ∀ j < n, f j < n)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun j : Fin n => ⟨f j.val, hf j.val j.isLt⟩)
    (Finite.injective_iff_bijective.mp fun i j h =>
      Fin.ext (hi _ _ i.isLt j.isLt (congrArg Fin.val h)))

private theorem rotate_val {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (finRotate n j).val = if j.val+1 < n then j.val+1 else 0 := by
  let : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add]
  have h1 : (1 : Fin n).val = 1 % n := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega : 1 < n)]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show j.val + 1 = n by have := j.isLt; omega, Nat.mod_self]

private theorem diff_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    diff σ j = if (σ j).val ≤ (σ (finRotate n j)).val then
      (σ (finRotate n j)).val - (σ j).val else n - ((σ j).val - (σ (finRotate n j)).val) := by
  have ha := (σ j).isLt
  have hb := (σ (finRotate n j)).isLt
  unfold diff
  split
  · rw [show (σ (finRotate n j)).val + n - (σ j).val =
        (σ (finRotate n j)).val - (σ j).val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem cnt_from_label {n : ℕ} (σ : Equiv.Perm (Fin n)) (label : Equiv.Perm (Fin n))
    (g : ℕ → ℕ) (h : ∀ j, diff σ j = g (label j).val) (v : ℕ) :
    cnt σ v = #(univ.filter fun j : Fin n => g j.val = v) := by
  simp only [cnt, h, card_eq_sum_ones, sum_filter]
  exact Equiv.sum_comp label (fun j => if g j.val = v then 1 else 0)

private theorem hsingle {n : ℕ} (k : ℕ) (hk : k < n) (P : Prop) [Decidable P] :
    (∑ j : Fin n, if j.val = k ∧ P then 1 else 0) = if P then 1 else 0 := by
  classical
  rw [sum_eq_single (⟨k, hk⟩ : Fin n)]
  · simp
  · intro j hj hne
    simp [show j.val ≠ k by intro he; exact hne (Fin.ext he)]
  · simp

private theorem cnt_from_correction {n : ℕ} (σ : Equiv.Perm (Fin n))
    (label : Equiv.Perm (Fin n)) (a b c : ℕ)
    (h : ∀ j, diff σ j = if (label j).val = a then b else (label j).val)
    (ha : a < n) (hv : c < n) :
    cnt σ c = (if c = a then 0 else 1) + (if c = b then 1 else 0) := by
  rw [cnt_from_label σ label (fun k => if k = a then b else k) h]
  have hpoint (j : Fin n) :
      (if (if j.val = a then b else j.val) = c then 1 else 0) =
        (if j.val = c ∧ c ≠ a then 1 else 0) + (if j.val = a ∧ b = c then 1 else 0) := by
    split_ifs <;> omega
  simp only [card_eq_sum_ones, sum_filter, hpoint, sum_add_distrib]
  rw [hsingle c hv, hsingle a ha]
  split_ifs <;> omega

-- At even size the zigzag has each nonzero difference once before the closing
-- edge. Label that final edge by zero and then replace its label by the true difference.
private def evenLabel (m j : ℕ) : ℕ :=
  if j + 1 = 2 * m then 0 else if j % 2 = 0 then 2 * m - 1-j else j + 1

private theorem even_exists {m : ℕ} (hm : 2 ≤ m) :
    ∃ σ : Equiv.Perm (Fin (2 * m)), ∑ v ∈ range (2 * m), cost (cnt σ v) = Real.log 4 := by
  let σ := permOf (n := 2 * m) (zig (2 * m)) (fun _ h => zig_lt h) (fun _ _ => zig_inj)
  let label := permOf (n := 2 * m) (evenLabel m)
    (by intro j hj; unfold evenLabel; split_ifs <;> omega)
    (by intro i j hi hj h; unfold evenLabel at h; split_ifs at h <;> omega)
  have hd (j : Fin (2 * m)) : diff σ j = if (label j).val = 0 then m else (label j).val := by
    rw [diff_val]
    change (if zig (2 * m) j.val ≤ zig (2 * m) (finRotate (2 * m) j).val then
      zig (2 * m) (finRotate (2 * m) j).val - zig (2 * m) j.val
      else 2 * m - (zig (2 * m) j.val - zig (2 * m) (finRotate (2 * m) j).val)) =
        if evenLabel m j.val = 0 then m else evenLabel m j.val
    rw [rotate_val (by omega)]
    have hj := j.isLt
    unfold evenLabel zig
    split_ifs <;> (first | contradiction | omega)
  refine ⟨σ, ?_⟩
  rw [sum_eq_single m]
  · rw [cnt_from_correction σ label 0 m m hd (by omega) (by omega)]
    have h := Real.log_pow (2 : ℝ) 2
    norm_num [show m ≠ 0 by omega, cost] at *
    exact h.symm
  · intro v hv hne
    rw [cnt_from_correction σ label 0 m v hd (by omega) (mem_range.mp hv)]
    rw [if_neg hne, add_zero]
    split <;> simp [cost]
  · simp [show m < 2 * m by omega]

-- Follow a zigzag through the lower interval and its translated reversal through
-- the upper interval. Insert the middle value m between 0 and m - 1.
private def oddValue (m j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then m else
    if j ≤ m then zig m (j - 1) else m + 1+zig m (2 * m - j)

private theorem oddValue_lt {m j : ℕ} (hm : 2 ≤ m) (hj : j < 2 * m + 1) :
    oddValue m j < 2 * m + 1 := by
  unfold oddValue
  split_ifs
  · omega
  · omega
  · have := zig_lt (n := m) (j := j - 1) (by omega)
    omega
  · have := zig_lt (n := m) (j := 2 * m - j) (by omega)
    omega

private theorem oddValue_inj {m i j : ℕ} (hm : 2 ≤ m) (hi : i < 2 * m + 1) (hj : j < 2 * m + 1)
    (h : oddValue m i = oddValue m j) : i = j := by
  have hzero (k : ℕ) (hk : 2 ≤ k) (hle : k ≤ m) : 0 < zig m (k-1) := by
    have h := zig_inj (n := m) (i := k-1) (j := 0) (by omega) (by omega)
    rw [show zig m 0 = 0 by simp [zig]] at h
    by_contra! hh
    have := h (by omega)
    omega
  have hlt (k : ℕ) (h₁ : 2 ≤ k) (h₂ : k ≤ m) : zig m (k-1) < m := zig_lt (by omega)
  have hinj (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hk' : k ≤ m) (hl' : l ≤ m)
      (he : zig m (k-1) = zig m (l-1)) : k = l := by
    have := zig_inj (by omega : k-1 < m) (by omega : l-1 < m) he
    omega
  have hinj' (k l : ℕ) (hk : m < k) (hl : m < l) (hk' : k ≤ 2 * m) (hl' : l ≤ 2 * m)
      (he : m + 1+zig m (2 * m-k) = m + 1+zig m (2 * m-l)) : k = l := by
    have := zig_inj (by omega : 2 * m-k < m) (by omega : 2 * m-l < m) (by omega :
      zig m (2 * m-k) = zig m (2 * m-l))
    omega
  unfold oddValue at h
  split_ifs at h <;>
    first | solve | omega | exact hinj i j (by omega) (by omega) (by omega) (by omega) h |
      exact hinj' i j (by omega) (by omega) (by omega) (by omega) h |
      (have := hzero i (by omega) (by omega); omega) |
      (have := hzero j (by omega) (by omega); omega) |
      (have := hlt i (by omega) (by omega); omega) |
      (have := hlt j (by omega) (by omega); omega)

-- Before insertion the two paths and the bridges give every nonzero difference.
-- The two new edge slots are labeled by the removed difference m - 1 and by zero.
private def oddLabel (m j : ℕ) : ℕ :=
  if j = 0 then m - 1 else if j = 1 then 0 else if j < m then
    if (j - 1) % 2 = 0 then m - j else 2 * m + 1-(m - j)
  else if j = m then m + 1 else if j < 2 * m then
    if (2 * m - j - 1) % 2 = 0 then 2 * m + 1-(j - m) else j - m
  else m

private theorem oddLabel_lt {m j : ℕ} (hm : 2 ≤ m) (_hj : j < 2 * m + 1) :
    oddLabel m j < 2 * m + 1 := by
  unfold oddLabel
  split_ifs <;> omega

private theorem oddLabel_inj {m i j : ℕ} (hm : 2 ≤ m) (hi : i < 2 * m + 1) (hj : j < 2 * m + 1)
    (h : oddLabel m i = oddLabel m j) : i = j := by
  unfold oddLabel at h
  split_ifs at h <;> omega

private def oddCorrection (m k : ℕ) : ℕ :=
  if k = 0 then 2 * m else if k = m - 1 then m else k

private theorem odd_diff_arithmetic {m j : ℕ} (hm : 2 ≤ m) (hj : j < 2 * m + 1) :
    let k := if j + 1 < 2 * m + 1 then j + 1 else 0
    (if oddValue m j ≤ oddValue m k then oddValue m k - oddValue m j
      else 2 * m + 1-(oddValue m j-oddValue m k)) = oddCorrection m (oddLabel m j) := by
  by_cases h₀ : j = 0
  · subst j
    simp [oddValue, oddCorrection, oddLabel, show 1 < 2 * m + 1 by omega,
      show m - 1 ≠ 0 by omega]
  by_cases h₁ : j = 1
  · subst j
    simp [oddValue, oddCorrection, oddLabel, zig, hm, show 2 < 2 * m + 1 by omega]
    split <;> omega
  by_cases hlast : j = 2 * m
  · subst j
    simp [oddValue, oddLabel, oddCorrection, zig, show 2 * m ≠ 0 by omega,
      show 2 * m ≠ 1 by omega, show ¬ 2 * m ≤ m by omega, show ¬ 2 * m < m by omega,
      show 2 * m ≠ m by omega, show m ≠ 0 by omega, show m ≠ m - 1 by omega]
    omega
  have hnext : j + 1 < 2 * m + 1 := by omega
  simp only [if_pos hnext]
  by_cases hb : j = m
  · subst j
    simp [oddValue, oddLabel, oddCorrection, h₀, h₁,
      show ¬ m + 1 ≤ m by omega, show m + 1 ≠ m - 1 by omega]
    rw [show 2 * m-(m + 1) = m - 1 by omega]
    split <;> omega
  by_cases hl : j < m
  · have ha : j - 1 < m := by omega
    simp only [oddValue, oddLabel, oddCorrection, if_neg h₀, if_neg h₁, if_pos hl,
      if_pos (show j ≤ m by omega), if_neg (show j + 1 ≠ 0 by omega),
      if_neg (show j + 1 ≠ 1 by omega), if_pos (show j + 1 ≤ m by omega),
      Nat.add_sub_cancel]
    unfold zig
    split_ifs <;> omega
  · simp only [oddValue, oddLabel, oddCorrection, if_neg h₀, if_neg h₁, if_neg hl, if_neg hb,
      if_neg (show ¬ j ≤ m by omega), if_neg (show j + 1 ≠ 0 by omega),
      if_neg (show j + 1 ≠ 1 by omega), if_neg (show ¬ j + 1 ≤ m by omega),
      if_pos (show j < 2 * m by omega)]
    unfold zig
    split_ifs <;> omega

private theorem odd_exists {m : ℕ} (hm : 2 ≤ m) :
    ∃ σ : Equiv.Perm (Fin (2 * m + 1)), ∑ v ∈ range (2 * m + 1), cost (cnt σ v) = Real.log 16 := by
  let σ := permOf (n := 2 * m + 1) (oddValue m) (fun _ => oddValue_lt hm)
    (fun _ _ => oddValue_inj hm)
  let label := permOf (n := 2 * m + 1) (oddLabel m) (fun _ => oddLabel_lt hm)
    (fun _ _ => oddLabel_inj hm)
  have hd (j : Fin (2 * m + 1)) : diff σ j = oddCorrection m (label j).val := by
    rw [diff_val]
    change (if oddValue m j.val ≤ oddValue m (finRotate (2 * m + 1) j).val then
      oddValue m (finRotate (2 * m + 1) j).val - oddValue m j.val
      else 2 * m + 1-(oddValue m j.val-oddValue m (finRotate (2 * m + 1) j).val)) =
        oddCorrection m (oddLabel m j.val)
    rw [rotate_val (by omega)]
    exact odd_diff_arithmetic hm j.isLt
  refine ⟨σ, ?_⟩
  have hc (v : ℕ) (hv : v < 2 * m + 1) : cnt σ v =
      (if v ≠ 0 ∧ v ≠ m - 1 then 1 else 0) +
      (if v = 2 * m then 1 else 0) + (if v = m then 1 else 0) := by
    rw [cnt_from_label σ label (oddCorrection m) hd]
    have hp (j : Fin (2 * m + 1)) :
        (if oddCorrection m j.val = v then 1 else 0) =
          (if j.val = v ∧ (v ≠ 0 ∧ v ≠ m - 1) then 1 else 0) +
          (if j.val = 0 ∧ v = 2 * m then 1 else 0) +
          (if j.val = m - 1 ∧ v = m then 1 else 0) := by
      unfold oddCorrection
      split_ifs <;> omega
    simp only [card_eq_sum_ones, sum_filter, hp, sum_add_distrib]
    rw [hsingle v hv, hsingle 0 (by omega), hsingle (m - 1) (by omega)]
  have hcost (v : ℕ) (hv : v ∈ range (2 * m + 1)) :
      cost (cnt σ v) = (if v = m then cost 2 else 0) + (if v = 2 * m then cost 2 else 0) := by
    rw [hc v (mem_range.mp hv)]
    split_ifs <;> (try omega) <;> simp [cost]
  rw [sum_congr rfl hcost, sum_add_distrib]
  simp [show m < 2 * m + 1 by omega, show 2 * m < 2 * m + 1 by omega]
  have hp := Real.log_pow (2 : ℝ) 4
  norm_num [cost] at *
  linarith

private theorem conclude {n : ℕ} (hn : 0 < n) (p : ℝ)
    (he : ∃ σ : Equiv.Perm (Fin n), ∑ v ∈ range n, cost (cnt σ v) = p)
    (hb : ∀ σ : Equiv.Perm (Fin n), p ≤ ∑ v ∈ range n, cost (cnt σ v)) :
    (∃ σ : Equiv.Perm (Fin n), entropy σ = Real.log n - p / n) ∧
      ∀ σ : Equiv.Perm (Fin n), entropy σ ≤ Real.log n - p / n := by
  obtain ⟨σ, hσ⟩ := he
  refine ⟨⟨σ, by rw [entropy_eq hn, hσ]⟩, fun τ => ?_⟩
  rw [entropy_eq hn]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (hb τ) (by positivity)) _

private theorem result : type_of% @S_oeis_a341838.main := by
  intro n hn
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow]
    norm_num
    obtain ⟨m, hm⟩ := he
    have heq : n = 2 * m := by omega
    rw [heq] at hn ⊢
    apply conclude (by omega) _ (even_exists (by omega))
    intro σ
    simpa using cost_lower (k := 1) (by omega) σ (support_bound hn σ) (by omega)
  · rw [ho.neg_one_pow]
    norm_num
    obtain ⟨m, hm⟩ := ho
    have heq : n = 2 * m + 1 := by omega
    rw [heq] at hn ⊢
    apply conclude (by omega) _ (odd_exists (by omega))
    intro σ
    have hl := cost_lower (k := 2) (by omega) σ
      (by simpa only [show 2 * m + 1-2 = 2 * m - 1 by omega] using odd_support_bound (by omega) σ)
      (by omega)
    have hp := Real.log_pow (4 : ℝ) 2
    norm_num at hp hl
    rwa [hp]

end OMA.A341838Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a341838.main :=
  OMA.A341838Proof.result
