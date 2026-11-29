import OMAStatements.S_mo_413145

open OMA.S_mo_413145 Finset

private theorem bounds (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (f : Finset ℕ → ℝ) (hf : ∀ s, f s ∈ Set.Icc 0 1) :
    average d n f ∈ Set.Icc 0 1 := by
  induction n generalizing f with
  | zero => exact hf ∅
  | succ n ih =>
    obtain ⟨a,b⟩ := ih f hf
    obtain ⟨c,e⟩ := ih (fun s => f (insert n s)) (fun _ => hf _)
    change 0 ≤ (1-d)*_+d*_ ∧ (1-d)*_+d*_ ≤ 1
    constructor
    · positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr b),
        mul_nonneg hd (sub_nonneg.mpr e)]

private theorem first (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (f : Finset ℕ → ℝ) (hf : ∀ s, f s ∈ Set.Icc 0 1) :
    |average d n f - f ∅| ≤ n*d := by
  induction n generalizing f with
  | zero => simp [average]
  | succ n ih =>
    let g := fun s : Finset ℕ => f (insert n s)
    obtain ⟨a,b⟩ := bounds n hd hd' f hf
    obtain ⟨c,e⟩ := bounds n hd hd' g (fun _ => hf _)
    have h := abs_le.mp (ih f hf)
    change |(1-d)*average d n f + d*average d n g - f ∅| ≤ _
    rw [Nat.cast_succ, abs_le]
    constructor <;> nlinarith [mul_nonneg hd (show 0 ≤ 1 + average d n g - average d n f by linarith),
      mul_nonneg hd (show 0 ≤ 1 + average d n f - average d n g by linarith)]

private theorem expand (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (f : Finset ℕ → ℝ) (hf : ∀ s, f s ∈ Set.Icc 0 1) :
    |average d n f - (f ∅ + d * ∑ j ∈ range n, (f {j} - f ∅))| ≤ (n:ℝ)^2*d^2 := by
  induction n generalizing f with
  | zero => simp [average]
  | succ n ih =>
    let g := fun s : Finset ℕ => f (insert n s)
    have h := abs_le.mp (ih f hf)
    have ha := abs_le.mp (first n hd hd' f hf)
    have hb := abs_le.mp (first n hd hd' g (fun _ => hf _))
    have hg : g ∅ = f {n} := rfl
    rw [hg] at hb
    rw [sum_range_succ, Nat.cast_succ, average, abs_le]
    change -_ ≤ (1-d)*average d n f + d*average d n g - _ ∧
      (1-d)*average d n f + d*average d n g - _ ≤ _
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha.1 hd, mul_le_mul_of_nonneg_left ha.2 hd,
      mul_le_mul_of_nonneg_left hb.1 hd, mul_le_mul_of_nonneg_left hb.2 hd, sq_nonneg d]

private theorem singleton_sum (n j : ℕ) (hj : j < n) :
    signedSum n {j} = 2*((j:ℝ)+1)-(n+1) := by
  have split : n+1 = (j+1)+(n-j) := by omega
  unfold signedSum
  rw [split, sum_range_add]
  have h1 : (∑ t ∈ range (j+1), (-1 : ℝ) ^ (({j} : Finset ℕ).filter (· < t)).card) = j+1 := by
    calc
      _ = ∑ _t ∈ range (j+1), (1:ℝ) := by
        apply sum_congr rfl
        intro t ht
        have h : ¬ j < t := by have := mem_range.mp ht; omega
        try simp [h, Finset.filter_singleton]
      _ = _ := by simp
  rw [h1]
  have h2 : (∑ t ∈ range (n-j), (-1 : ℝ)^((({j} : Finset ℕ).filter (· < j+1+t)).card)) =
      -(n-j : ℕ) := by
    calc
      _ = ∑ _t ∈ range (n-j), (-1:ℝ) := by
        apply sum_congr rfl
        intro t _
        try simp [Finset.filter_singleton, show j < j+1+t by omega]
      _ = _ := by simp
  rw [h2, Nat.cast_sub hj.le]
  ring

private theorem leading (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    (tailEvent n ε ∅ = 0) ∧
    (∑ j ∈ range n, tailEvent n ε {j}) = (oneFlipPositions n ε : ℝ) := by
  constructor
  · have h : ¬ (n:ℝ)+1 ≤ (1-ε)*(n+1) := by nlinarith [mul_nonneg he.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    simp [tailEvent, signedSum, abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity), h]
  · unfold oneFlipPositions
    simp only [Finset.card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    simp [tailEvent, singleton_sum n j (mem_range.mp hj)]

private theorem rounded (n : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    |(oneFlipPositions n ε : ℝ) - ((n:ℝ)+1)*(1-ε)| ≤ 2 := by
  let a := ((n:ℝ)+1)*ε/2
  let b := ((n:ℝ)+1)-a
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sub_nonneg.mpr he')]
  have hb := ha.le.trans hab
  have hlo := Nat.one_le_ceil_iff.mpr ha
  have hhi : ⌊b⌋₊ ≤ n := by
    have h : (⌊b⌋₊ : ℝ) < (n:ℝ)+1 := (Nat.floor_le hb).trans_lt (by dsimp [b]; linarith)
    exact Nat.le_of_lt_succ (by exact_mod_cast h)
  have inside (j : ℕ) :
      |2*((j:ℝ)+1) - (n+1)| ≤ (1-ε)*(n+1) ↔ j+1 ∈ Icc ⌈a⌉₊ ⌊b⌋₊ := by
    rw [abs_le, mem_Icc, Nat.ceil_le, Nat.le_floor_iff hb, Nat.cast_add, Nat.cast_one]
    dsimp [a,b]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  have hc : oneFlipPositions n ε = (Icc ⌈a⌉₊ ⌊b⌋₊).card := by
    unfold oneFlipPositions
    apply Finset.card_bij (fun j _ => j+1)
    · intro j hj
      exact (inside j).mp (mem_filter.mp hj).2
    · intro i _ j _ h; omega
    · intro y hy
      obtain ⟨ly,uy⟩ := mem_Icc.mp hy
      have ey : y-1+1=y := by omega
      exact ⟨y-1, mem_filter.mpr ⟨mem_range.mpr (by omega), (inside _).mpr (ey ▸ hy)⟩, ey⟩
  have hsub : ⌈a⌉₊ ≤ ⌊b⌋₊+1 := (Nat.ceil_le_ceil hab).trans (Nat.ceil_le_floor_add_one b)
  rw [hc, Nat.card_Icc, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one, abs_le]
  have hwidth : b-a = ((n:ℝ)+1)*(1-ε) := by dsimp [a,b]; ring
  rw [← hwidth]
  constructor <;> linarith [Nat.le_ceil a, Nat.ceil_lt_add_one ha.le, Nat.floor_le hb, Nat.lt_floor_add_one b]

theorem OMA.solution : type_of% @OMA.S_mo_413145.main := by
  intro n d e hd hd' he he'
  let f := tailEvent n e
  have hf (s) : f s ∈ Set.Icc 0 1 := by dsimp [f, tailEvent]; split <;> norm_num
  obtain ⟨h0, h1⟩ := leading n he
  have bound := expand n hd hd' f hf
  simp only [f, h0, sub_zero, zero_add, h1] at bound
  refine ⟨bound, ?_⟩
  have h := abs_le.mp (rounded n he he')
  have hi := abs_le.mp bound
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 hd, mul_le_mul_of_nonneg_left h.2 hd]
