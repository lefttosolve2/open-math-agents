import OMAStatements.S_oeis_a339827

open OMA.S_oeis_a339827
open Set

namespace OMA.P_oeis_a339827

lemma dense_hit (c lo hi : ℝ) (h : lo < hi) (B : ℕ) :
    ∃ n ≥ B, ∃ z : ℤ, lo < (n : ℝ) * (2 * Real.goldenRatio) + c - z ∧
      (n : ℝ) * (2 * Real.goldenRatio) + c - z < hi := by
  letI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hd : DenseRange (fun n : ℕ => n • ((2 * Real.goldenRatio : ℝ) : AddCircle (1 : ℝ))) := by
    apply denseRange_zsmul_iff_nsmul.mp
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa using Real.goldenRatio_irrational.natCast_mul (m := 2) (by decide)
  let d : ℝ := (B : ℝ) * (2 * Real.goldenRatio) + c
  let U := (fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Ioo (lo - d) (hi - d)
  have hu : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hn : U.Nonempty := (nonempty_Ioo.mpr (show lo - d < hi - d by linarith)).image _
  obtain ⟨n, y, hy, he⟩ := hd.exists_mem_open hu hn
  have he' : (((n : ℝ) * (2 * Real.goldenRatio) - y : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul]
    exact sub_eq_zero.mpr he.symm
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff 1).mp he'
  rw [zsmul_eq_mul, mul_one] at hz
  refine ⟨n+B, by omega, z, ?_, ?_⟩ <;> push_cast <;> dsimp [d] at hy <;>
    have h1 := hy.1 <;> have h2 := hy.2 <;> linarith

lemma local_floors (x : ℝ) (l : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 ≤ t → t < e → ∀ i < l,
      ⌊x + (i : ℝ) * (2 * Real.goldenRatio) + t⌋ = ⌊x + (i : ℝ) * (2 * Real.goldenRatio)⌋ ∧
      ⌊x + (i : ℝ) * (2 * Real.goldenRatio) + Real.goldenRatio + t⌋ =
        ⌊x + (i : ℝ) * (2 * Real.goldenRatio) + Real.goldenRatio⌋ := by
  induction l with
  | zero => exact ⟨1, by norm_num, fun t ht he i hi => by omega⟩
  | succ l ih =>
    obtain ⟨e, he, H⟩ := ih
    let y := x + (l : ℝ) * (2 * Real.goldenRatio)
    let v := y + Real.goldenRatio
    refine ⟨min e (min (⌊y⌋ + 1 - y) (⌊v⌋ + 1 - v)), ?_, ?_⟩
    · exact lt_min he (lt_min (by linarith [Int.lt_floor_add_one y]) (by linarith [Int.lt_floor_add_one v]))
    intro t ht hte i hi
    by_cases hil : i < l
    · exact H t ht (lt_of_lt_of_le hte (min_le_left _ _)) i hil
    have hil' : i = l := by omega
    subst i
    have hy := lt_of_lt_of_le hte (le_trans (min_le_right _ _) (min_le_left _ _))
    have hv := lt_of_lt_of_le hte (le_trans (min_le_right _ _) (min_le_right _ _))
    change ⌊y+t⌋ = ⌊y⌋ ∧ ⌊v+t⌋ = ⌊v⌋
    exact ⟨Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le y], by linarith⟩,
      Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le v], by linarith⟩⟩

lemma word_form (a n : ℕ) :
    fibonacciWord (2*n+a) =
      2 - ⌊((a : ℝ)+1)*Real.goldenRatio + (n : ℝ)*(2*Real.goldenRatio) + Real.goldenRatio⌋ +
      ⌊((a : ℝ)+1)*Real.goldenRatio + (n : ℝ)*(2*Real.goldenRatio)⌋ := by
  unfold fibonacciWord
  push_cast
  congr 2 <;> ring

lemma recur (a b start l B : ℕ) :
    ∃ k ≥ B, sameBlock (fun n => fibonacciWord (2*n+a)) (fun n => fibonacciWord (2*n+b)) start k l := by
  let x := ((a : ℝ)+1)*Real.goldenRatio + (start : ℝ)*(2*Real.goldenRatio)
  obtain ⟨e, he, H⟩ := local_floors x l
  obtain ⟨k, hk, z, hz, hz'⟩ := dense_hit (((b : ℝ)+1)*Real.goldenRatio - x) 0 e he B
  let t := (k : ℝ)*(2*Real.goldenRatio) + (((b : ℝ)+1)*Real.goldenRatio - x) - z
  refine ⟨k, hk, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := H t (le_of_lt hz) hz' i hi
  change fibonacciWord (2*(start+i)+a) = fibonacciWord (2*(k+i)+b)
  rw [word_form, word_form]
  push_cast
  have ha : ((a : ℝ)+1)*Real.goldenRatio + ((start : ℝ)+i)*(2*Real.goldenRatio) =
      x + (i : ℝ)*(2*Real.goldenRatio) := by dsimp [x]; ring
  have hb : ((b : ℝ)+1)*Real.goldenRatio + ((k : ℝ)+i)*(2*Real.goldenRatio) =
      x + (i : ℝ)*(2*Real.goldenRatio) + t + z := by dsimp [t]; ring
  rw [ha, hb, Int.floor_add_intCast]
  rw [show x + (i : ℝ)*(2*Real.goldenRatio) + t + (z : ℝ) + Real.goldenRatio =
    x + (i : ℝ)*(2*Real.goldenRatio) + Real.goldenRatio + t + z by ring,
    Int.floor_add_intCast, h1, h2]
  ring

lemma distinct_tail (a b : ℕ) (hab : a ≠ b) :
    ∃ i, fibonacciWord (2*i+a) ≠ fibonacciWord (2*i+b) := by
  let d : ℝ := ((b : ℝ) - a) * Real.goldenRatio
  let r := Int.fract d
  have hr0 : 0 < r := by
    apply lt_of_le_of_ne (Int.fract_nonneg d)
    intro h
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h.symm
    have hd : Irrational d := by
      have hne : (b : ℤ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
      simpa [d] using Real.goldenRatio_irrational.intCast_mul hne
    exact hd.ne_int z hz.symm
  have hr1 : r < 1 := Int.fract_lt_one d
  let p : ℝ := 2-Real.goldenRatio
  have hp0 : 0 < p := by dsimp [p]; linarith [Real.goldenRatio_lt_two]
  have hp1 : p < 1 := by dsimp [p]; linarith [Real.one_lt_goldenRatio]
  have hh : max 0 (p-r) < min p (1-r) := by
    exact max_lt (lt_min hp0 (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨i, _, z, hlo, hhi⟩ := dense_hit (((a : ℝ)+1)*Real.goldenRatio) _ _ hh 0
  let x := (i : ℝ)*(2*Real.goldenRatio) + ((a : ℝ)+1)*Real.goldenRatio - z
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hlo
  have hxp : x < p := lt_of_lt_of_le hhi (min_le_left _ _)
  have hxr : x+r < 1 := by linarith [lt_of_lt_of_le hhi (min_le_right p (1-r))]
  have hxrp : p < x+r := by linarith [lt_of_le_of_lt (le_max_right 0 (p-r)) hlo]
  have ha0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr (by constructor <;> push_cast <;> linarith)
  have ha1 : ⌊x+Real.goldenRatio⌋ = 1 := Int.floor_eq_iff.mpr (by dsimp [p] at hxp; constructor <;> push_cast <;> linarith [Real.one_lt_goldenRatio])
  have hb0 : ⌊x+r⌋ = 0 := Int.floor_eq_iff.mpr (by constructor <;> push_cast <;> linarith)
  have hb1 : ⌊x+r+Real.goldenRatio⌋ = 2 := Int.floor_eq_iff.mpr (by dsimp [p] at hxrp; constructor <;> push_cast <;> linarith [Real.goldenRatio_lt_two])
  refine ⟨i, ?_⟩
  rw [word_form, word_form]
  have ea : ((a : ℝ)+1)*Real.goldenRatio + (i : ℝ)*(2*Real.goldenRatio) = x+z := by dsimp [x]; ring
  have eb : ((b : ℝ)+1)*Real.goldenRatio + (i : ℝ)*(2*Real.goldenRatio) =
    x+r+(z+⌊d⌋ : ℤ) := by
      rw [Int.cast_add]
      have hfr : (⌊d⌋ : ℝ) + r = d := Int.floor_add_fract d
      linarith [ea, hfr, show d = ((b : ℝ)-a)*Real.goldenRatio from rfl]
  rw [ea, eb, show x+(z : ℝ)+Real.goldenRatio = x+Real.goldenRatio+z by ring,
    show x+r+((z+⌊d⌋ : ℤ) : ℝ)+Real.goldenRatio = x+r+Real.goldenRatio+((z+⌊d⌋ : ℤ) : ℝ) by ring]
  simp only [Int.floor_add_intCast, ha0, ha1, hb0, hb1]
  omega

lemma general (a b : ℕ) (h : ∀ k : ℕ, a ≠ 2*k+b) :
    hasRecurrentBlocksAndUnboundedFirstPositions
      (fun n => fibonacciWord (2*n+a)) (fun n => fibonacciWord (2*n+b)) := by
  classical
  have H : ∀ l : ℕ, 0 < l → ∃ k, IsLeast (prefixPositions (fun n => fibonacciWord (2*n+a)) (fun n => fibonacciWord (2*n+b)) l) k := by
    intro l hl
    obtain ⟨k, _, hk⟩ := recur a b 0 l 0
    have hn : (prefixPositions (fun n => fibonacciWord (2*n+a)) (fun n => fibonacciWord (2*n+b)) l).Nonempty := ⟨k+1, by exact ⟨by omega, by simpa using hk⟩⟩
    exact ⟨_, hn.isLeast_natFind⟩
  refine ⟨H, Set.infinite_iff_exists_gt.mpr ?_, recur a b⟩
  intro B
  have F : ∀ B : ℕ, ∃ l > 0, ∀ k ≤ B, 0 < k →
      ¬ sameBlock (fun n => fibonacciWord (2*n+a)) (fun n => fibonacciWord (2*n+b)) 0 (k-1) l := by
    intro B
    induction B with
    | zero => exact ⟨1, by omega, fun k hk hp => by omega⟩
    | succ B ih =>
      obtain ⟨l, hl, H₀⟩ := ih
      obtain ⟨i, hi⟩ := distinct_tail a (2*B+b) (h B)
      refine ⟨max l (i+1), by omega, fun k hk hp hs => ?_⟩
      by_cases hkb : k ≤ B
      · exact H₀ k hkb hp (fun j hj => hs j (by omega))
      · have : k = B+1 := by omega
        subst k
        have hh := hs i (by omega)
        apply hi
        simp only [Nat.zero_add, Nat.add_sub_cancel] at hh
        convert hh using 2 <;> omega
  obtain ⟨l, hl, fl⟩ := F B
  obtain ⟨k, hk⟩ := H l hl
  exact ⟨k, ⟨l, hl, hk⟩, by
    by_contra! hb
    exact fl k hb hk.1.1 hk.1.2⟩

end OMA.P_oeis_a339827

theorem OMA.solution : type_of% @OMA.S_oeis_a339827.main := by
  constructor
  · exact OMA.P_oeis_a339827.general 0 1 (by omega)
  · exact OMA.P_oeis_a339827.general 1 0 (by omega)
