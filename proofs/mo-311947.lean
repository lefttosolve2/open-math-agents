import OMAStatements.S_mo_311947

-- Credit: @yuanchen19940503

open Finset

private theorem mo311947_pigeon (B : ℕ) (hB : 1 ≤ B) :
    ∃ (N : ℕ) (s : Finset (ℕ × ℕ × ℕ)), B ≤ N ∧ N ≤ 12 * B ^ 2 ∧
      (∀ t ∈ s, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = N) ∧
      B ^ 3 ≤ (12 * B ^ 2) * s.card := by
  classical
  let side := Ioc B (2 * B)
  let grid := side ×ˢ (side ×ˢ side)
  let levels := Icc B (12 * B ^ 2)
  let f (t : ℕ × ℕ × ℕ) := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
  let fiber (n : ℕ) := grid.filter fun t => f t = n
  have coords (t : ℕ × ℕ × ℕ) (ht : t ∈ grid) :
      (B < t.1 ∧ t.1 ≤ 2 * B) ∧ (B < t.2.1 ∧ t.2.1 ≤ 2 * B) ∧ (B < t.2.2 ∧ t.2.2 ≤ 2 * B) := by
    simpa only [grid, side, mem_product, mem_Ioc] using ht
  have maps : (↑grid : Set (ℕ × ℕ × ℕ)).MapsTo f levels := by
    intro t ht
    rcases coords t ht with ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩⟩
    apply mem_Icc.mpr
    constructor
    · dsimp [f]
      have ha1 : 1 ≤ t.1 := by omega
      nlinarith [Nat.mul_le_mul_left t.1 ha1]
    · dsimp [f]
      calc
        _ ≤ (2 * B) ^ 2 + (2 * B) ^ 2 + (2 * B) ^ 2 := by gcongr
        _ = _ := by ring
  have hn : levels.Nonempty := ⟨B, mem_Icc.mpr ⟨le_rfl, by nlinarith [Nat.mul_le_mul_left B hB]⟩⟩
  obtain ⟨N, hN, hmax⟩ := Finset.exists_max_image levels (fun n => (fiber n).card) hn
  obtain ⟨hN1, hN2⟩ := mem_Icc.mp hN
  refine ⟨N, fiber N, hN1, hN2, ?_, ?_⟩
  · intro t ht
    obtain ⟨hg, hf⟩ := mem_filter.mp ht
    obtain ⟨⟨ha, _⟩, ⟨hb, _⟩, ⟨hc, _⟩⟩ := coords t hg
    exact ⟨by omega, by omega, by omega, hf⟩
  · have hcard : grid.card = B ^ 3 := by simp [grid, side, Nat.card_Ioc, two_mul, pow_succ, Nat.mul_assoc]
    calc
      B ^ 3 = grid.card := hcard.symm
      _ = ∑ n ∈ levels, (fiber n).card := Finset.card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _n ∈ levels, (fiber N).card := Finset.sum_le_sum hmax
      _ = levels.card * (fiber N).card := by simp
      _ ≤ (12 * B ^ 2) * (fiber N).card := by
        apply Nat.mul_le_mul_right
        simp only [levels, Nat.card_Icc]
        omega

open Filter
open scoped Topology

private theorem growth_log_square (A H k M : ℕ) :
    ∃ B : ℕ, M < B ∧ A * (Nat.log2 (H * B ^ 2) + 1) ^ k < B := by
  let D := A * 3 ^ k
  have hpos : 0 < (D : ℝ) + 1 := by positivity
  have he : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k / 2 ^ n < 1 / ((D : ℝ) + 1) :=
    (tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds (by positivity))
  obtain ⟨t, ht, htmin⟩ := (he.and (eventually_ge_atTop (max (H + 1) M))).exists
  have hterm := (div_lt_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) t) hpos).mp ht
  have hlt : D * t ^ k < 2 ^ t := by
    have hr : (D : ℝ) * (t : ℝ) ^ k < 2 ^ t := by
      nlinarith [pow_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ t) k]
    exact_mod_cast hr
  have hs (n : ℕ) : n < 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  refine ⟨2 ^ t, (le_max_right _ _ |>.trans htmin).trans_lt (hs t), ?_⟩
  have harg : H * (2 ^ t) ^ 2 ≤ 2 ^ (H + t * 2) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (hs H).le
  have hlog : Nat.log2 (H * (2 ^ t) ^ 2) ≤ H + t * 2 := by
    rw [Nat.log2_eq_log_two]
    simpa only [Nat.log_pow Nat.one_lt_two] using Nat.log_mono_right (b := 2) harg
  have hbase : Nat.log2 (H * (2 ^ t) ^ 2) + 1 ≤ 3 * t := by
    have := (le_max_left (H + 1) M).trans htmin
    omega
  calc
    A * (Nat.log2 (H * (2 ^ t) ^ 2) + 1) ^ k ≤ A * (3 * t) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase k)
    _ = D * t ^ k := by rw [mul_pow]; simp [D, Nat.mul_assoc]
    _ < 2 ^ t := hlt

private theorem mo311947_output_bound {B N s C k : ℕ} (hB : 0 < B) (hN : N ≤ 12 * B ^ 2)
    (hc : B ^ 3 ≤ (12 * B ^ 2) * s)
    (hbig : 12 * C * (Nat.log2 (240 * B ^ 2) + 1) ^ k < B) :
    C * (Nat.log2 (20 * N) + 1) ^ k < s := by
  have hs : B ≤ 12 * s := by
    by_contra! h
    have h' := Nat.mul_lt_mul_of_pos_right h (pow_pos hB 2)
    nlinarith
  have harg : 20 * N ≤ 240 * B ^ 2 := by omega
  have hlog : Nat.log2 (20 * N) ≤ Nat.log2 (240 * B ^ 2) := by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) harg)
  have hmono : C * (Nat.log2 (20 * N) + 1) ^ k ≤ C * (Nat.log2 (240 * B ^ 2) + 1) ^ k :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hlog 1) k)
  rw [Nat.mul_assoc] at hbig
  omega
namespace CubeCounterexample

open OMA.S_mo_311947

private def table (N : ℕ) : CoeffTable := fun i m =>
  match m with
  | .inl (j, v) => if i = j then (if v = 0 then -(N : ℤ) else 1) else 0
  | .inr _ => 0

private theorem table_rank (N : ℕ) : FullRowRank (table N) := by
  intro c h i
  simpa [table] using h (.inl (i, 1))

private theorem table_height (N : ℕ) (hN : 1 ≤ N) : inputQ (table N) = 20 * N := by
  unfold inputQ
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    apply Finset.sup_le
    intro m _
    rcases m with ⟨j, v⟩ | j
    · by_cases h : i = j <;> by_cases hz : v = 0 <;> simp [table, h, hz, hN]
    · simp [table]
  · have h₁ := Finset.le_sup (s := (Finset.univ : Finset Column))
        (f := fun m => ((table N) 0 m).natAbs) (Finset.mem_univ (.inl (0, 0)))
    have h₂ := Finset.le_sup (s := (Finset.univ : Finset (Fin 4)))
        (f := fun i => Finset.univ.sup (fun m => ((table N) i m).natAbs))
        (Finset.mem_univ (0 : Fin 4))
    simpa [table] using le_trans h₁ h₂

private theorem row_value (N : ℕ) (i : Fin 4) (x : Point) :
    evalRow (table N i) x =
      x i * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - (N : ℤ) * x 0 ^ 2) := by
  fin_cases i <;> simp [evalRow, table, Fin.sum_univ_four] <;> ring

private theorem sqrt_bound {z : ℤ} {N : ℕ} (hN : 1 ≤ N) (hz : z ^ 2 ≤ (N : ℤ)) :
    z.natAbs < 20 * N := by
  have hsq : z.natAbs ^ 2 ≤ N := by
    exact_mod_cast (show (z.natAbs : ℤ) ^ 2 ≤ (N : ℤ) by simpa [Int.natCast_natAbs] using hz)
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) z.natAbs]

private theorem height_of_solution {N : ℕ} (hN : 1 ≤ N) (x : Point)
    (hx : IsSolution (table N) x) (i : Fin 4) : (x i).natAbs < inputQ (table N) := by
  rw [table_height N hN]
  obtain ⟨h0, _, he⟩ := hx
  have eqn := he 0
  rw [row_value, h0] at eqn
  have hsum : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = (N : ℤ) := by linarith
  fin_cases i
  · simpa [h0] using (show 1 < 20 * N by omega)
  · change (x 1).natAbs < 20 * N
    apply sqrt_bound hN
    nlinarith only [hsum, sq_nonneg (x 2), sq_nonneg (x 3)]
  · change (x 2).natAbs < 20 * N
    apply sqrt_bound hN
    nlinarith only [hsum, sq_nonneg (x 1), sq_nonneg (x 3)]
  · change (x 3).natAbs < 20 * N
    apply sqrt_bound hN
    nlinarith only [hsum, sq_nonneg (x 1), sq_nonneg (x 2)]

private def pointOf (t : ℕ × ℕ × ℕ) : Point :=
  ![1, (t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]

private theorem pointOf_injective : Function.Injective pointOf := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  have ha := congrFun h (1 : Fin 4)
  have hb := congrFun h (2 : Fin 4)
  have hc := congrFun h (3 : Fin 4)
  simp [pointOf] at ha hb hc
  simp [ha,hb,hc]

private theorem point_solution {N : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = N) :
    IsSolution (table N) (pointOf t) := by
  obtain ⟨ha,hb,hc,hs⟩ := ht
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [pointOf] <;> omega
  · intro i
    have h : (t.1 : ℤ) ^ 2 + (t.2.1 : ℤ) ^ 2 + (t.2.2 : ℤ) ^ 2 = (N : ℤ) := by exact_mod_cast hs
    rw [row_value]
    simp [pointOf,h]

end CubeCounterexample
open OMA.S_mo_311947 CubeCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_311947.main := by
  classical
  intro C k q₀
  obtain ⟨B, hB₀, hg⟩ := growth_log_square (12 * C) 240 k q₀
  have hB : 1 ≤ B := by omega
  obtain ⟨N, s, hBN, hNmax, hpoints, hcount⟩ := mo311947_pigeon B hB
  have hN : 1 ≤ N := le_trans hB hBN
  have hq := table_height N hN
  refine ⟨table N, table_rank N, ?_, height_of_solution hN, s.image pointOf, ?_, ?_⟩
  · omega
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact point_solution (hpoints t ht)
  · rw [Finset.card_image_of_injective _ pointOf_injective, hq]
    exact mo311947_output_bound hB hNmax hcount hg
