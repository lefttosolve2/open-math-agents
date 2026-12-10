import OMAStatements.S_oeis_a097509

/-!
The OEIS identity was proved by Schaeffer, Shallit and Zorcic in arXiv:2402.08331.
This proof checks the Beatty floors directly.
-/

namespace A097509Proof

open OMA.S_oeis_a097509

private noncomputable def e : ℝ := 1 + Real.sqrt 2
private noncomputable def g : ℝ := Real.sqrt 2 - 1

private theorem w : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
private theorem a : (2 / 5 : ℝ) < g ∧ g < 1 / 2 := by
  have h := Real.sqrt_nonneg (2 : ℝ)
  unfold g
  constructor <;> nlinarith [w]

private theorem i : e = 2 + g := by unfold e g; ring
private theorem D : e * g = 1 := by
  unfold e g
  linear_combination w

private theorem o (n : ℕ) : 0 ≤ (n : ℝ) * e :=
  mul_nonneg (by positivity) (by linarith [i, a.1])

private theorem u (n : ℕ) (hn : 0 < n) (z : ℤ) : (n : ℝ) * e ≠ z := by
  have U : Irrational e := by
    unfold e
    simpa using irrational_sqrt_two.ratCast_add (1 : ℚ)
  intro hz
  apply U.natCast_mul hn.ne'
  refine ⟨(z : ℚ), ?_⟩
  push_cast
  exact hz.symm

private noncomputable def B (n : ℕ) : ℕ := ⌊(n : ℝ) * alpha⌋₊

private theorem s (n q : ℕ) (h₀ : (q : ℝ) ≤ (n : ℝ) * e)
    (h₁ : (n : ℝ) * e < (q : ℝ) + 1) : B n = q :=
  (Nat.floor_eq_iff (o n)).mpr ⟨h₀, h₁⟩

private theorem y (n : ℕ) : (B n : ℝ) ≤ (n : ℝ) * e ∧
    (n : ℝ) * e < (B n : ℝ) + 1 :=
  (Nat.floor_eq_iff (o n)).mp rfl

private theorem G : Monotone B := by
  intro m n h
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith [i, a.1])

private theorem O (n : ℕ) (hn : 0 < n) : frequency n = B (n + 1) - B n := by
  classical
  have Z : 0 < e := by linarith [i, a.1]
  have K : 0 < g := by linarith [a.1]
  have cast_floor (k : ℕ) :
      ⌊(k : ℝ) * Real.sqrt 2⌋ - (k : ℤ) = (n : ℤ) ↔
        (n : ℝ) ≤ (k : ℝ) * g ∧ (k : ℝ) * g < (n : ℝ) + 1 := by
    rw [sub_eq_iff_eq_add, Int.floor_eq_iff]
    push_cast
    unfold g
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have scaled (k : ℕ) :
      ((n : ℝ) ≤ (k : ℝ) * g ∧ (k : ℝ) * g < (n : ℝ) + 1) ↔
      ((n : ℝ) * e ≤ (k : ℝ) ∧ (k : ℝ) < ((n + 1 : ℕ) : ℝ) * e) := by
    have V (x : ℝ) : (x * g) * e = x := by rw [mul_assoc, mul_comm g e, D, mul_one]
    have U (x : ℝ) : (x * e) * g = x := by rw [mul_assoc, D, mul_one]
    push_cast
    constructor
    · intro h
      exact ⟨by simpa only [V] using mul_le_mul_of_nonneg_right h.1 Z.le,
        by simpa only [V] using mul_lt_mul_of_pos_right h.2 hα⟩
    · intro h
      exact ⟨by simpa only [U] using mul_le_mul_of_nonneg_right h.1 K.le,
        by simpa only [U] using mul_lt_mul_of_pos_right h.2 hβ⟩
  have integer_interval (k : ℕ) :
      ((n : ℝ) * e ≤ (k : ℝ) ∧ (k : ℝ) < ((n + 1 : ℕ) : ℝ) * e) ↔
        B n < k ∧ k ≤ B (n + 1) := by
    have J : (n : ℝ) * e ≠ (k : ℝ) := by simpa using u n hn (k : ℤ)
    have a2 : ((n + 1 : ℕ) : ℝ) * e ≠ (k : ℝ) := by
      simpa using u (n + 1) (by omega) (k : ℤ)
    constructor
    · intro h
      exact ⟨(Nat.floor_lt (o n)).mpr (lt_of_le_of_ne h.1 J),
        (Nat.le_floor_iff (o (n + 1))).mpr h.2.le⟩
    · intro h
      exact ⟨((Nat.floor_lt (o n)).mp h.1).le,
        lt_of_le_of_ne ((Nat.le_floor_iff (o (n + 1))).mp h.2) a2.symm⟩
  let P := fun k : ℕ => ⌊(k : ℝ) * Real.sqrt 2⌋ - (k : ℤ) = (n : ℤ)
  have a3 : (Finset.range (3 * (n + 1))).filter P = Finset.Ioc (B n) (B (n + 1)) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    have h : P k ↔ B n < k ∧ k ≤ B (n + 1) :=
      (cast_floor k).trans ((scaled k).trans (integer_interval k))
    rw [h]
    refine ⟨fun L => L.2, fun L => ⟨?_, h'⟩⟩
    have hK := ((integer_interval k).mpr L).2
    have a6 : e < 3 := by linarith [i, a.2]
    have hv := mul_lt_mul_of_pos_left a6 (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity)
    exact_mod_cast hK.trans (hv.trans_eq (mul_comm _ _))
  unfold frequency
  change ((Finset.range (3 * (n + 1))).filter P).card = _
  rw [a3, Nat.card_Ioc]

private noncomputable def f (n : ℕ) : ℕ := frequency (n + 1)

private theorem r (n : ℕ) : f n = B (n + 2) - B (n + 1) := O _ (by omega)

private theorem A : B 2 = 4 := s 2 4 (by norm_num; linarith [i, a.1])
  (by norm_num; linarith [i, a.2])
private theorem C : B 3 = 7 := s 3 7 (by norm_num; linarith [i, a.1])
  (by norm_num; linarith [i, a.2])
private theorem M : B 4 = 9 := s 4 9 (by norm_num; linarith [i, a.1])
  (by norm_num; linarith [i, a.2])

private theorem E (n : ℕ) : f n = 2 ∨ f n = 3 := by
  rw [r]
  have h := y (n + 1)
  have L := y (n + 2)
  push_cast at h L
  have hl : (B (n + 1) : ℝ) + 1 < B (n + 2) := by
    linarith [h.1, L.2, i, a.1]
  have hu : (B (n + 2) : ℝ) < B (n + 1) + 4 := by
    linarith [h.2, L.1, i, a.2]
  have a7 : B (n + 1) + 1 < B (n + 2) := by exact_mod_cast hl
  have a8 : B (n + 2) < B (n + 1) + 4 := by exact_mod_cast hu
  omega

private theorem a1 (n : ℕ) : sumFirst f n = B (n + 2) - 4 := by
  induction n with
  | zero => simp [sumFirst, A]
  | succ n ih =>
      unfold sumFirst at *
      rw [Finset.sum_range_succ, ih, r]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      have h := G (show 2 ≤ n + 2 by omega)
      have L := G (show n + 2 ≤ n + 3 by omega)
      rw [A] at h
      omega

private theorem v (n : ℕ) (hn : 1 ≤ n) :
    f (sumFirst f n) = f n ∧
    f (sumFirst f n + 1) = 5 - f (sumFirst f n) ∧
    (f (n + 1) = 3 →
      f (sumFirst f n + 2) = 5 - f (sumFirst f n + 1)) := by
  let t := n + 2
  let b := B t
  let l : ℝ := (t : ℝ) * e - (b : ℝ)
  let q := 2 * b + t
  have ht : 3 ≤ t := by dsimp [t]; omega
  have V : 7 ≤ b := by
    exact C ▸ G ht
  have hq : 8 ≤ q := by dsimp [q]; omega
  have Q : 0 < l := by
    have J := u t (by omega) (b : ℤ)
    push_cast at J
    exact sub_pos.mpr (lt_of_le_of_ne (y t).1 J.symm)
  have R : l < 1 := by dsimp [l, b]; linarith [(y t).2]
  have J : l ≠ g := by
    intro he
    apply u (t - 1) (by omega) ((b : ℤ) - 2)
    push_cast [Nat.cast_sub (show 1 ≤ t by omega)]
    dsimp [l] at he
    linarith [i]
  have I : (b : ℝ) * e = (q : ℝ) - g * l := by
    dsimp [q, l]
    push_cast
    unfold e g
    linear_combination (t : ℝ) * w
  have translate (c : ℕ) (hc : c ≤ b) :
      ((b - c : ℕ) : ℝ) * e = (q : ℝ) - 2 * c - g * (l + c) := by
    rw [Nat.cast_sub hc, sub_mul, I]
    unfold e g
    ring
  have nested (c d : ℕ) (hc : c ≤ b) (hd : 2 * c + d ≤ q)
      (hlo : (d : ℝ) - 1 < g * (l + c))
      (hhi : g * (l + c) ≤ (d : ℝ)) :
      B (b - c) = q - (2 * c + d) := by
    apply s <;> rw [translate c hc, Nat.cast_sub hd] <;> push_cast <;> linarith
  have K : 0 < g := by linarith [a.1]
  have prod_bounds (c : ℝ) : g * c < g * (l + c) ∧
      g * (l + c) < g * (c + 1) :=
    ⟨mul_lt_mul_of_pos_left (by linarith) K, mul_lt_mul_of_pos_left (by linarith) hβ⟩
  have b₀ : B b = q - 1 := by
    have p := prod_bounds 0
    norm_num at p
    simpa using nested 0 1 (by omega) (by omega) (by norm_num; linarith)
      (by norm_num; linarith [a.2, p.2])
  have b₁ : B (b - 1) = q - 3 := by
    have p := prod_bounds 1
    norm_num at p
    simpa using nested 1 1 (by omega) (by omega) (by norm_num; linarith)
      (by norm_num; linarith [a.2, p.2])
  have b₃ : B (b - 3) = q - 8 := by
    have p := prod_bounds 3
    norm_num at p
    simpa using nested 3 2 (by omega) (by omega)
      (by norm_num; linarith [a.1, p.1])
      (by norm_num; linarith [a.2, p.2])
  have F : g * (l + 2) - 1 = g * (l - g) := by
    unfold g
    linear_combination w
  have from_sum (j : ℕ) (hj : j ≤ 2) :
      f (sumFirst f n + j) = B (b - (2 - j)) - B (b - (3 - j)) := by
    rw [r, a1]
    change B (b - 4 + j + 2) - B (b - 4 + j + 1) = _
    rw [show b - 4 + j + 2 = b - (2 - j) by omega,
      show b - 4 + j + 1 = b - (3 - j) by omega]
  have s₀ := from_sum 0 (by decide)
  have s₁ := from_sum 1 (by decide)
  have s₂ := from_sum 2 (by decide)
  norm_num at s₀ s₁ s₂
  have T : ((t - 1 : ℕ) : ℝ) * e = (b : ℝ) - 2 + (l - g) := by
    rw [Nat.cast_sub (by omega : 1 ≤ t)]
    dsimp [l]
    norm_num only [Nat.cast_one]
    linear_combination -i
  have a0 : f n = b - B (t - 1) := r n
  by_cases hlow : l < g
  · have p := prod_bounds 2
    have W : B (b - 2) = q - 5 := by
      simpa using nested 2 1 (by omega) (by omega)
        (by norm_num; nlinarith [p.1, K])
        (by norm_num; nlinarith [mul_neg_of_pos_of_neg K (sub_neg.mpr hlow), F])
    have H : B (t - 1) = b - 3 := by
      apply s <;> rw [T, Nat.cast_sub (by omega : 3 ≤ b)] <;> norm_num <;>
        linarith [Q, a.2]
    have X : B (t + 1) = b + 2 := by
      have a4 : ((t + 1 : ℕ) : ℝ) * e = b + 2 + (l + g) := by
        dsimp [l]
        push_cast
        linarith [i]
      apply s <;> rw [a4] <;> push_cast <;> linarith [a.2]
    have N : f (n + 1) = 2 := by
      rw [r]
      change B (t + 1) - b = 2
      rw [X]
      omega
    rw [W, b₃] at s₀
    rw [b₁, W] at s₁
    rw [H] at a0
    refine ⟨by omega, by omega, ?_⟩
    omega
  · have Y : g < l := lt_of_le_of_ne (le_of_not_gt hlow) J.symm
    have p := prod_bounds 2
    have W : B (b - 2) = q - 6 := by
      simpa using nested 2 2 (by omega) (by omega)
        (by norm_num; nlinarith [mul_pos K (sub_pos.mpr Y), F])
        (by norm_num; nlinarith [p.2, a.2])
    have H : B (t - 1) = b - 2 := by
      apply s <;> rw [T, Nat.cast_sub (by omega : 2 ≤ b)] <;> norm_num <;>
        linarith [R, K]
    rw [W, b₃] at s₀
    rw [b₁, W] at s₁
    rw [b₀, b₁] at s₂
    rw [H] at a0
    exact ⟨by omega, by omega, fun _ => by omega⟩

theorem S : FollowsRule f := by
  refine ⟨?_, ?_, fun n _ => E n, fun n hn => (v n hn).1, ?_⟩
  · rw [r, C, A]
  · rw [r, M, C]
  · intro n j hn hj hlt
    have U := E (n + 1)
    have V : j = 1 ∨ j = 2 := by omega
    rcases V with rfl | rfl
    · simpa using (v n hn).2.1
    · have N : f (n + 1) = 3 := by omega
      have a5 := (v n hn).2.2 N
      simpa [show sumFirst f n + 2 - 1 = sumFirst f n + 1 by omega] using a5

end A097509Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a097509.main := A097509Proof.result
