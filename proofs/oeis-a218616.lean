import OMAStatements.S_oeis_a218616

open OMA.S_oeis_a218616

namespace OMA.A218616Proof

private theorem T (x : ℕ) : ones x ≤ x :=
  Nat.digit_sum_le 2 x

private theorem f (x : ℕ) : ones x = x % 2 + ones (x / 2) := by
  by_cases hx : x = 0
  · subst x
    simp [ones]
  · unfold ones
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hx, List.sum_cons]

private theorem D (x : ℕ) : ones (x + 1) ≤ ones x + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [f (x + 1), f x]
    by_cases S : x % 2 = 0
    · rw [show (x + 1) / 2 = x / 2 by omega]
      omega
    · rw [show (x + 1) / 2 = x / 2 + 1 by omega]
      have h := ih (x / 2) (by omega)
      omega

private theorem P : Monotone step := by
  apply monotone_nat_of_le_succ
  intro x
  have h := D x
  unfold step
  omega

private theorem C (m : ℕ) (r : ℕ) (hr : r < 2 ^ m) :
    ones (2 ^ m + r) = 1 + ones r := by
  induction m generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r
    decide
  | succ m ih =>
    have H : r / 2 < 2 ^ m := by rw [pow_succ] at hr; omega
    have a7 : (2 ^ (m + 1) + r) % 2 = r % 2 := by rw [pow_succ]; omega
    have a8 : (2 ^ (m + 1) + r) / 2 = 2 ^ m + r / 2 := by rw [pow_succ]; omega
    rw [f (2 ^ (m + 1) + r), a7, a8, ih _ H, f r]
    omega

private theorem A (m : ℕ) : step (2 ^ m) = top m := by
  have h := C m 0 (by positivity)
  simp [step, top, ones] at h ⊢
  rw [h]

private theorem p {r : ℕ} (hr : 2 ≤ r) :
    ones r + 1 ≤ r ∧ (r - (ones r + 1) = 0 ∨ 2 ≤ r - (ones r + 1)) := by
  by_cases hsmall : r ≤ 3
  · interval_cases r <;> decide
  · have hq := T (r / 2)
    rw [f r]
    by_cases htwo : r / 2 = 2
    · rw [htwo]
      have : ones 2 = 1 := by decide
      omega
    · omega

private theorem Q (m : ℕ) (r : ℕ) (hr : r < 2 ^ m) (V : 2 ≤ r) :
    step (2 ^ m + r) = 2 ^ m + (r - (ones r + 1)) := by
  have a3 := (p V).1
  unfold step
  rw [C m r hr]
  omega

private theorem L (m : ℕ) (r : ℕ) (hr : r < 2 ^ m) (h1 : r ≠ 1) :
    ∃ j : ℕ, (step^[j]) (2 ^ m + r) = 2 ^ m := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases Y : r = 0
    · subst r
      exact ⟨0, rfl⟩
    · have V : 2 ≤ r := by omega
      have b7 := (p V).2
      have H : r - (ones r + 1) < r := by omega
      have a4 : r - (ones r + 1) ≠ 1 := by omega
      obtain ⟨j, hj⟩ := ih _ H (H.trans hr) a4
      exact ⟨j + 1, by rw [Function.iterate_succ_apply, Q m r hr V, R]⟩

private def d (m : ℕ) : ℕ := if m = 1 then 3 else 2 ^ m

private theorem E (m : ℕ) :
    ∃ j : ℕ, (step^[j]) (top (m + 1)) = d m := by
  by_cases hm : m = 1
  · subst m
    exact ⟨0, by decide⟩
  · have hp : 0 < (2 : ℕ) ^ m := by positivity
    have ht : top (m + 1) = 2 ^ m + (2 ^ m - 1) := by
      unfold top
      rw [pow_succ]
      omega
    have a4 : (2 : ℕ) ^ m - 1 ≠ 1 := by
      rcases m with _ | _ | m
      · decide
      · exact (hm rfl).elim
      · rw [pow_succ, pow_succ]
        have : 0 < (2 : ℕ) ^ m := by positivity
        omega
    rw [ht, d, if_neg hm]
    exact L m _ (by omega) a4

private theorem u (m : ℕ) : step (d m) = top m := by
  by_cases hm : m = 1
  · subst m
    decide
  · rw [d, if_neg hm]
    exact A m

private theorem F (m : ℕ) : 0 < d m := by
  unfold d
  split <;> positivity

private theorem c : depth 0 = 0 := by rw [depth]; simp

private theorem a {x : ℕ} (hx : x ≠ 0) :
    depth x = depth (step x) + 1 := by
  rw [depth]
  simp [hx]

private theorem Z {x : ℕ} : depth x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rw [a hx] at h
    omega
  · rintro rfl
    exact c

private theorem M (x : ℕ) : depth (step x) = depth x - 1 := by
  by_cases hx : x = 0
  · subst x
    have : step 0 = 0 := by decide
    rw [this, c]
  · rw [a hx]
    omega

private theorem g (x j : ℕ) : depth ((step^[j]) x) = depth x - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', M, ih]
    omega

private theorem e (m : ℕ) :
    0 < a213709 m ∧
    (step^[a213709 m - 1]) (top (m + 1)) = d m ∧
    (step^[a213709 m]) (top (m + 1)) = top m := by
  obtain ⟨j, hj⟩ := E m
  have h := g (top (m + 1)) j
  rw [R, a (F m).ne', u] at h
  have a2 : a213709 m = j + 1 := by unfold a213709; omega
  rw [a2]
  refine ⟨by omega, ?_, ?_⟩
  · rwa [Nat.add_sub_cancel]
  · rw [Function.iterate_succ_apply', R, u]

private theorem K (m j : ℕ) (R : j < a213709 m) :
    (step^[j]) (top (m + 1)) ≠ top m := by
  intro h
  have W := g (top (m + 1)) j
  rw [h] at W
  unfold a213709 at R
  omega

private theorem o (m : ℕ) : depth (top m) < depth (top (m + 1)) := by
  have h := (e m).1
  unfold a213709 at h
  omega

private theorem B : Monotone (fun m => depth (top m)) :=
  (strictMono_nat_of_lt_succ o).monotone

private theorem b (m : ℕ) : m ≤ depth (top m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h := o m
    omega

private theorem z (m i : ℕ) (J : i ≤ depth (top m)) :
    (step^[depth (top (m + 1)) - i]) (top (m + 1)) =
      (step^[depth (top m) - i]) (top m) := by
  have H := o m
  have a9 : depth (top (m + 1)) - i = (depth (top m) - i) + a213709 m := by
    unfold a213709
    omega
  rw [a9, Function.iterate_add_apply, (e m).2.2]

private theorem l {m n : ℕ} (hmn : m ≤ n) (i : ℕ)
    (J : i ≤ depth (top m)) :
    (step^[depth (top n) - i]) (top n) = (step^[depth (top m) - i]) (top m) := by
  induction hmn with
  | refl => rfl
  | @step n hmn ih =>
    rw [z n i (J.trans (B hmn)), ih]

private theorem s (n i : ℕ) (J : i ≤ depth (top n)) :
    a179016 i = (step^[depth (top n) - i]) (top n) := by
  unfold a179016
  rcases le_total i n with hin | hni
  · exact (l hin i (b i)).symm
  · exact l hni i J

private theorem N : a179016 0 = 0 := by
  unfold a179016
  have ht : top 0 = 0 := by decide
  rw [ht, c]
  rfl

private theorem I (i : ℕ) : depth (a179016 i) = i := by
  unfold a179016
  rw [g]
  have h := b i
  omega

private theorem O (i : ℕ) : step (a179016 (i + 1)) = a179016 i := by
  have h := b (i + 1)
  rw [s (i + 1) (i + 1) h, s (i + 1) i (by omega),
    show depth (top (i + 1)) - i = depth (top (i + 1)) - (i + 1) + 1 by omega,
    Function.iterate_succ_apply']

private theorem v : StrictMono a179016 := by
  apply strictMono_nat_of_lt_succ
  intro i
  have W := I (i + 1)
  have hp : a179016 (i + 1) ≠ 0 := by
    intro Y
    rw [Y, c] at W
    omega
  have hh := a hp
  have hs := O i
  have hb : ones (a179016 (i + 1)) ≠ 0 := by
    intro Y
    have S : step (a179016 (i + 1)) = a179016 (i + 1) := by simp [step, Y]
    rw [S] at hh
    omega
  unfold step at hs
  omega

private theorem w (m : ℕ) : a179016 (depth (top m)) = top m := by
  rw [s m _ le_rfl, Nat.sub_self]
  rfl

-- The coherent Mersenne descents give the unique infinite path from zero.
private theorem a0 (t : ℕ → ℕ) (h0 : t 0 = 0) (hinc : StrictMono t)
    (hstep : ∀ i, step (t (i + 1)) = t i) : t = a179016 := by
  have a3 : ∀ k, k ≤ t k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      have h := hinc (show k < k + 1 by omega)
      omega
  have a1 : ∀ k, depth (t k) = k := by
    intro k
    induction k with
    | zero => rw [h0, c]
    | succ k ih =>
      have X := a3 (k + 1)
      rw [a (show t (k + 1) ≠ 0 by omega), hstep, ih]
  have hitTop (m : ℕ) : ∃ k, t k = top m := by
    have a5 : ∃ k, 2 ^ m ≤ t k := ⟨2 ^ m, a3 _⟩
    let k := Nat.find a5
    have X : 2 ^ m ≤ t k := Nat.find_spec a5
    have b6 : 0 < k := by
      by_contra! h
      have S : k = 0 := by omega
      rw [S, h0] at X
      have hp : 0 < (2 : ℕ) ^ m := by positivity
      omega
    have b0 : ¬2 ^ m ≤ t (k - 1) := Nat.find_min a5 (by change k - 1 < k; omega)
    have hs : step (t k) = t (k - 1) := by
      nth_rw 1 [show k = (k - 1) + 1 by omega]
      exact hstep (k - 1)
    refine ⟨k - 1, le_antisymm ?_ ?_⟩
    · unfold top
      omega
    · rw [← A, ← hs]
      exact P X
  have hiterate (j k : ℕ) : (step^[j]) (t (k + j)) = t k := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, show k + (j + 1) = (k + j) + 1 by omega, hstep, ih]
  funext i
  obtain ⟨k, hk⟩ := hitTop i
  have W := a1 k
  rw [X] at W
  have J := b i
  unfold a179016
  rw [W, ← X]
  have S := hiterate (k - i) i
  rw [show i + (k - i) = k by omega] at S
  exact S.symm

private theorem y (m : ℕ) :
    row (m + 1) =
      List.ofFn (fun j : Fin (a213709 m) => a179016 (depth (top (m + 1)) - j.val)) := by
  rw [row]
  congr 1
  funext j
  have R := j.isLt
  change (step^[j.val]) (top (m + 1)) = a179016 (depth (top (m + 1)) - j.val)
  rw [s (m + 1) _ (Nat.sub_le ..)]
  unfold a213709 at R
  rw [show depth (top (m + 1)) - (depth (top (m + 1)) - j.val) = j.val by omega]

private theorem U (m : ℕ) : (row (m + 1)).getLast? = some (d m) := by
  have a2 := (e m).1
  unfold row
  rw [List.getLast?_eq_getElem?, List.length_ofFn, List.getElem?_ofFn, dif_pos (by omega)]
  exact congrArg some (e m).2.1

private theorem q (n i : ℕ) (J : i ≤ depth (top n)) :
    ∃ m : ℕ, a179016 i ∈ row m := by
  induction n with
  | zero =>
    have ht : top 0 = 0 := by decide
    rw [ht, c] at J
    have Y : i = 0 := by omega
    exact ⟨0, by simp [Y, N, row]⟩
  | succ n ih =>
    by_cases hn : i ≤ depth (top n)
    · exact ih hn
    · refine ⟨n + 1, ?_⟩
      rw [y, List.mem_ofFn]
      have H : depth (top (n + 1)) - i < a213709 n := by unfold a213709; omega
      refine ⟨⟨_, hlt⟩, ?_⟩
      dsimp
      rw [show depth (top (n + 1)) - (depth (top (n + 1)) - i) = i by omega]

private theorem G (i : ℕ) : a179016 i ≠ 2 := by
  have h1 : top 1 = 1 := by decide
  have V : top 2 = 3 := by decide
  have b1 : step 1 = 0 := by decide
  have b2 : step 3 = 1 := by decide
  have a6 : depth 1 = 1 := by rw [a (by decide : 1 ≠ 0), b1, c]
  have b3 : depth 3 = 2 := by rw [a (by decide : 3 ≠ 0), b2, a6]
  have b4 := w 1
  have b5 := w 2
  rw [h1, a6] at b4
  rw [V, b3] at b5
  rcases le_or_gt i 1 with J | J
  · have := v.monotone J
    omega
  · have := v.monotone (show 2 ≤ i by omega)
    omega

end OMA.A218616Proof

open OMA.A218616Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a218616.main := by
  refine ⟨rfl, fun m => ⟨row_contents m, U m⟩, fun i => ?_⟩
  exact ⟨appears_at_or_before i i (b i), G i⟩
