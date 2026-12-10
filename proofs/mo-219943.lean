import OMAStatements.S_mo_219943

open OMA.S_mo_219943

namespace OMA.P_mo_219943

private lemma wordWeight_append (u v : List FibChar) :
    wordWeight (u ++ v) = wordWeight u + wordWeight v := by
  induction u with
  | nil => simp [wordWeight]
  | cons c cs ih =>
      simp only [List.cons_append, wordWeight, ih]
      omega

private lemma part1 (u v : List FibChar) (h : Covers u v) :
    wordWeight v = wordWeight u + 1 := by
  rcases h with ⟨k, rest, rfl, rfl⟩ | ⟨k, rest, rfl, rfl⟩
  · simp only [wordWeight_append, wordWeight, FibChar.val]
    omega
  · simp only [wordWeight_append, wordWeight, FibChar.val]
    omega

private lemma wordsOfWeight_props :
    ∀ n : ℕ,
      (wordsOfWeight n).length = Nat.fib (n + 1) ∧
      (∀ w ∈ wordsOfWeight n, wordWeight w = n) ∧
      (wordsOfWeight n).Nodup
  | 0 => by
      simp [wordsOfWeight, wordWeight, Nat.fib]
  | 1 => by
      simp [wordsOfWeight, wordWeight, FibChar.val, Nat.fib]
  | n + 2 => by
      have ih1 := wordsOfWeight_props (n + 1)
      have ih0 := wordsOfWeight_props n
      refine ⟨?_, ?_, ?_⟩
      · simp only [wordsOfWeight, List.length_append, List.length_map, ih1.1, ih0.1]
        have hfib : Nat.fib (n + 2 + 1) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := by
          rw [show n + 2 + 1 = (n + 1) + 2 from by omega, Nat.fib_add_two]
        omega
      · intro w hw
        simp only [wordsOfWeight, List.mem_append, List.mem_map] at hw
        rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · simp only [wordWeight, FibChar.val, ih1.2.1 u hu]
          omega
        · simp only [wordWeight, FibChar.val, ih0.2.1 u hu]
          omega
      · simp only [wordsOfWeight]
        rw [List.nodup_append]
        refine ⟨ih1.2.2.map (fun _ _ h => (List.cons.inj h).2),
                ih0.2.2.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
        intro a ha b hb hab
        simp only [List.mem_map] at ha hb
        rcases ha with ⟨_, _, rfl⟩
        rcases hb with ⟨_, _, rfl⟩
        cases hab

private lemma cfMap_pos (w : List FibChar) (τ : ℝ) (hτ : 0 < τ) : 0 < cfMap w τ := by
  induction w with
  | nil => exact hτ
  | cons c cs ih =>
      simp only [cfMap]
      have hc : (0 : ℝ) < (c.val : ℝ) := by
        cases c <;> simp [FibChar.val]
      exact div_pos one_pos (by linarith)

private lemma part3 (w : List FibChar) (τ : ℝ) (hw : w ≠ []) (hτ : 0 < τ) :
    0 < cfMap w τ ∧ cfMap w τ < 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c cs =>
      refine ⟨cfMap_pos (c :: cs) τ hτ, ?_⟩
      simp only [cfMap]
      have htail : 0 < cfMap cs τ := cfMap_pos cs τ hτ
      have hc : (1 : ℝ) ≤ (c.val : ℝ) := by
        cases c <;> norm_num [FibChar.val]
      have hden : (1 : ℝ) < (c.val : ℝ) + cfMap cs τ := by linarith
      exact (div_lt_one (by linarith)).mpr hden

private lemma part4 :
    cfMap [FibChar.one] ((Real.sqrt 5 - 1) / 2) = (Real.sqrt 5 - 1) / 2 ∧
    cfMap [FibChar.two] (Real.sqrt 2 - 1) = Real.sqrt 2 - 1 ∧
    cfMap [FibChar.one, FibChar.one, FibChar.two, FibChar.one] ((2 * Real.sqrt 6 - 2) / 5) =
      (2 * Real.sqrt 6 - 2) / 5 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hp5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hp2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hp6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [cfMap, FibChar.val, Nat.cast_one]
    have hden : (1 : ℝ) + (Real.sqrt 5 - 1) / 2 ≠ 0 := by linarith
    rw [div_eq_iff hden]
    nlinarith [hs5]
  · simp only [cfMap, FibChar.val, Nat.cast_ofNat]
    have hden : (2 : ℝ) + (Real.sqrt 2 - 1) ≠ 0 := by linarith
    field_simp [hden]
    nlinarith [hs2]
  · simp only [cfMap, FibChar.val, Nat.cast_one, Nat.cast_ofNat]
    set τ : ℝ := (2 * Real.sqrt 6 - 2) / 5
    have hτ_pos : 0 < τ := by
      dsimp [τ]
      have hlt : (1 : ℝ) < Real.sqrt 6 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hq : 5 * τ ^ 2 + 4 * τ - 4 = 0 := by
      dsimp [τ]
      nlinarith [hs6]
    have h1 : (1 : ℝ) + τ ≠ 0 := by linarith
    have h2 : (2 : ℝ) + 1 / (1 + τ) ≠ 0 := by positivity
    have h3 : (1 : ℝ) + 1 / (2 + 1 / (1 + τ)) ≠ 0 := by positivity
    have h4 : (1 : ℝ) + 1 / (1 + 1 / (2 + 1 / (1 + τ))) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
    nlinarith [hq]

end OMA.P_mo_219943

theorem OMA.solution : type_of% @OMA.S_mo_219943.main :=
  ⟨OMA.P_mo_219943.part1, OMA.P_mo_219943.wordsOfWeight_props,
   OMA.P_mo_219943.part3, OMA.P_mo_219943.part4⟩
