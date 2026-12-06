import OMAStatements.S_mo_195655

open OMA.S_mo_195655

namespace OMA.P_mo_195655

set_option maxHeartbeats 4000000 in
theorem pairval : ∀ a b : Column, ∀ i j : Fin 5,
    RootMove a b i j → pairing a i j = 5 ∨ pairing a i j = -5 := by
  decide

set_option maxHeartbeats 4000000 in
theorem cover : ∀ a b : Column, Above a b →
    ∃ (c : Column) (i j : Fin 5), RootMove a c i j ∧
      rank a = rank c + 1 ∧ Below b c := by
  decide

theorem col_mem : ∀ a : Column, InInterval a ↔ a ∈ columns := by
  decide

theorem equal_rank : ∀ a b : Column, Below b a → rank a = rank b → a = b := by
  decide

theorem rank_mono : ∀ a b : Column, Below b a → rank b ≤ rank a := by
  decide

theorem below_refl (a : Column) : Below a a := ⟨le_rfl, le_rfl⟩

theorem below_trans {a b c : Column} (h : Below a b) (k : Below b c) :
    Below a c := ⟨le_trans h.1 k.1, le_trans h.2 k.2⟩

theorem time_bounds (q : ℚ) (hq : q ∈ times) : 0 < q ∧ q < 1 := by
  simp [times] at hq
  rcases hq with h | h | h | h <;> subst q <;> norm_num

theorem time_integral (q : ℚ) (hq : q ∈ times) {a b : Column} {i j : Fin 5}
    (h : RootMove a b i j) : ∃ m : ℤ, q * (pairing a i j : ℚ) = m := by
  rcases pairval a b i j h with hp | hp <;> rw [hp] <;>
    simp [times] at hq <;> rcases hq with hq | hq | hq | hq <;>
    subst q
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-2, by norm_num⟩
  · exact ⟨-3, by norm_num⟩
  · exact ⟨-4, by norm_num⟩

theorem integral_time (q : ℚ) (h0 : 0 < q) (h1 : q < 1)
    {a b : Column} {i j : Fin 5} (h : RootMove a b i j)
    (hm : ∃ m : ℤ, q * (pairing a i j : ℚ) = m) : q ∈ times := by
  obtain ⟨m, hm⟩ := hm
  rcases pairval a b i j h with hp | hp
  · rw [hp] at hm
    push_cast at hm
    have ml : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℚ) < (m : ℚ) by linarith)
    have mu : m < (5 : ℤ) := by exact_mod_cast (show (m : ℚ) < 5 by linarith)
    have he : q = (m : ℚ) / 5 := by linarith
    interval_cases m <;> simp [he, times] <;> norm_num
  · rw [hp] at hm
    push_cast at hm
    have ml : (-5 : ℤ) < m := by exact_mod_cast (show (-5 : ℚ) < (m : ℚ) by linarith)
    have mu : m < (0 : ℤ) := by exact_mod_cast (show (m : ℚ) < 0 by linarith)
    have he : q = -(m : ℚ) / 5 := by linarith
    interval_cases m <;> simp [he, times] <;> norm_num

theorem chain_time {q : ℚ} (h0 : 0 < q) (h1 : q < 1)
    {a b : Column} {n : ℕ} (h : RootChain q a b n) (hn : 0 < n) :
    q ∈ times := by
  cases h with
  | nil => omega
  | cons i j move integral rest => exact integral_time q h0 h1 move integral

theorem build_chain (q : ℚ) (hq : q ∈ times) (n : ℕ) :
    ∀ a b : Column, Below b a → rank a - rank b = n → RootChain q a b n := by
  induction n with
  | zero =>
    intro a b hab hn
    have h := rank_mono a b hab
    have e := equal_rank a b hab (by omega)
    subst b
    exact RootChain.nil a
  | succ n ih =>
    intro a b hab hn
    obtain ⟨c, i, j, move, eq, hbc⟩ := cover a b ⟨hab, by omega⟩
    have rest := ih c b hbc (by omega)
    exact RootChain.cons i j move (time_integral q hq move) rest

theorem tail_equiv (rest : Changes) : ∀ (a : Column) (p : ℚ), 0 ≤ p → p < 1 →
    (LSTail a p rest ↔ ListedTail a p rest) := by
  induction rest with
  | nil =>
    intro a p hp hp1
    simp [LSTail, ListedTail, hp1]
  | cons x xs ih =>
    obtain ⟨q, b⟩ := x
    intro a p hp hp1
    constructor
    · intro h
      obtain ⟨hpq, hq1, hb, hab, hchain, htail⟩ := h
      have hq0 : 0 < q := lt_of_le_of_lt hp hpq
      exact ⟨hpq, chain_time hq0 hq1 hchain (by have := hab.2; omega),
        (col_mem b).mp hb, hab, (ih b q hq0.le hq1).mp htail⟩
    · intro h
      obtain ⟨hpq, hq, hb, hab, htail⟩ := h
      obtain ⟨hq0, hq1⟩ := time_bounds q hq
      exact ⟨hpq, hq1, (col_mem b).mpr hb, hab,
        build_chain q hq _ a b hab.1 rfl, (ih b q hq0.le hq1).mpr htail⟩

theorem dir_below (rest : Changes) : ∀ a p t, ListedTail a p rest →
    Below (directionAt a t rest) a := by
  induction rest with
  | nil => intro a p t h; exact below_refl a
  | cons x xs ih =>
    obtain ⟨q,b⟩ := x
    intro a p t h
    obtain ⟨hpq, hq, hb, hab, ht⟩ := h
    simp only [directionAt]
    split
    · exact below_refl a
    · exact below_trans (ih b q t ht) hab.1

theorem dir_interval (rest : Changes) : ∀ a p t, InInterval a → ListedTail a p rest →
    InInterval (directionAt a t rest) := by
  induction rest with
  | nil => intro a p t ha h; exact ha
  | cons x xs ih =>
    obtain ⟨q,b⟩ := x
    intro a p t ha h
    obtain ⟨hpq, hq, hb, hab, ht⟩ := h
    simp only [directionAt]
    split
    · exact ha
    · exact ih b q t ((col_mem b).mpr hb) ht

theorem dir_mono (rest : Changes) : ∀ a p t u, t ≤ u → ListedTail a p rest →
    Below (directionAt a u rest) (directionAt a t rest) := by
  induction rest with
  | nil => intro a p t u h ht; exact below_refl a
  | cons x xs ih =>
    obtain ⟨q,b⟩ := x
    intro a p t u h hu
    obtain ⟨hpq, hq, hb, hab, ht⟩ := hu
    simp only [directionAt]
    by_cases hut : u < q
    · rw [if_pos hut, if_pos (lt_of_le_of_lt h hut)]
      exact below_refl a
    · rw [if_neg hut]
      split
      · exact below_trans (dir_below xs b q u ht) hab.1
      · exact ih b q t u h ht

def witness : MatrixPoint := fun i j =>
  if i = 0 then 1 else if j.val < 2 then 0 else if j.val = 2 then 1 else 2

theorem witness_rich : OnRichardson witness := by
  unfold OnRichardson
  norm_num [plucker, witness, left, right]

theorem witness_nonzero : ∀ c : Column, InInterval c → plucker witness c ≠ 0 := by
  intro c h
  fin_cases c <;> first | (exfalso; exact (by decide : ¬ InInterval _) h) | norm_num [plucker, witness, left, right]

end OMA.P_mo_195655

open OMA.P_mo_195655

theorem OMA.solution : type_of% @OMA.S_mo_195655.main := by
  refine ⟨by unfold endpoint; decide, by unfold endpoint; decide, ?_, ?_⟩
  · intro a rest
    exact and_congr (col_mem a) (tail_equiv rest a 0 le_rfl (by norm_num))
  · intro a rest h
    have ht := (tail_equiv rest a 0 le_rfl (by norm_num)).mp h.2
    have hi : ∀ i : Fin 5, InInterval (slotColumn a rest i) := fun i =>
      dir_interval rest a 0 _ h.1 ht
    refine ⟨hi, ?_, witness, witness_rich, ?_⟩
    · intro i j hij
      apply dir_mono rest a 0 _ _ _ ht
      have hh : (i.val : ℚ) ≤ (j.val : ℚ) := by exact_mod_cast hij
      linarith
    · unfold monomial
      exact Finset.prod_ne_zero_iff.mpr fun i _ => witness_nonzero _ (hi i)
