import OMAStatements.S_oeis_a361747

-- Problem: oeis-a361747
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a361747.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A361747

open OMA.S_oeis_a361747

def B : ℕ → ℕ
  | 0 => 0
  | d + 1 => 3 * B d + 1

theorem bpower (d : ℕ) : 2 * B d + 1 = 3 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ, ← ih]
    change 2 * (3 * B d + 1) + 1 = (2 * B d + 1) * 3
    omega

private def lowTrit (n : ℕ) : ℤ := if n % 3 = 2 then -1 else (n % 3 : ℕ)

private theorem bt_cons {n : ℕ} (h : 0 < n) :
    bt n = lowTrit n :: bt ((n + 1) / 3) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [bt]
    unfold lowTrit
    split
    · simp
    · simp [show (m + 1) / 3 = (m + 1 + 1) / 3 by omega]

private theorem bt_low_one (t : ℕ) : bt (3 * t + 1) = 1 :: bt t := by
  rw [bt_cons (by omega)]
  obtain hm : (3 * t + 1) % 3 = 1 := by omega
  obtain hq : (3 * t + 1 + 1) / 3 = t := by omega
  simp [lowTrit, hm, hq]

private theorem bt_low_neg (t : ℕ) : bt (3 * t + 2) = -1 :: bt (t + 1) := by
  rw [bt_cons (by omega)]
  obtain hm : (3 * t + 2) % 3 = 2 := by omega
  obtain hq : (3 * t + 2 + 1) / 3 = t + 1 := by omega
  simp [lowTrit, hm, hq]

private theorem bt_low_zero (t : ℕ) : bt (3 * t + 3) = 0 :: bt (t + 1) := by
  rw [bt_cons (by omega)]
  obtain hm : (3 * t + 3) % 3 = 0 := by omega
  obtain hq : (3 * t + 3 + 1) / 3 = t + 1 := by omega
  simp [lowTrit, hm, hq]

private theorem share_cons {x y u v : ℕ} {a b : ℤ}
    (hx : bt x = a :: bt u) (hy : bt y = b :: bt v) :
    Share x y ↔ a = b ∨ Share u v := by
  unfold Share
  rw [hx, hy]
  change (∃ p ∈ (a, b) :: (bt u).zip (bt v), p.1 = p.2) ↔ _
  simp only [List.mem_cons]
  constructor
  · rintro ⟨p, hp | hp, he⟩
    · subst p
      exact Or.inl he
    · exact Or.inr ⟨p, hp, he⟩
  · rintro (he | ⟨p, hp, he⟩)
    · exact ⟨(a,b), Or.inl rfl, he⟩
    · exact ⟨p, Or.inr hp, he⟩

theorem share_band {d x y : ℕ} (hx : B d < x) (hx' : x ≤ B (d + 1))
    (hy : B d < y) (hy' : y ≤ B (d + 1)) : Share x y := by
  induction d generalizing x y with
  | zero =>
    change 0 < x at hx
    change 0 < y at hy
    change x ≤ 1 at hx'
    change y ≤ 1 at hy'
    have ex : x = 1 := by omega
    have ey : y = 1 := by omega
    rw [ex, ey]
    exact (share_cons (bt_cons (by decide : 0 < 1)) (bt_cons (by decide : 0 < 1))).2
      (Or.inl rfl)
  | succ d ih =>
    apply (share_cons (bt_cons (by omega : 0 < x)) (bt_cons (by omega : 0 < y))).2
    right
    apply ih
    · change 3 * B d + 1 < x at hx
      omega
    · change x ≤ 3 * B (d + 1) + 1 at hx'
      omega
    · change 3 * B d + 1 < y at hy
      omega
    · change y ≤ 3 * B (d + 1) + 1 at hy'
      omega

private theorem boundary_one_all (d : ℕ) : ¬ Share (B d) (B d + 1) := by
  induction d with
  | zero => simp [Share, B, bt]
  | succ d ih =>
    have hs := share_cons (bt_low_one (B d)) (bt_low_neg (B d))
    change ¬ Share (3 * B d + 1) (3 * B d + 2)
    rw [hs]
    simp [ih]

theorem boundary_one (d : ℕ) (_hd : 1 ≤ d) : ¬ Share (B d) (B d + 1) :=
  boundary_one_all d

theorem boundary_two (d : ℕ) (hd : 1 ≤ d) : ¬ Share (B d) (B d + 2) := by
  cases d with
  | zero => omega
  | succ d =>
    change ¬ Share (3 * B d + 1) (3 * B d + 3)
    rw [share_cons (bt_low_one (B d)) (bt_low_zero (B d))]
    simp [boundary_one_all]

theorem boundary_three (d : ℕ) (hd : 1 ≤ d) : Share (B d) (B d + 3) := by
  cases d with
  | zero => omega
  | succ d =>
    change Share (3 * B d + 1) (3 * B d + 1 + 3)
    rw [show 3 * B d + 1 + 3 = 3 * (B d + 1) + 1 by omega]
    exact (share_cons (bt_low_one (B d)) (bt_low_one (B d + 1))).2 (Or.inl rfl)

noncomputable def history (n : ℕ) : List ℕ := terms (n - 1)

def Full (n : ℕ) : Prop := ∀ c, c ∈ history n ↔ 0 < c ∧ c ≤ n

def Band (u v : ℕ) : Prop :=
  ∀ x y, u < x → x ≤ v → u < y → y ≤ v → Share x y

theorem history_step {n : ℕ} (hn : 0 < n) :
    history (n + 1) = next (history n) :: history n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp [history, terms]

theorem least_step {l : List ℕ} {c : ℕ} (hc : 0 < c) (hu : c ∉ l)
    (hs : Share (l.headD 0) c)
    (hm : ∀ j, 0 < j → j < c → j ∉ l → ¬ Share (l.headD 0) j) :
    next l = c := by
  let S : Set ℕ := {j | 0 < j ∧ j ∉ l ∧ Share (l.headD 0) j}
  have hcS : c ∈ S := ⟨hc, hu, hs⟩
  change sInf S = c
  apply le_antisymm (Nat.sInf_le hcS)
  apply le_csInf ⟨c, hcS⟩
  intro j hj
  by_contra! h
  exact hm j hj.1 h hj.2.1 hj.2.2

theorem after_pick {n c : ℕ} (hn : 0 < n) (h : next (history n) = c) :
    a (n + 1) = c ∧ ∀ j, j ∈ history (n + 1) ↔ j = c ∨ j ∈ history n := by
  have hh := history_step hn
  rw [h] at hh
  constructor
  · change (history (n + 1)).headD 0 = c
    simp [hh]
  · simp [hh]

theorem take_succ {n : ℕ} (hn : 0 < n) (hf : Full n) (hs : Share (a n) (n + 1)) :
    a (n + 1) = n + 1 ∧ Full (n + 1) := by
  have h : next (history n) = n + 1 := by
    apply least_step (l := history n) (by omega) (by rw [hf]; omega) hs
    intro j hj hj' hu
    exact False.elim (hu ((hf j).2 ⟨hj, by omega⟩))
  obtain ⟨ha, hm⟩ := after_pick hn h
  refine ⟨ha, fun j => ?_⟩
  rw [hm, hf]
  omega

theorem walk {u v m : ℕ} (hb : Band u v) (hm : 0 < m) (hm' : u < m)
    (hhead : a m = m) (hused : Full m) :
    ∀ j, m ≤ j → j ≤ v → a j = j ∧ Full j := by
  intro j
  induction j with
  | zero => intro hj; omega
  | succ j ih =>
    intro hj hv
    rcases Nat.eq_or_lt_of_le hj with he | he
    · simpa [← he] using And.intro hhead hused
    · obtain ⟨ha, hf⟩ := ih (by omega) (by omega)
      apply take_succ (by omega) hf
      rw [ha]
      exact hb _ _ (by omega) (by omega) (by omega) hv

open Classical in
theorem count_step (j : ℕ) :
    startCount (j + 1) = startCount j + (if IsStart (j + 1) then 1 else 0) := by
  classical
  unfold startCount
  rw [Finset.range_add_one]
  by_cases h : IsStart (j + 1) <;> simp [Finset.filter_insert, h]

theorem count_flat {m n : ℕ} (hm : m ≤ n)
    (h : ∀ j, m < j → j ≤ n → ¬ IsStart j) : startCount n = startCount m := by
  induction n with
  | zero => have : m = 0 := by omega
            simp [this]
  | succ n ih =>
    by_cases he : m = n + 1
    · simp [he]
    · rw [count_step, if_neg (h _ (by omega) (by omega)), Nat.add_zero]
      exact ih (by omega) (fun j hj hj' => h j hj (by omega))

def Covered (v : ℕ) : Prop :=
  ∀ n k, n ≤ v → IsStart n → n < k → 2*k < 3^(startCount n + 2) + 1 → IsFixed k

theorem seed : Full 7 ∧ a 7 = 7 ∧ ∀ j, j ≤ 7 → (IsFixed j ↔ j = 1 ∨ j = 7) := by
  have head (j : ℕ) : a j = (history j).headD 0 := rfl
  have h1 : history 1 = [1] := rfl
  have h2 : history 2 = [4, 1] := by
    rw [history_step (n := 1) (by decide), h1]
    congr 1
    apply least_step (by decide) (by decide)
    · simp [Share, bt, List.zip, List.zipWith]
    · intro j hj hlt hu
      interval_cases j <;> first | exact (hu (by decide)).elim | simp [Share, bt, List.zip, List.zipWith]
  have h3 : history 3 = [2, 4, 1] := by
    rw [history_step (n := 2) (by decide), h2]
    congr 1
    apply least_step (by decide) (by decide)
    · simp [Share, bt, List.zip, List.zipWith]
    · intro j hj hlt hu
      have he : j = 1 := by omega
      subst j
      exact (hu (by decide)).elim
  have h4 : history 4 = [3, 2, 4, 1] := by
    rw [history_step (n := 3) (by decide), h3]
    congr 1
    apply least_step (by decide) (by decide)
    · simp [Share, bt, List.zip, List.zipWith]
    · intro j hj hlt hu
      interval_cases j <;> exact (hu (by decide)).elim
  have h5 : history 5 = [6, 3, 2, 4, 1] := by
    rw [history_step (n := 4) (by decide), h4]
    congr 1
    apply least_step (by decide) (by decide)
    · simp [Share, bt, List.zip, List.zipWith]
    · intro j hj hlt hu
      interval_cases j <;> first | exact (hu (by decide)).elim | simp [Share, bt, List.zip, List.zipWith]
  have h6 : history 6 = [5, 6, 3, 2, 4, 1] := by
    rw [history_step (n := 5) (by decide), h5]
    congr 1
    apply least_step (by decide) (by decide)
    · simp [Share, bt, List.zip, List.zipWith]
    · intro j hj hlt hu
      interval_cases j <;> exact (hu (by decide)).elim
  have h7 : history 7 = [7, 5, 6, 3, 2, 4, 1] := by
    rw [history_step (n := 6) (by decide), h6]
    congr 1
    apply least_step (by decide) (by decide)
    · simp [Share, bt, List.zip, List.zipWith]
    · intro j hj hlt hu
      interval_cases j <;> exact (hu (by decide)).elim
  refine ⟨?_, by simp [head, h7], ?_⟩
  · intro c
    simp [h7]
    omega
  · intro j hj
    interval_cases j <;> simp [IsFixed, head, h1, h2, h3, h4, h5, h6, h7]

theorem transition {u v : ℕ} (hu : 0 < u) (hv : u + 4 ≤ v)
    (hf : Full u) (ha : a u = u) (hb : Band u v)
    (h₁ : ¬ Share u (u + 1)) (h₂ : ¬ Share u (u + 2)) (h₃ : Share u (u + 3)) :
    (∀ j, u < j → j ≤ v → (IsFixed j ↔ u + 4 ≤ j)) ∧ Full v := by
  have head (j : ℕ) : (history j).headD 0 = a j := rfl
  have pick₁ : next (history u) = u + 3 := by
    apply least_step (l := history u) (by omega) (by rw [hf]; omega) (by simpa only [head, ha] using h₃)
    intro j hj hj' hm
    rw [hf] at hm
    rw [head, ha]
    rcases (show j = u+1 ∨ j = u+2 by omega) with rfl | rfl <;> assumption
  obtain ⟨a₁, m₁⟩ := after_pick hu pick₁
  have pick₂ : next (history (u+1)) = u+1 := by
    apply least_step (l := history (u+1)) (by omega) (by rw [m₁, hf]; omega)
    · rw [head, a₁]
      exact hb _ _ (by omega) (by omega) (by omega) (by omega)
    · intro j hj hj' hm
      rw [m₁, hf] at hm
      omega
  obtain ⟨a₂, m₂⟩ := after_pick (by omega) pick₂
  change a (u+2) = u+1 at a₂
  have pick₃ : next (history (u+2)) = u+2 := by
    apply least_step (l := history (u+2)) (by omega) (by rw [m₂, m₁, hf]; omega)
    · rw [head, a₂]
      exact hb _ _ (by omega) (by omega) (by omega) (by omega)
    · intro j hj hj' hm
      rw [m₂, m₁, hf] at hm
      omega
  obtain ⟨a₃, m₃⟩ := after_pick (by omega) pick₃
  change a (u+3) = u+2 at a₃
  have f₃ : Full (u+3) := by
    intro j
    rw [m₃, m₂, m₁, hf]
    omega
  have s₄ : Share (a (u+3)) (u+4) := by
    rw [a₃]
    exact hb _ _ (by omega) (by omega) (by omega) hv
  obtain ⟨a₄, f₄⟩ := take_succ (by omega) f₃ s₄
  have line := walk hb (by omega) (by omega) a₄ f₄
  refine ⟨?_, (line v hv le_rfl).2⟩
  intro j hj hj'
  by_cases h : u + 4 ≤ j
  · exact iff_of_true ⟨by omega, (line j h hj').1⟩ h
  · apply iff_of_false _ h
    intro hfixed
    obtain ⟨_, hjval⟩ := hfixed
    rcases (show j = u + 1 ∨ j = u + 2 ∨ j = u + 3 by omega) with rfl | rfl | rfl <;> omega

theorem extend {u v c : ℕ} (hu : 1 ≤ u) (hv : u + 4 ≤ v)
    (h : ∀ j, u < j → j ≤ v → (IsFixed j ↔ u + 4 ≤ j))
    (hc : startCount u = c) (hprev : Covered u) (hp : 2*v + 1 = 3^(c+1+2)) :
    startCount v = c + 1 ∧ Covered v := by
  have starts (j : ℕ) (hj : u < j) (hbound : j ≤ v) : IsStart j ↔ j = u+4 := by
    constructor
    · rintro ⟨_, hfix, hpred⟩
      have hlow := (h j hj hbound).1 hfix
      by_contra hn
      apply hpred
      exact (h (j-1) (by omega) (by omega)).2 (by omega)
    · rintro rfl
      refine ⟨by omega, (h _ (by omega) hbound).2 le_rfl, ?_⟩
      intro hpred
      have := (h (u+4-1) (by omega) (by omega)).1 hpred
      omega
  have old : startCount (u+3) = startCount u :=
    count_flat (by omega) (fun j hj hj' hs => by have := (starts j hj (by omega)).1 hs; omega)
  have fresh : IsStart (u+4) := (starts _ (by omega) hv).2 rfl
  have count : startCount (u+4) = c+1 := by
    rw [count_step (u+3), if_pos fresh, old, hc]
  have tailCount : startCount v = startCount (u+4) :=
    count_flat hv (fun j hj hj' hs => by have := (starts j (by omega) hj').1 hs; omega)
  refine ⟨tailCount.trans count, ?_⟩
  intro n k hn hs hnk hk
  by_cases hn' : n ≤ u
  · exact hprev n k hn' hs hnk hk
  · have he := (starts n (by omega) hn).1 hs
    subst n
    rw [count, ← hp] at hk
    exact (h k (by omega) (by omega)).2 (by omega)

theorem initial (hb : Band 4 13) :
    a 13 = 13 ∧ Full 13 ∧ startCount 13 = 1 ∧ Covered 13 := by
  obtain ⟨hfull, hhead, small⟩ := seed
  have line := walk hb (by decide : 0 < 7) (by decide) hhead hfull
  have fixed (j : ℕ) (hj : j ≤ 13) : IsFixed j ↔ j = 1 ∨ 7 ≤ j := by
    by_cases hj' : j ≤ 7
    · rw [small j hj']
      omega
    · exact iff_of_true ⟨by omega, (line _ (by omega) hj).1⟩ (Or.inr (by omega))
  have starts (j : ℕ) (hj : j ≤ 13) : IsStart j ↔ j = 7 := by
    unfold IsStart
    rw [fixed j hj, fixed (j-1) (by omega)]
    omega
  have zero : startCount 0 = 0 := by
    classical
    have hz : ¬ IsStart 0 := by simp [IsStart]
    simp [startCount, hz]
  have six : startCount 6 = startCount 0 :=
    count_flat (by decide) (fun j _ hj hs => by have := (starts j (by omega)).1 hs; omega)
  have seven : startCount 7 = 1 := by
    rw [count_step 6, if_pos ((starts 7 (by decide)).2 rfl), six, zero]
  have last : startCount 13 = startCount 7 :=
    count_flat (by decide) (fun j hj hj' hs => by have := (starts j hj').1 hs; omega)
  refine ⟨(line 13 (by decide) le_rfl).1, (line 13 (by decide) le_rfl).2, last.trans seven, ?_⟩
  intro n k hn hs hnk hk
  have he := (starts n hn).1 hs
  subst n
  rw [seven] at hk
  norm_num at hk
  exact (fixed k (by omega)).2 (Or.inr (by omega))

theorem index_le_boundary (d : ℕ) : d ≤ B d := by
  induction d with
  | zero => decide
  | succ d ih =>
    change d + 1 ≤ 3 * B d + 1
    omega

theorem endpoints (t : ℕ) :
    a (B (t+3)) = B (t+3) ∧ Full (B (t+3)) ∧
    startCount (B (t+3)) = t+1 ∧ Covered (B (t+3)) := by
  induction t with
  | zero =>
    apply initial
    intro x y hx hx' hy hy'
    exact share_band (d := 2) hx hx' hy hy'
  | succ t ih =>
    let u := B (t+3)
    let v := B (t+3+1)
    have huv : v = 3*u+1 := rfl
    have hu : t+3 ≤ u := index_le_boundary _
    have hv : u+4 ≤ v := by omega
    obtain ⟨ha, hf, hc, hprev⟩ := ih
    have hb : Band u v := fun _ _ hx hx' hy hy' => share_band hx hx' hy hy'
    obtain ⟨h, hfull⟩ := transition (by omega : 0 < u) hv hf ha hb
      (boundary_one _ (by omega)) (boundary_two _ (by omega)) (boundary_three _ (by omega))
    have hp : 2*v+1 = 3^(t+1+1+2) := bpower (t+3+1)
    obtain ⟨hcount, hcovered⟩ := extend (by omega) hv h hc hprev hp
    exact ⟨((h v (by omega) le_rfl).2 hv).2, hfull, hcount, hcovered⟩

end A361747

theorem OMA.solution : type_of% @OMA.S_oeis_a361747.main := by
  intro n k hs hnk hk
  have bound := A361747.index_le_boundary (n+3)
  exact (A361747.endpoints n).2.2.2 n k (by omega) hs hnk hk
