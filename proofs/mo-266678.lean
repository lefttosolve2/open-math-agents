import OMAStatements.S_mo_266678

-- Problem: Elementary proof of a purely combinatorial result
-- Upstream: formal-conjectures statements/mo-266678.lean:0 (declaration OMA.S_mo_266678.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: see the proof comments

open Function

namespace OMA.S_mo_266678



theorem emod_char (n x q r : ℤ) (h : x = r + n * q) (h0 : 0 ≤ r) (h1 : r < n) :
    x % n = r := by
  subst h
  rw [Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt h0 h1

theorem emod_succ_cases (n : ℤ) (hn : 0 < n) (x : ℤ) :
    (x % n = n - 1 ∧ (x + 1) % n = 0) ∨ (x % n < n - 1 ∧ (x + 1) % n = x % n + 1) := by
  have h := Int.emod_add_mul_ediv x n
  have h0 := Int.emod_nonneg x (ne_of_gt hn)
  have h1 := Int.emod_lt_of_pos x hn
  generalize x % n = r at h h0 h1 ⊢
  generalize x / n = q at h
  rcases lt_or_eq_of_le (show r ≤ n - 1 by omega) with hr | hr
  · right
    exact ⟨hr, emod_char n (x + 1) q (r + 1) (by linear_combination -h) (by omega) (by omega)⟩
  · left
    exact ⟨hr, emod_char n (x + 1) (q + 1) 0 (by linear_combination hr - h) le_rfl hn⟩

theorem emod_pred (n : ℤ) (hn : 0 < n) (y : ℤ) (h : y % n = 0) : (y - 1) % n = n - 1 := by
  have h2 := Int.emod_add_mul_ediv y n
  rw [h] at h2
  exact emod_char n (y - 1) (y / n - 1) (n - 1) (by linear_combination -h2) (by omega) (by omega)

theorem emod_succ_top (n : ℤ) (hn : 0 < n) (y : ℤ) (h : y % n = n - 1) : (y + 1) % n = 0 := by
  rcases emod_succ_cases n hn y with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · omega

theorem ep_succ (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (x : ℤ) :
    (x % n = (n:ℤ) - 1 ∧ endpoint n a s (x + 1) = endpoint n a s x ∧ (x + 1) % n = 0) ∨
    (x % n < (n:ℤ) - 1 ∧ endpoint n a s x + 1 ≤ endpoint n a s (x + 1) ∧
      (x + 1) % n = x % n + 1) := by
  have hn0 : (0:ℤ) < n := by omega
  have h0 := Int.emod_nonneg x (ne_of_gt hn0)
  rcases emod_succ_cases n hn0 x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1, ?_, h2⟩
    unfold endpoint
    rw [h2]
    split_ifs <;> omega
  · right
    refine ⟨h1, ?_, h2⟩
    unfold endpoint
    rw [h2]
    split_ifs <;> omega

theorem ep_le_succ (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (x : ℤ) :
    endpoint n a s x ≤ endpoint n a s (x + 1) := by
  rcases ep_succ n a s hn hs1 hs x with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega

theorem ep_mono (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) :
    Monotone (endpoint n a s) :=
  monotone_int_of_le_succ (ep_le_succ n a s hn hs1 hs)

theorem ep_add2 (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (x : ℤ) :
    endpoint n a s x + 1 ≤ endpoint n a s (x + 2) := by
  have e : x + 2 = (x + 1) + 1 := by ring
  rw [e]
  rcases ep_succ n a s hn hs1 hs x with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases ep_succ n a s hn hs1 hs (x + 1) with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
    · rw [h3] at h4; omega
    · omega
  · have := ep_le_succ n a s hn hs1 hs (x + 1)
    omega

theorem collapse (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (x y : ℤ)
    (hxy : x < y) (h : endpoint n a s x = endpoint n a s y) :
    y = x + 1 ∧ x % n = (n:ℤ) - 1 := by
  have hy : y = x + 1 := by
    by_contra hne
    have h2 := ep_add2 n a s hn hs1 hs x
    have h3 := ep_mono n a s hn hs1 hs (show x + 2 ≤ y by omega)
    omega
  subst hy
  refine ⟨rfl, ?_⟩
  rcases ep_succ n a s hn hs1 hs x with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
  · exact h1
  · omega

theorem gap (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (y : ℤ) :
    endpoint n a s y % n ≠ ((s:ℤ) + a) % n := by
  have hn0 : (0:ℤ) < n := by omega
  have hsn : (s:ℤ) % n = s := Int.emod_eq_of_lt (by omega) (by omega)
  have h0 := Int.emod_nonneg y (ne_of_gt hn0)
  intro h
  unfold endpoint at h
  split_ifs at h with hc
  · have h2 : (y + 0 + (a:ℤ)) % n = ((s:ℤ) + a) % n := by
      rw [show y + 0 + (a:ℤ) = y + a + 0 by ring]; exact h
    have h3 : (y + 0) % (n:ℤ) = (s:ℤ) % n := Int.ModEq.add_right_cancel' (a:ℤ) h2
    rw [add_zero, hsn] at h3
    omega
  · have h2 : (y + 1 + (a:ℤ)) % n = ((s:ℤ) + a) % n := by
      rw [show y + 1 + (a:ℤ) = y + a + 1 by ring]; exact h
    have h3 : (y + 1) % (n:ℤ) = (s:ℤ) % n := Int.ModEq.add_right_cancel' (a:ℤ) h2
    rw [hsn] at h3
    rcases emod_succ_cases n hn0 y with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h5] at h3; omega
    · rw [h5] at h3; omega

theorem preimage (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (y : ℤ)
    (hy : y % n ≠ ((s:ℤ) + a) % n) : ∃ x, endpoint n a s x = y := by
  have hn0 : (0:ℤ) < n := by omega
  by_cases ht : (y - a) % (n:ℤ) < s
  · exact ⟨y - a, by unfold endpoint; rw [if_pos ht]; ring⟩
  · refine ⟨y - a - 1, ?_⟩
    have hne : (y - a) % (n:ℤ) ≠ s := by
      intro h
      apply hy
      have h1 : (y - a) % (n:ℤ) = (s:ℤ) % n := by
        rw [h]; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
      have h2 := Int.ModEq.add_right (a:ℤ) h1
      rw [show y - (a:ℤ) + a = y by ring] at h2
      exact h2
    have hq := Int.emod_add_mul_ediv (y - a) n
    have h1 := Int.emod_lt_of_pos (y - a) hn0
    have h3 : (y - a - 1) % (n:ℤ) = (y - a) % n - 1 :=
      emod_char n (y - a - 1) ((y - a) / n) ((y - a) % n - 1) (by linear_combination -hq)
        (by omega) (by omega)
    unfold endpoint
    rw [h3, if_neg (by omega)]
    ring

theorem ep_add_mul (n a s : ℕ) (x m : ℤ) :
    endpoint n a s (x + n * m) = endpoint n a s x + n * m := by
  unfold endpoint
  rw [Int.add_mul_emod_self_left]
  ring

theorem ep_congr (n a s : ℕ) (x y : ℤ) (h : x % n = y % n) :
    endpoint n a s x % n = endpoint n a s y % n := by
  unfold endpoint
  rw [h]
  exact Int.ModEq.add_right _ (Int.ModEq.add_right _ h)

theorem resinj (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (y y' : ℤ)
    (h : endpoint n a s y % n = endpoint n a s y' % n)
    (h0 : y % n ≠ 0) (h1 : y % n ≠ (n:ℤ) - 1) : y % n = y' % n := by
  have hn0 : (0:ℤ) < n := by omega
  obtain ⟨m, hm⟩ : (n:ℤ) ∣ endpoint n a s y - endpoint n a s y' := Int.ModEq.dvd h.symm
  have he : endpoint n a s (y' + n * m) = endpoint n a s y := by
    rw [ep_add_mul]; linarith
  rcases lt_trichotomy (y' + n * m) y with hlt | heq | hgt
  · obtain ⟨h2, h3⟩ := collapse n a s hn hs1 hs _ _ hlt he
    have h5 := emod_succ_top n hn0 _ h3
    rw [← h2] at h5
    exact absurd h5 h0
  · rw [← heq, Int.add_mul_emod_self_left]
  · obtain ⟨_, h3⟩ := collapse n a s hn hs1 hs _ _ hgt he.symm
    exact absurd h3 h1

theorem seq_snd (n a s : ℕ) (p : ℤ × ℤ) (i : ℕ) :
    ((step n a s)^[i] p).2 = ((step n a s)^[i + 1] p).1 := by
  rw [iterate_succ_apply']; rfl

theorem seq_two (n a s : ℕ) (p : ℤ × ℤ) (i : ℕ) :
    ((step n a s)^[i + 2] p).1 = endpoint n a s ((step n a s)^[i] p).1 := by
  rw [show i + 2 = (i + 1) + 1 from rfl, iterate_succ_apply', iterate_succ_apply']; rfl

theorem proj_iff (n a s : ℕ) (p : ℤ × ℤ) (i : ℕ) :
    projectiveAt n a s p i ↔ ((step n a s)^[i + 1] p).1 = ((step n a s)^[i + 2] p).1 := by
  rw [seq_two, ← seq_snd]; rfl

theorem seq_even (n a s : ℕ) (p : ℤ × ℤ) (k : ℕ) :
    ((step n a s)^[2 * k] p).1 = (endpoint n a s)^[k] p.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring, seq_two, ih, iterate_succ_apply']

theorem seq_odd (n a s : ℕ) (p : ℤ × ℤ) (k : ℕ) :
    ((step n a s)^[2 * k + 1] p).1 = (endpoint n a s)^[k] p.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, seq_two, ih, iterate_succ_apply']

theorem seq_even' (n a s : ℕ) (x z : ℤ) (k : ℕ) :
    ((step n a s)^[2 * k] (x, z)).1 = (endpoint n a s)^[k] x := seq_even n a s (x, z) k

theorem seq_odd' (n a s : ℕ) (x z : ℤ) (k : ℕ) :
    ((step n a s)^[2 * k + 1] (x, z)).1 = (endpoint n a s)^[k] z := seq_odd n a s (x, z) k

theorem seq_img (n a s : ℕ) (p : ℤ × ℤ) (i : ℕ) :
    ∃ t, (endpoint n a s)^[i / 2] t = ((step n a s)^[i] p).1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · exact ⟨p.1, by rw [seq_even, show 2 * k / 2 = k by omega]⟩
  · exact ⟨p.2, by rw [seq_odd, show (2 * k + 1) / 2 = k by omega]⟩

theorem seq_mono (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (p : ℤ × ℤ)
    (h1 : p.1 < p.2) (h2 : p.2 ≤ endpoint n a s p.1) (i : ℕ) :
    ((step n a s)^[i] p).1 ≤ ((step n a s)^[i + 1] p).1 := by
  have key : ∀ i, ((step n a s)^[i] p).1 ≤ ((step n a s)^[i + 1] p).1 ∧
      ((step n a s)^[i + 1] p).1 ≤ ((step n a s)^[i + 2] p).1 := by
    intro i
    induction i with
    | zero =>
      refine ⟨le_of_lt h1, ?_⟩
      rw [seq_two]; exact h2
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      show ((step n a s)^[i + 2] p).1 ≤ ((step n a s)^[(i + 1) + 2] p).1
      rw [seq_two, seq_two]
      exact ep_mono n a s hn hs1 hs ih.1
  exact (key i).1

theorem first_collapse (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (p : ℤ × ℤ)
    (h1 : p.1 < p.2) (h2 : p.2 ≤ endpoint n a s p.1) (i : ℕ)
    (hi : projectiveAt n a s p (i + 1)) (hb : ∀ j < i + 1, ¬ projectiveAt n a s p j) :
    ((step n a s)^[i] p).1 % n = (n:ℤ) - 1 ∧ ((step n a s)^[i + 1] p).1 % n = 0 := by
  have hn0 : (0:ℤ) < n := by omega
  have hlt : ((step n a s)^[i] p).1 < ((step n a s)^[i + 1] p).1 := by
    cases i with
    | zero => exact h1
    | succ j =>
      have hm := seq_mono n a s hn hs1 hs p h1 h2 (j + 1)
      have hnp := hb j (by omega)
      rw [proj_iff] at hnp
      exact lt_of_le_of_ne hm hnp
  rw [proj_iff, show i + 1 + 1 = i + 2 from rfl, seq_two, seq_two] at hi
  obtain ⟨hy, hx⟩ := collapse n a s hn hs1 hs _ _ hlt hi
  refine ⟨hx, ?_⟩
  rw [hy]
  exact emod_succ_top n hn0 _ hx

theorem ep_s (n a s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) :
    endpoint n a s (s:ℤ) = (s:ℤ) + a + 1 := by
  have : (s:ℤ) % n = s := Int.emod_eq_of_lt (by omega) (by omega)
  unfold endpoint; rw [this, if_neg (lt_irrefl _)]

theorem exists_K (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) :
    ∃ k, (endpoint n a s)^[k] ((s:ℤ) + a) % n = 0 ∨
      (endpoint n a s)^[k] ((s:ℤ) + a) % n = (n:ℤ) - 1 := by
  by_contra hno
  push Not at hno
  have hn0 : (0:ℤ) < n := by omega
  have dist : ∀ i l, i < l → (endpoint n a s)^[i] ((s:ℤ) + a) % n ≠
      (endpoint n a s)^[l] ((s:ℤ) + a) % n := by
    intro i
    induction i with
    | zero =>
      intro l hl
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [iterate_succ_apply']
      exact (gap n a s hn hs1 hs _).symm
    | succ i ih =>
      intro l hl h
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [iterate_succ_apply', iterate_succ_apply'] at h
      exact ih l' (by omega) (resinj n a s hn hs1 hs _ _ h (hno i).1 (hno i).2)
  obtain ⟨x, _, y, _, hxy, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 1)) (t := Finset.Ico (0:ℤ) n)
    (f := fun k => (endpoint n a s)^[k] ((s:ℤ) + a) % n) (by simp) (by
      intro k _
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn0⟩)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact dist x y h he
  · exact dist y x h he.symm

theorem T1 (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hKmin : ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
      (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1) :
    ∀ l, l ≤ K → ∀ j, l < j → ∀ y,
      (endpoint n a s)^[j] y % n ≠ (endpoint n a s)^[l] ((s:ℤ) + a) % n := by
  intro l
  induction l with
  | zero =>
    intro _ j hj y
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [iterate_succ_apply']
    exact gap n a s hn hs1 hs _
  | succ l ih =>
    intro hl j hj y
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [iterate_succ_apply', iterate_succ_apply']
    intro h
    have h2 := resinj n a s hn hs1 hs _ _ h.symm (hKmin l (by omega)).1 (hKmin l (by omega)).2
    exact ih (by omega) j' (by omega) y h2.symm

theorem T2 (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) :
    ∀ j y, (∀ l < j, y % n ≠ (endpoint n a s)^[l] ((s:ℤ) + a) % n) →
      ∃ x, (endpoint n a s)^[j] x = y := by
  intro j
  induction j with
  | zero => intro y _; exact ⟨y, rfl⟩
  | succ j ih =>
    intro y hy
    obtain ⟨x1, hx1⟩ := preimage n a s hn hs1 hs y (hy 0 (by omega))
    obtain ⟨x, hx⟩ := ih x1 (fun l hl h => hy (l + 1) (by omega) (by
      rw [← hx1, iterate_succ_apply']; exact ep_congr n a s _ _ h))
    exact ⟨x, by rw [iterate_succ_apply', hx, hx1]⟩

theorem W_lt_V (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hKmin : ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
      (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1) :
    ∀ j ≤ K, (endpoint n a s)^[j] ((s:ℤ) + a) < (endpoint n a s)^[j] ((s:ℤ) + a + 1) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    rw [iterate_succ_apply', iterate_succ_apply']
    refine lt_of_le_of_ne (ep_mono n a s hn hs1 hs (le_of_lt h1)) ?_
    intro h
    exact (hKmin j (by omega)).2 (collapse n a s hn hs1 hs _ _ h1 h).2

theorem between (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) :
    ∀ j y, (endpoint n a s)^[j] ((s:ℤ) + a) < y → y < (endpoint n a s)^[j] ((s:ℤ) + a + 1) →
      ∃ l < j, y % n = (endpoint n a s)^[l] ((s:ℤ) + a) % n := by
  intro j y h1 h2
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := T2 n a s hn hs1 hs j y hc
  have hm := (ep_mono n a s hn hs1 hs).iterate j
  rcases le_or_gt x ((s:ℤ) + a) with h | h
  · have := hm h; rw [hx] at this; omega
  · have := hm (show (s:ℤ) + a + 1 ≤ x by omega); rw [hx] at this; omega

theorem V_ne0 (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hKmin : ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
      (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1) :
    ∀ j < K, (endpoint n a s)^[j] ((s:ℤ) + a + 1) % n ≠ 0 := by
  intro j hj h
  have hn0 : (0:ℤ) < n := by omega
  have hlt := W_lt_V n a s hn hs1 hs K hKmin j (le_of_lt hj)
  have hp := emod_pred n hn0 _ h
  rcases lt_or_eq_of_le (show (endpoint n a s)^[j] ((s:ℤ) + a) ≤
      (endpoint n a s)^[j] ((s:ℤ) + a + 1) - 1 by omega) with h3 | h3
  · obtain ⟨l, hl, hl2⟩ := between n a s hn hs1 hs j _ h3 (by omega)
    exact (hKmin l (by omega)).2 (by rw [← hl2, hp])
  · exact (hKmin j hj).2 (by rw [h3, hp])

theorem V_eq (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hKmin : ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
      (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1)
    (hB : (endpoint n a s)^[K] ((s:ℤ) + a) % n = (n:ℤ) - 1) :
    (endpoint n a s)^[K] ((s:ℤ) + a + 1) = (endpoint n a s)^[K] ((s:ℤ) + a) + 1 := by
  have hn0 : (0:ℤ) < n := by omega
  have hlt := W_lt_V n a s hn hs1 hs K hKmin K le_rfl
  by_contra hne
  have hs0 := emod_succ_top n hn0 _ hB
  obtain ⟨l, hl, hl2⟩ := between n a s hn hs1 hs K ((endpoint n a s)^[K] ((s:ℤ) + a) + 1)
    (by omega) (by omega)
  exact (hKmin l hl).1 (by rw [← hl2, hs0])

theorem dd_low (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hKmin : ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
      (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1) (E : ℕ)
    (hE : ((endpoint n a s)^[K] ((s:ℤ) + a) % n = 0 ∧ E = 2 * K + 1) ∨
      ((endpoint n a s)^[K] ((s:ℤ) + a) % n = (n:ℤ) - 1 ∧ E = 2 * K + 2))
    (i : ℕ) (hi : 1 ≤ i) (h : ((step n a s)^[i] ((s:ℤ), (s:ℤ) + a)).1 % n = 0) : E ≤ i := by
  have hE2 : E ≤ 2 * K + 2 := by rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [seq_even', iterate_succ_apply, ep_s n a s hs1 hs] at h
    by_contra hlt
    exact V_ne0 n a s hn hs1 hs K hKmin k' (by omega) h
  · rw [seq_odd'] at h
    by_contra hlt
    rcases lt_trichotomy k K with hk | hk | hk
    · exact (hKmin k hk).1 h
    · subst hk
      rcases hE with ⟨_, hE⟩ | ⟨hB, hE⟩
      · omega
      · rw [hB] at h; omega
    · omega

theorem dd_hit (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hKmin : ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
      (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1) (E : ℕ)
    (hE : ((endpoint n a s)^[K] ((s:ℤ) + a) % n = 0 ∧ E = 2 * K + 1) ∨
      ((endpoint n a s)^[K] ((s:ℤ) + a) % n = (n:ℤ) - 1 ∧ E = 2 * K + 2)) :
    ((step n a s)^[E] ((s:ℤ), (s:ℤ) + a)).1 % n = 0 := by
  have hn0 : (0:ℤ) < n := by omega
  rcases hE with ⟨hA, rfl⟩ | ⟨hB, rfl⟩
  · rw [seq_odd']; exact hA
  · rw [show 2 * K + 2 = 2 * (K + 1) by ring, seq_even', iterate_succ_apply,
      ep_s n a s hs1 hs, V_eq n a s hn hs1 hs K hKmin hB]
    exact emod_succ_top n hn0 _ hB

theorem fd_up (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hKmin : ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
      (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1) (E : ℕ)
    (hE : ((endpoint n a s)^[K] ((s:ℤ) + a) % n = 0 ∧ E = 2 * K + 1) ∨
      ((endpoint n a s)^[K] ((s:ℤ) + a) % n = (n:ℤ) - 1 ∧ E = 2 * K + 2))
    (i : ℕ) (x z : ℤ) (h1 : x < z) (h2 : z ≤ endpoint n a s x)
    (hi : projectiveAt n a s (x, z) i) (hb : ∀ j < i, ¬ projectiveAt n a s (x, z) j) :
    i ≤ E := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    obtain ⟨hc1, hc2⟩ := first_collapse n a s hn hs1 hs (x, z) h1 h2 i hi hb
    obtain ⟨t1, ht1⟩ := seq_img n a s (x, z) i
    obtain ⟨t2, ht2⟩ := seq_img n a s (x, z) (i + 1)
    rcases hE with ⟨hA, hE⟩ | ⟨hB, hE⟩
    · by_contra hlt
      apply T1 n a s hn hs1 hs K hKmin K le_rfl ((i + 1) / 2) (by omega) t2
      rw [ht2, hc2, hA]
    · by_contra hlt
      apply T1 n a s hn hs1 hs K hKmin K le_rfl (i / 2) (by omega) t1
      rw [ht1, hc1, hB]

theorem fd_low (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hKmin : ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
      (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1) (E : ℕ)
    (hE : ((endpoint n a s)^[K] ((s:ℤ) + a) % n = 0 ∧ E = 2 * K + 1) ∨
      ((endpoint n a s)^[K] ((s:ℤ) + a) % n = (n:ℤ) - 1 ∧ E = 2 * K + 2))
    (x : ℤ) (hx1 : (s:ℤ) ≤ x) (hx2 : x < (s:ℤ) + a) :
    (s:ℤ) + a ≤ endpoint n a s x ∧ ∀ j < E, ¬ projectiveAt n a s (x, (s:ℤ) + a) j := by
  have hv : (s:ℤ) + a + 1 ≤ endpoint n a s x := by
    rw [← ep_s n a s hs1 hs]; exact ep_mono n a s hn hs1 hs hx1
  have hE2 : 2 * K + 1 ≤ E ∧ E ≤ 2 * K + 2 := by rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  refine ⟨by omega, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hp
    cases j with
    | zero =>
      rw [proj_iff, seq_two] at hp
      change (s:ℤ) + a = endpoint n a s x at hp
      omega
    | succ j =>
      obtain ⟨hc1, hc2⟩ := first_collapse n a s hn hs1 hs (x, (s:ℤ) + a) hx2
        (by show (s:ℤ) + a ≤ endpoint n a s x; omega) j hp
        (fun j' hj' => ih j' hj' (by omega))
      obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (j + 1)
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hj' : j = 2 * k' + 1 := by omega
        rw [hj', seq_odd'] at hc1
        exact (hKmin k' (by omega)).2 hc1
      · rw [hk, seq_odd'] at hc2
        rcases lt_trichotomy k K with hk2 | hk2 | hk2
        · exact (hKmin k hk2).1 hc2
        · subst hk2
          rcases hE with ⟨_, hE⟩ | ⟨hB, hE⟩
          · omega
          · rw [hB] at hc2; omega
        · omega

theorem projA (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hA : (endpoint n a s)^[K] ((s:ℤ) + a) % n = 0) (x : ℤ)
    (hx : (endpoint n a s)^[K] x = (endpoint n a s)^[K] ((s:ℤ) + a) - 1) :
    projectiveAt n a s (x, (s:ℤ) + a) (2 * K + 1) := by
  have hn0 : (0:ℤ) < n := by omega
  rw [proj_iff, show 2 * K + 1 + 1 = 2 * (K + 1) by ring,
    show 2 * K + 1 + 2 = 2 * (K + 1) + 1 by ring, seq_even', seq_odd']
  have e1 : (endpoint n a s)^[K + 1] x = endpoint n a s ((endpoint n a s)^[K] x) :=
    iterate_succ_apply' _ _ _
  have e2 : (endpoint n a s)^[K + 1] ((s:ℤ) + a) =
      endpoint n a s ((endpoint n a s)^[K] ((s:ℤ) + a)) := iterate_succ_apply' _ _ _
  rw [e1, e2, hx]
  have hp := emod_pred n hn0 _ hA
  rcases ep_succ n a s hn hs1 hs ((endpoint n a s)^[K] ((s:ℤ) + a) - 1) with
    ⟨_, h, _⟩ | ⟨h, _, _⟩
  · rw [sub_add_cancel] at h; exact h.symm
  · rw [hp] at h; exact absurd h (lt_irrefl _)

theorem projB (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hKmin : ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
      (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1)
    (hB : (endpoint n a s)^[K] ((s:ℤ) + a) % n = (n:ℤ) - 1) :
    projectiveAt n a s ((s:ℤ), (s:ℤ) + a) (2 * K + 2) := by
  rw [proj_iff, show 2 * K + 2 + 1 = 2 * (K + 1) + 1 by ring,
    show 2 * K + 2 + 2 = 2 * (K + 1 + 1) by ring, seq_odd', seq_even']
  have e1 : (endpoint n a s)^[K + 1] ((s:ℤ) + a) =
      endpoint n a s ((endpoint n a s)^[K] ((s:ℤ) + a)) := iterate_succ_apply' _ _ _
  have e2 : (endpoint n a s)^[K + 1 + 1] (s:ℤ) =
      endpoint n a s ((endpoint n a s)^[K] ((s:ℤ) + a + 1)) := by
    rw [iterate_succ_apply', iterate_succ_apply, ep_s n a s hs1 hs]
  rw [e1, e2, V_eq n a s hn hs1 hs K hKmin hB]
  rcases ep_succ n a s hn hs1 hs ((endpoint n a s)^[K] ((s:ℤ) + a)) with
    ⟨_, h, _⟩ | ⟨h, _, _⟩
  · exact h.symm
  · rw [hB] at h; exact absurd h (lt_irrefl _)

theorem existsA (n a s : ℕ) (hn : 2 ≤ n) (ha : 2 ≤ a) (hs1 : 1 ≤ s) (hs : s ≤ n - 1) (K : ℕ)
    (hKmin : ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
      (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1)
    (hA : (endpoint n a s)^[K] ((s:ℤ) + a) % n = 0) :
    ∃ x : ℤ, (s:ℤ) ≤ x ∧ x < (s:ℤ) + a ∧
      (endpoint n a s)^[K] x = (endpoint n a s)^[K] ((s:ℤ) + a) - 1 := by
  have hn0 : (0:ℤ) < n := by omega
  have hp := emod_pred n hn0 _ hA
  obtain ⟨y0, hy0⟩ := T2 n a s hn hs1 hs K ((endpoint n a s)^[K] ((s:ℤ) + a) - 1)
    (fun l hl h => (hKmin l hl).2 (by rw [← h, hp]))
  have hm := (ep_mono n a s hn hs1 hs).iterate K
  have hsW : (endpoint n a s)^[K] (s:ℤ) < (endpoint n a s)^[K] ((s:ℤ) + a) := by
    refine lt_of_le_of_ne (hm (by omega)) ?_
    intro h
    cases K with
    | zero => simp at h; omega
    | succ k =>
      rw [iterate_succ_apply, ep_s n a s hs1 hs] at h
      exact V_ne0 n a s hn hs1 hs (k + 1) hKmin k (by omega) (by rw [h]; exact hA)
  rcases le_total y0 (s:ℤ) with h | h
  · refine ⟨s, le_rfl, by omega, ?_⟩
    have := hm h
    rw [hy0] at this
    omega
  · refine ⟨y0, h, ?_, hy0⟩
    by_contra hc
    have := hm (show (s:ℤ) + a ≤ y0 by omega)
    rw [hy0] at this
    omega

theorem main_aux : ∀ (n a s : ℕ), 2 ≤ n → 2 ≤ a →
    1 ≤ s → s ≤ n - 1 →
    dominant n a s = finitistic n a s := by
  intro n a s hn ha hs1 hs
  classical
  have hK := exists_K n a s hn hs1 hs
  obtain ⟨K, hKspec, hKmin⟩ : ∃ K, ((endpoint n a s)^[K] ((s:ℤ) + a) % n = 0 ∨
      (endpoint n a s)^[K] ((s:ℤ) + a) % n = (n:ℤ) - 1) ∧
      ∀ k < K, (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ 0 ∧
        (endpoint n a s)^[k] ((s:ℤ) + a) % n ≠ (n:ℤ) - 1 := by
    refine ⟨Nat.find hK, Nat.find_spec hK, fun k hk => ?_⟩
    have := Nat.find_min hK hk
    push Not at this
    exact this
  obtain ⟨E, hE⟩ : ∃ E : ℕ, ((endpoint n a s)^[K] ((s:ℤ) + a) % n = 0 ∧ E = 2 * K + 1) ∨
      ((endpoint n a s)^[K] ((s:ℤ) + a) % n = (n:ℤ) - 1 ∧ E = 2 * K + 2) := by
    rcases hKspec with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  have hE1 : 1 ≤ E := by rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hdd : dominant n a s = (E : ENat) := by
    apply le_antisymm
    · apply sInf_le
      exact ⟨E, rfl, hE1, dd_hit n a s hn hs1 hs K hKmin E hE⟩
    · apply le_sInf
      rintro d ⟨i, rfl, hi, h⟩
      exact_mod_cast dd_low n a s hn hs1 hs K hKmin E hE i hi h
  have hfd : finitistic n a s = (E : ENat) := by
    apply le_antisymm
    · apply sSup_le
      rintro d ⟨i, x, z, rfl, h1, h2, hp, hb⟩
      exact_mod_cast fd_up n a s hn hs1 hs K hKmin E hE i x z h1 h2 hp hb
    · apply le_sSup
      rcases hE with ⟨hA, hE'⟩ | ⟨hB, hE'⟩
      · obtain ⟨x, hx1, hx2, hx3⟩ := existsA n a s hn ha hs1 hs K hKmin hA
        obtain ⟨hv, hnp⟩ := fd_low n a s hn hs1 hs K hKmin E (Or.inl ⟨hA, hE'⟩) x hx1 hx2
        exact ⟨E, x, (s:ℤ) + a, rfl, hx2, hv,
          by rw [hE']; exact projA n a s hn hs1 hs K hA x hx3, hnp⟩
      · obtain ⟨hv, hnp⟩ := fd_low n a s hn hs1 hs K hKmin E (Or.inr ⟨hB, hE'⟩) (s:ℤ) le_rfl
          (by omega)
        exact ⟨E, (s:ℤ), (s:ℤ) + a, rfl, by omega, hv,
          by rw [hE']; exact projB n a s hn hs1 hs K hKmin hB, hnp⟩
  rw [hdd, hfd]


end OMA.S_mo_266678

theorem OMA.solution : type_of% @OMA.S_mo_266678.main := @OMA.S_mo_266678.main_aux
