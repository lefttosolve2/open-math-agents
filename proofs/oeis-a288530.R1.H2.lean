import OMAReductions.R_oeis_a288530_R1

-- Step oeis-a288530.R1.H2: hypothesis H2 of reduction oeis-a288530.R1
-- Credit: @manolosake
-- H2 := ∀ n : ℕ, T n n = n

open OMA.S_oeis_a288530

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma tri_step (n : ℕ) : tri (n+1) = tri n + n + 1 := by
  have h : (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) := by ring
  unfold tri
  rw [h]
  omega

private lemma tri_inc : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tri_step]
  omega

private lemma clock_cell (i : ℕ) :
    (pos i).2 ≤ (pos i).1 ∧ i + (pos i).2 = tri (pos i).1 + (pos i).1 := by
  induction i with
  | zero => simp [pos, tri]
  | succ i ih =>
    rw [pos]
    split
    · simp only
      omega
    · simp only [tri_step]
      omega

private lemma cell_at (n k : ℕ) (hk : k ≤ n) :
    pos (tri n + (n-k)) = (n,k) := by
  let i := tri n + (n-k)
  have h := clock_cell i
  have e : (pos i).1 = n := by
    rcases lt_trichotomy (pos i).1 n with hr | hr | hr
    · have hle := tri_inc.monotone (Nat.succ_le_of_lt hr)
      rw [tri_step] at hle
      omega
    · exact hr
    · have hle := tri_inc.monotone (Nat.succ_le_of_lt hr)
      rw [tri_step] at hle
      omega
  rw [e] at h
  exact Prod.ext e (show (pos i).2 = k by omega)

private lemma earlier (t : ℕ) (e : (ℕ × ℕ) × ℕ) :
    e ∈ terms t ↔ ∃ i < t, e = (pos i,a i) := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    change e ∈ (pos t, a t) :: terms t ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (he | ⟨i, hi, he⟩)
      · exact ⟨t, by omega, he⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases h : i = t
      · subst i; exact Or.inl he
      · exact Or.inr ⟨i, by omega, he⟩

private def excluded (t : ℕ) : Finset ℕ :=
  ((terms t |>.filter fun e => onLine e.1 (pos t)).map Prod.snd).toFinset

private lemma excluded_iff (t v : ℕ) :
    v ∈ excluded t ↔ ∃ i < t, onLine (pos i) (pos t) ∧ a i = v := by
  simp only [excluded, List.mem_toFinset, List.mem_map, List.mem_filter, earlier,
    decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨⟨i, hi, rfl⟩, hl⟩, hv⟩
    exact ⟨i, hi, hl, hv⟩
  · rintro ⟨i, hi, hl, hv⟩
    exact ⟨(pos i, a i), ⟨⟨i, hi, rfl⟩, hl⟩, hv⟩

private lemma fresh_at (t : ℕ) : a t ∉ excluded t :=
  Nat.find_spec (Infinite.exists_notMem_finset (excluded t))

private lemma place (t v : ℕ) (h : v ∉ excluded t) (lo : ∀ w < v, w ∈ excluded t) :
    a t = v := by
  have le : a t ≤ v := Nat.find_min' (Infinite.exists_notMem_finset (excluded t)) h
  exact le.antisymm (le_of_not_gt fun lt => fresh_at t (lo _ lt))

private lemma border (n : ℕ) : a (tri n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pn : pos (tri n) = (n,n) := by simpa using cell_at n n le_rfl
    apply place
    · intro hv
      obtain ⟨i, hi, hl, he⟩ := (excluded_iff _ _).mp hv
      have hc := clock_cell i
      have hr : (pos i).1 < n := by
        apply lt_of_not_ge
        intro h
        have := tri_inc.monotone h
        omega
      rw [pn] at hl
      simp only [onLine] at hl
      have eq : i = tri (pos i).1 := by omega
      have hv' := ih _ hr
      rw [← eq] at hv'
      omega
    · intro w hw
      refine (excluded_iff _ _).mpr ⟨tri w, tri_inc hw, ?_, ih w hw⟩
      have pw : pos (tri w) = (w,w) := by simpa using cell_at w w le_rfl
      rw [pn, pw]
      simp [onLine, Nat.add_comm]

theorem OMA.solution : OMA.R_oeis_a288530_R1.H2 := by
  intro n
  simpa only [T, Nat.sub_self, Nat.add_zero, tri] using border n
