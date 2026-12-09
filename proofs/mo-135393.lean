import OMAStatements.S_mo_135393

open OMA.S_mo_135393

def cr (p : Bool) : ℝ := if p then 1 else 0

theorem cr_f : cr false = 0 := by simp [cr]

theorem cr_t : cr true = 1 := by simp [cr]

theorem cr_mem (p : Bool) : cr p ∈ Set.Icc (0 : ℝ) 1 := by
  cases p
  · rw [cr_f]; simp
  · rw [cr_t]; simp

theorem coord_unique (s r1 r2 : ℝ) (u1 u2 : Bool) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : 0 < r1) (h2 : 0 < r2) (h : r1 * (cr u1 - s) = r2 * (cr u2 - s)) : u1 = u2 := by
  cases u1 <;> cases u2
  · rfl
  · exfalso
    rw [cr_f, cr_t] at h
    have a1 : 0 ≤ r1 * s := mul_nonneg h1.le hs0
    have a2 : 0 ≤ r2 * (1 - s) := mul_nonneg h2.le (by linarith)
    have e1 : r1 * s = 0 := by linarith
    have hs : s = 0 := by
      rcases mul_eq_zero.1 e1 with h' | h'
      · linarith
      · exact h'
    subst hs
    linarith
  · exfalso
    rw [cr_f, cr_t] at h
    have a1 : 0 ≤ r1 * (1 - s) := mul_nonneg h1.le (by linarith)
    have a2 : 0 ≤ r2 * s := mul_nonneg h2.le hs0
    have e1 : r2 * s = 0 := by linarith
    have hs : s = 0 := by
      rcases mul_eq_zero.1 e1 with h' | h'
      · linarith
      · exact h'
    subst hs
    linarith
  · rfl

def Bad (a b s t : ℝ) (c d : Bool) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (1 - r) * s + r * cr c = a ∧ (1 - r) * t + r * cr d = b

theorem bad_unique (a b s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {c d c' d' : Bool} (h1 : Bad a b s t c d) (h2 : Bad a b s t c' d') : c = c' ∧ d = d' := by
  obtain ⟨r1, p1, _, e1, f1⟩ := h1
  obtain ⟨r2, p2, _, e2, f2⟩ := h2
  exact ⟨coord_unique s r1 r2 c c' hs0 hs1 p1 p2 (by linarith),
    coord_unique t r1 r2 d d' ht0 ht1 p1 p2 (by linarith)⟩

theorem exists_good (a b s t s' t' : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs0' : 0 ≤ s') (hs1' : s' ≤ 1) (ht0' : 0 ≤ t') (ht1' : t' ≤ 1) :
    ∃ c d : Bool, ¬ Bad a b s t c d ∧ ¬ Bad a b s' t' c d := by
  by_contra hne
  have h : ∀ c d, Bad a b s t c d ∨ Bad a b s' t' c d := by
    intro c d
    by_contra hh
    exact hne ⟨c, d, fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
  have h1 := h false false
  have h2 := h false true
  have h3 := h true false
  have h4 := h true true
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;>
    first
    | (have := bad_unique a b s t hs0 hs1 ht0 ht1 h1 h2; simp at this)
    | (have := bad_unique a b s t hs0 hs1 ht0 ht1 h1 h3; simp at this)
    | (have := bad_unique a b s t hs0 hs1 ht0 ht1 h1 h4; simp at this)
    | (have := bad_unique a b s t hs0 hs1 ht0 ht1 h2 h3; simp at this)
    | (have := bad_unique a b s t hs0 hs1 ht0 ht1 h2 h4; simp at this)
    | (have := bad_unique a b s t hs0 hs1 ht0 ht1 h3 h4; simp at this)
    | (have := bad_unique a b s' t' hs0' hs1' ht0' ht1' h1 h2; simp at this)
    | (have := bad_unique a b s' t' hs0' hs1' ht0' ht1' h1 h3; simp at this)
    | (have := bad_unique a b s' t' hs0' hs1' ht0' ht1' h2 h3; simp at this)

theorem OMA.solution : type_of% @OMA.S_mo_135393.main := by
  intro S i j hij hi hj
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hQmem : ∀ x : ℕ → ℝ, x ∈ Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 1) ↔
      ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
  let mk : (ℕ → ℝ) → Bool → Bool → ℕ → ℝ := fun x c d =>
    Function.update (Function.update x i (cr c)) j (cr d)
  have mk_i : ∀ x c d, mk x c d i = cr c := by
    intro x c d
    simp [mk, Function.update_of_ne hij]
  have mk_j : ∀ x c d, mk x c d j = cr d := by
    intro x c d
    simp [mk]
  have mk_mem : ∀ x, x ∈ Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 1) → ∀ c d,
      mk x c d ∈ Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 1) := by
    intro x hx c d
    rw [hQmem] at hx ⊢
    intro k
    by_cases hkj : k = j
    · subst hkj
      rw [mk_j]
      exact cr_mem d
    · by_cases hki : k = i
      · subst hki
        rw [mk_i]
        exact cr_mem c
      · have : mk x c d k = x k := by
          simp [mk, Function.update_of_ne hkj, Function.update_of_ne hki]
        rw [this]
        exact hx k
  have seg : ∀ x ∈ Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 1), x ∉ S →
      ∀ m ∈ Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 1), ∀ c d : Bool,
      m i = cr c → m j = cr d → ¬ Bad a b (x i) (x j) c d →
      segment ℝ x m ⊆ Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 1) \ S := by
    intro x hx hxS m hm c d hmi hmj hbad w hw
    obtain ⟨α, β, hα, hβ, hsum, rfl⟩ := hw
    refine ⟨?_, ?_⟩
    · rw [hQmem] at hx hm ⊢
      intro k
      have h1 := hx k
      have h2 := hm k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have p1 := mul_nonneg hα h1.1
      have p2 := mul_nonneg hβ h2.1
      have p3 := mul_nonneg hα (sub_nonneg.2 h1.2)
      have p4 := mul_nonneg hβ (sub_nonneg.2 h2.2)
      constructor <;> nlinarith
    · intro hwS
      by_cases hβ0 : β = 0
      · have hα1 : α = 1 := by linarith
        have : α • x + β • m = x := by simp [hβ0, hα1]
        rw [this] at hwS
        exact hxS hwS
      · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
        have e1 := ha _ hwS
        have e2 := hb _ hwS
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
        rw [hmi] at e1
        rw [hmj] at e2
        have hα' : α = 1 - β := by linarith
        subst hα'
        exact hbad ⟨β, hβpos, by linarith, e1, e2⟩
  rw [isPathConnected_iff]
  constructor
  · obtain ⟨c0, hc0⟩ : ∃ c0 : Bool, cr c0 ≠ a := by
      by_cases h : a = 1
      · exact ⟨false, by rw [cr_f, h]; norm_num⟩
      · exact ⟨true, by rw [cr_t]; exact fun e => h e.symm⟩
    refine ⟨mk (fun _ => 0) c0 false, ?_, ?_⟩
    · apply mk_mem
      rw [hQmem]
      intro k
      simp
    · intro hS
      have := ha _ hS
      rw [mk_i] at this
      exact hc0 this
  · intro x hx y hy
    obtain ⟨c, d, hcx, hcy⟩ := exists_good a b (x i) (x j) (y i) (y j)
      (((hQmem x).1 hx.1) i).1 (((hQmem x).1 hx.1) i).2 (((hQmem x).1 hx.1) j).1
      (((hQmem x).1 hx.1) j).2 (((hQmem y).1 hy.1) i).1 (((hQmem y).1 hy.1) i).2
      (((hQmem y).1 hy.1) j).1 (((hQmem y).1 hy.1) j).2
    have hm := mk_mem x hx.1 c d
    have sx := seg x hx.1 hx.2 (mk x c d) hm c d (mk_i x c d) (mk_j x c d) hcx
    have sy := seg y hy.1 hy.2 (mk x c d) hm c d (mk_i x c d) (mk_j x c d) hcy
    exact (JoinedIn.of_segment_subset sx).trans (JoinedIn.of_segment_subset sy).symm
