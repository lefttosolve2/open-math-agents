import OMAReductions.R_oeis_a117339_R2_H2_R2

/-!
Without a 7-smooth sum, large-prime steps preserve the sum and composite
steps divide by at least eleven. Modulo two the states are all even or
cycle through two odd entries and an even entry. The modulo-three
constraints rule out three successive blocks containing two prime steps.
This bounds a three-quarter contraction by twelve updates in the odd
case, and three contractions suffice to halve the pair maximum.
-/


namespace NonSmoothBounds

/-- A step preserves the Fibonacci parity rule. A large prime is copied.
A composite is divided by a prime at least eleven, retaining divisibility by three. -/
def Step (x y z : ℕ) : Prop :=
  z % 2 = (x + y) % 2 ∧
    ((z = x + y ∧ (x + y) % 2 = 1 ∧ z % 3 ≠ 0) ∨
     (11 * z ≤ x + y ∧ (z % 3 = 0 ↔ (x + y) % 3 = 0)))

structure Block (u v z r s : ℕ) : Prop where
  cut_size : 11 * z ≤ u + v
  cut_mod : z % 3 = 0 ↔ (u + v) % 3 = 0
  middle : (r = v + z ∧ r % 3 ≠ 0) ∨ 11 * r ≤ v + z
  last : (s = z + r ∧ s % 3 ≠ 0) ∨ 11 * s ≤ z + r

def Regular (v z r s : ℕ) : Prop := r = v + z ∧ s = z + r

theorem block_from_steps {u v z r s : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hcut : Step u v z) (hmiddle : Step v z r) (hlast : Step z r s) : Block u v z r s := by
  have hcut' : 11 * z ≤ u + v ∧ (z % 3 = 0 ↔ (u + v) % 3 = 0) :=
    hcut.2.resolve_left (fun h => by omega)
  exact ⟨hcut'.1, hcut'.2, hmiddle.2.imp (fun h => ⟨h.1, h.2.2⟩) And.left,
    hlast.2.imp (fun h => ⟨h.1, h.2.2⟩) And.left⟩

theorem last_nondivisible_of_regular {u v z r s : ℕ}
    (h : Block u v z r s) (hs : 0 < s) (hreg : Regular v z r s) : s % 3 ≠ 0 := by
  rcases h.last with h | h
  · exact h.2
  · have hEq := hreg.2
    omega

theorem middle_nondivisible_of_regular {u v z r s : ℕ}
    (h : Block u v z r s) (hr : 0 < r) (hreg : Regular v z r s) : r % 3 ≠ 0 := by
  rcases h.middle with h | h
  · exact h.2
  · have hEq := hreg.1
    omega

theorem cut_divisible_of_regular {u v z r s : ℕ}
    (h : Block u v z r s) (hr : 0 < r) (hs : 0 < s)
    (hreg : Regular v z r s) (hv : v % 3 ≠ 0) : z % 3 = 0 := by
  have hr' := middle_nondivisible_of_regular h hr hreg
  have hs' := last_nondivisible_of_regular h hs hreg
  have he₁ := hreg.1
  have he₂ := hreg.2
  have hzLt := Nat.mod_lt z (by decide : 0 < 3)
  have hvLt := Nat.mod_lt v (by decide : 0 < 3)
  interval_cases hz : z % 3 <;> interval_cases hv' : v % 3 <;> omega

theorem not_three_regular {u v z r s z' r' s' z'' r'' s'' : ℕ}
    (h₀ : Block u v z r s) (h₁ : Block r s z' r' s') (h₂ : Block r' s' z'' r'' s'')
    (hs : 0 < s) (hs' : 0 < s') (hr'' : 0 < r'') (hs'' : 0 < s'')
    (h₀reg : Regular v z r s) (h₁reg : Regular s z' r' s') (h₂reg : Regular s' z'' r'' s'') : False := by
  have hs0 := last_nondivisible_of_regular h₀ hs h₀reg
  have hs1 := last_nondivisible_of_regular h₁ hs' h₁reg
  have hz'' := cut_divisible_of_regular h₂ hr'' hs'' h₂reg hs1
  have hsum := h₂.cut_mod.mp hz''
  have he₁ := h₁reg.1
  have he₂ := h₁reg.2
  omega

theorem bound_block {u v z r s : ℕ} (h : Block u v z r s) :
    11 * max r s ≤ 15 * max u v := by
  have hr : r ≤ v + z := by rcases h.middle with h | h <;> omega
  have hs : s ≤ z + r := by rcases h.last with h | h <;> omega
  have hcut := h.cut_size
  have hu := le_max_left u v
  have hv := le_max_right u v
  rw [← Nat.mul_max_mul_left, max_le_iff]
  omega

theorem bounds_two_blocks_of_not_regular {u v z r s z' r' s' : ℕ}
    (h₀ : Block u v z r s) (h₁ : Block r s z' r' s') (hbad : ¬ Regular v z r s) :
    5 * max r' s' ≤ 2 * max u v := by
  have hr : r ≤ v + z := by rcases h₀.middle with h | h <;> omega
  have hs : s ≤ z + r := by rcases h₀.last with h | h <;> omega
  have hr' : r' ≤ s + z' := by rcases h₁.middle with h | h <;> omega
  have hs' : s' ≤ z' + r' := by rcases h₁.last with h | h <;> omega
  have hcut := h₀.cut_size
  have hcut' := h₁.cut_size
  have hu := le_max_left u v
  have hv := le_max_right u v
  rw [← Nat.mul_max_mul_left, max_le_iff]
  rcases h₀.middle with hr | hr
  · rcases h₀.last with hs | hs
    · exact (hbad ⟨hr.1, hs.1⟩).elim
    · omega
  · omega

def OrbitStep (f : ℕ → ℕ) (i : ℕ) : Prop := Step (f i) (f (i + 1)) (f (i + 2))

def pairMax (f : ℕ → ℕ) (i : ℕ) : ℕ := max (f i) (f (i + 1))

theorem block_at {f : ℕ → ℕ} {i : ℕ} (h₀ : OrbitStep f i)
    (h₁ : OrbitStep f (i + 1)) (h₂ : OrbitStep f (i + 2))
    (ho₀ : f i % 2 = 1) (ho₁ : f (i + 1) % 2 = 1) :
    Block (f i) (f (i + 1)) (f (i + 2)) (f (i + 3)) (f (i + 4)) ∧
      f (i + 3) % 2 = 1 ∧ f (i + 4) % 2 = 1 := by
  have hp₂ := h₀.1
  have hp₃ := h₁.1
  have hp₄ := h₂.1
  change f (i + 3) % 2 = (f (i + 1) + f (i + 2)) % 2 at hp₃
  change f (i + 4) % 2 = (f (i + 2) + f (i + 3)) % 2 at hp₄
  have he₂ : f (i + 2) % 2 = 0 := by omega
  have he₃ : f (i + 3) % 2 = 1 := by omega
  have he₄ : f (i + 4) % 2 = 1 := by omega
  exact ⟨block_from_steps ho₀ ho₁ h₀ h₁ h₂, he₃, he₄⟩

theorem shrink_window (f : ℕ → ℕ) (hpos : ∀ i, 0 < f i)
    (hstep : ∀ i < 12, OrbitStep f i) (ho₀ : f 0 % 2 = 1) (ho₁ : f 1 % 2 = 1) :
    ∃ i : ℕ, 0 < i ∧ i ≤ 12 ∧ f i % 2 = 1 ∧ f (i + 1) % 2 = 1 ∧
      4 * pairMax f i ≤ 3 * pairMax f 0 := by
  obtain ⟨hb₀, ho₃, ho₄⟩ := block_at (hstep 0 (by decide)) (hstep 1 (by decide))
    (hstep 2 (by decide)) ho₀ ho₁
  obtain ⟨hb₁, ho₆, ho₇⟩ := block_at (hstep 3 (by decide)) (hstep 4 (by decide))
    (hstep 5 (by decide)) ho₃ ho₄
  obtain ⟨hb₂, ho₉, ho₁₀⟩ := block_at (hstep 6 (by decide)) (hstep 7 (by decide))
    (hstep 8 (by decide)) ho₆ ho₇
  obtain ⟨hb₃, ho₁₂, ho₁₃⟩ := block_at (hstep 9 (by decide)) (hstep 10 (by decide))
    (hstep 11 (by decide)) ho₉ ho₁₀
  have hs₁ : 11 * pairMax f 3 ≤ 15 * pairMax f 0 := bound_block hb₀
  have hs₂ : 11 * pairMax f 6 ≤ 15 * pairMax f 3 := bound_block hb₁
  by_cases h₀reg : Regular (f 1) (f 2) (f 3) (f 4)
  · by_cases h₁reg : Regular (f 4) (f 5) (f 6) (f 7)
    · have h₂reg : ¬ Regular (f 7) (f 8) (f 9) (f 10) := fun h =>
        not_three_regular hb₀ hb₁ hb₂ (hpos 4) (hpos 7) (hpos 9) (hpos 10) h₀reg h₁reg h
      have hs₄ : 5 * pairMax f 12 ≤ 2 * pairMax f 6 := bounds_two_blocks_of_not_regular hb₂ hb₃ h₂reg
      exact ⟨12, by decide, le_rfl, ho₁₂, ho₁₃, by omega⟩
    · have hs₃ : 5 * pairMax f 9 ≤ 2 * pairMax f 3 := bounds_two_blocks_of_not_regular hb₁ hb₂ h₁reg
      exact ⟨9, by decide, by decide, ho₉, ho₁₀, by omega⟩
  · have hs₂' : 5 * pairMax f 6 ≤ 2 * pairMax f 0 := bounds_two_blocks_of_not_regular hb₀ hb₁ h₀reg
    exact ⟨6, by decide, by decide, ho₆, ho₇, by omega⟩

theorem shift_step (f : ℕ → ℕ) (start i : ℕ) :
    OrbitStep (fun j => f (start + j)) i ↔ OrbitStep f (start + i) := by
  simp [OrbitStep, Nat.add_assoc]

theorem shift_pairMax (f : ℕ → ℕ) (start i : ℕ) :
    pairMax (fun j => f (start + j)) i = pairMax f (start + i) := by
  simp [pairMax, Nat.add_assoc]

theorem shrink_from (f : ℕ → ℕ) (hpos : ∀ i, 0 < f i) {horizon start : ℕ}
    (hstep : ∀ i < horizon, OrbitStep f i) (hstart : start + 12 ≤ horizon)
    (ho₀ : f start % 2 = 1) (ho₁ : f (start + 1) % 2 = 1) :
    ∃ i : ℕ, start < i ∧ i ≤ start + 12 ∧ f i % 2 = 1 ∧ f (i + 1) % 2 = 1 ∧
      4 * pairMax f i ≤ 3 * pairMax f start := by
  have hs (i : ℕ) (hi : i < 12) : OrbitStep (fun j => f (start + j)) i :=
    (shift_step f start i).2 (hstep (start + i) (by omega))
  obtain ⟨i, hipos, hi, ha, hb, hle⟩ := shrink_window (fun j => f (start + j))
    (fun j => hpos (start + j)) hs (by simpa using ho₀) ho₁
  simp only [shift_pairMax, Nat.add_zero] at hle
  exact ⟨start + i, by omega, by omega, ha, by simpa only [Nat.add_assoc] using hb, hle⟩

theorem halve_odd_pair (f : ℕ → ℕ) (hpos : ∀ i, 0 < f i)
    (hstep : ∀ i < 36, OrbitStep f i) (ho₀ : f 0 % 2 = 1) (ho₁ : f 1 % 2 = 1) :
    ∃ i : ℕ, 0 < i ∧ i ≤ 36 ∧ f i % 2 = 1 ∧ f (i + 1) % 2 = 1 ∧
      2 * pairMax f i ≤ pairMax f 0 := by
  obtain ⟨i, hi₀, hi, hia, hib, hli⟩ := shrink_from f hpos hstep (by decide : 0 + 12 ≤ 36) ho₀ ho₁
  obtain ⟨j, hj₀, hj, hja, hjb, hlj⟩ := shrink_from f hpos hstep (by omega : i + 12 ≤ 36) hia hib
  obtain ⟨k, hk₀, hk, hka, hkb, hlk⟩ := shrink_from f hpos hstep (by omega : j + 12 ≤ 36) hja hjb
  exact ⟨k, by omega, by omega, hka, hkb, by omega⟩

theorem halve_even_pair (f : ℕ → ℕ) (hstep : ∀ i < 2, OrbitStep f i)
    (he₀ : f 0 % 2 = 0) (he₁ : f 1 % 2 = 0) :
    f 2 % 2 = 0 ∧ f 3 % 2 = 0 ∧ 2 * pairMax f 2 ≤ pairMax f 0 := by
  have hs₀ := hstep 0 (by decide)
  have hs₁ := hstep 1 (by decide)
  have he₂ : f 2 % 2 = 0 := by
    have h := hs₀.1
    change f 2 % 2 = (f 0 + f 1) % 2 at h
    omega
  have he₃ : f 3 % 2 = 0 := by
    have h := hs₁.1
    change f 3 % 2 = (f 1 + f 2) % 2 at h
    omega
  have hc₀ : 11 * f 2 ≤ f 0 + f 1 := by
    rcases hs₀.2 with h | h
    · have hh : (f 0 + f 1) % 2 = 1 := h.2.1
      omega
    · exact h.1
  have hc₁ : 11 * f 3 ≤ f 1 + f 2 := by
    rcases hs₁.2 with h | h
    · have hh : (f 1 + f 2) % 2 = 1 := h.2.1
      omega
    · exact h.1
  refine ⟨he₂, he₃, ?_⟩
  have hbound₀ : f 0 ≤ pairMax f 0 := le_max_left _ _
  have hbound₁ : f 1 ≤ pairMax f 0 := le_max_right _ _
  change 2 * max (f 2) (f 3) ≤ pairMax f 0
  rw [← Nat.mul_max_mul_left, max_le_iff]
  omega

theorem step_bound {x y z : ℕ} (h : Step x y z) : z ≤ x + y := by
  rcases h.2 with h | h <;> omega

theorem align_odd_pair (f : ℕ → ℕ) (hstep : ∀ i < 2, OrbitStep f i)
    (h : ¬ (f 0 % 2 = 0 ∧ f 1 % 2 = 0)) :
    ∃ i ≤ 2, f i % 2 = 1 ∧ f (i + 1) % 2 = 1 ∧ pairMax f i ≤ 3 * pairMax f 0 := by
  have hs₀ := hstep 0 (by decide)
  have hs₁ := hstep 1 (by decide)
  have hp₂ : f 2 % 2 = (f 0 + f 1) % 2 := hs₀.1
  have hp₃ : f 3 % 2 = (f 1 + f 2) % 2 := hs₁.1
  have hb₂ : f 2 ≤ f 0 + f 1 := step_bound hs₀
  have hb₃ : f 3 ≤ f 1 + f 2 := step_bound hs₁
  have hb₀ : f 0 ≤ pairMax f 0 := le_max_left _ _
  have hb₁ : f 1 ≤ pairMax f 0 := le_max_right _ _
  by_cases h₀ : f 0 % 2 = 0
  · have h₁ : f 1 % 2 = 1 := by omega
    have h₂ : f 2 % 2 = 1 := by omega
    refine ⟨1, by decide, h₁, h₂, ?_⟩
    change max (f 1) (f 2) ≤ 3 * pairMax f 0
    rw [max_le_iff]
    omega
  · have ho₀ : f 0 % 2 = 1 := by omega
    by_cases h₁ : f 1 % 2 = 0
    · have h₂ : f 2 % 2 = 1 := by omega
      have h₃ : f 3 % 2 = 1 := by omega
      refine ⟨2, le_rfl, h₂, h₃, ?_⟩
      change max (f 2) (f 3) ≤ 3 * pairMax f 0
      rw [max_le_iff]
      omega
    · have ho₁ : f 1 % 2 = 1 := by omega
      exact ⟨0, by decide, ho₀, ho₁, by omega⟩

theorem odd_steps_fail (k : ℕ) (f : ℕ → ℕ) (hpos : ∀ i, 0 < f i)
    (ho₀ : f 0 % 2 = 1) (ho₁ : f 1 % 2 = 1) (hmax : pairMax f 0 < 2 ^ k) :
    ¬ ∀ i < 36 * k, OrbitStep f i := by
  induction k generalizing f with
  | zero =>
    have h := le_max_left (f 0) (f 1)
    have hp := hpos 0
    change pairMax f 0 < 1 at hmax
    change f 0 ≤ pairMax f 0 at h
    omega
  | succ k ih =>
    intro h
    obtain ⟨j, _, hj, hja, hjb, hh⟩ := halve_odd_pair f hpos
      (fun i hi => h i (by omega)) ho₀ ho₁
    have hnew : pairMax (fun i => f (j + i)) 0 < 2 ^ k := by
      simp only [shift_pairMax, Nat.add_zero]
      rw [pow_succ] at hmax
      omega
    exact ih (fun i => f (j + i)) (fun i => hpos (j + i)) (by simpa using hja) hjb hnew
      (fun i hi => (shift_step f j i).2 (h (j + i) (by omega)))

theorem even_steps_fail (k : ℕ) (f : ℕ → ℕ) (hpos : ∀ i, 0 < f i)
    (he₀ : f 0 % 2 = 0) (he₁ : f 1 % 2 = 0) (hmax : pairMax f 0 < 2 ^ k) :
    ¬ ∀ i < 2 * k, OrbitStep f i := by
  induction k generalizing f with
  | zero =>
    have h : f 0 ≤ pairMax f 0 := le_max_left _ _
    have hp := hpos 0
    change pairMax f 0 < 1 at hmax
    omega
  | succ k ih =>
    intro h
    obtain ⟨he₂, he₃, hh⟩ := halve_even_pair f (fun i hi => h i (by omega)) he₀ he₁
    have hnew : pairMax (fun i => f (2 + i)) 0 < 2 ^ k := by
      simp only [shift_pairMax, Nat.add_zero]
      rw [pow_succ] at hmax
      omega
    exact ih (fun i => f (2 + i)) (fun i => hpos (2 + i)) he₂ he₃ hnew
      (fun i hi => (shift_step f 2 i).2 (h (2 + i) (by omega)))

theorem first_failure (k : ℕ) (f : ℕ → ℕ) (hpos : ∀ i, 0 < f i)
    (hmax : 3 * pairMax f 0 < 2 ^ k) : ∃ i < 36 * k + 2, ¬ OrbitStep f i := by
  by_contra! h
  by_cases he : f 0 % 2 = 0 ∧ f 1 % 2 = 0
  · exact even_steps_fail k f hpos he.1 he.2 (by omega) (fun i hi => h i (by omega))
  · obtain ⟨j, hj, hja, hjb, hbound⟩ := align_odd_pair f (fun i hi => h i (by omega)) he
    have hnew : pairMax (fun i => f (j + i)) 0 < 2 ^ k := by
      simp only [shift_pairMax, Nat.add_zero]
      omega
    exact odd_steps_fail k (fun i => f (j + i)) (fun i => hpos (j + i))
      (by simpa using hja) hjb hnew (fun i hi => (shift_step f j i).2 (h (j + i) (by omega)))

end NonSmoothBounds




namespace SmoothReturnLog

open OMA.S_oeis_a117339 NonSmoothBounds

private theorem factor_le_last {s p : ℕ} (hne : s.primeFactorsList ≠ [])
    (hp : p ∈ s.primeFactorsList) : p ≤ s.primeFactorsList.getLast hne := by
  have hs := List.dropLast_append_getLast hne
  have hsort := (Nat.primeFactorsList_sorted s).pairwise
  rw [← hs] at hsort hp
  rcases List.mem_append.mp hp with hp | hp
  · exact (List.pairwise_append.mp hsort).2.2 _ hp _ (by simp)
  · simp at hp
    exact hp.le

private theorem prime_mod_three_ne_zero {p : ℕ} (hp : p.Prime) (h : 3 < p) : p % 3 ≠ 0 := by
  intro hzero
  have hd := Nat.dvd_iff_mod_eq_zero.mpr hzero
  rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega

private theorem no_smooth_step (x y : ℕ)
    (hbad : ¬ ∀ p ∈ (x + y).primeFactorsList, p ≤ 7) : Step x y (reduceSum (x + y)) := by
  let s := x + y
  change Step x y (reduceSum s)
  change ¬ ∀ p ∈ s.primeFactorsList, p ≤ 7 at hbad
  push Not at hbad
  obtain ⟨q, hq, hqgt⟩ := hbad
  by_cases hp : s.Prime
  · have hs : 7 < s := by
      rw [Nat.primeFactorsList_prime hp] at hq
      have : q = s := by simpa using hq
      omega
    have hparity : s % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    rw [reduceSum, if_pos hp]
    exact ⟨rfl, Or.inl ⟨rfl, hparity, prime_mod_three_ne_zero hp (by omega)⟩⟩
  have hne : s.primeFactorsList ≠ [] := List.ne_nil_of_mem hq
  let p := s.primeFactorsList.getLast hne
  have hget : s.primeFactorsList.getLastD 1 = p := by
    simp [p, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  have hpmem : p ∈ s.primeFactorsList := List.getLast_mem hne
  have hpp := Nat.prime_of_mem_primeFactorsList hpmem
  have hpd := Nat.dvd_of_mem_primeFactorsList hpmem
  have hpgt : 7 < p := lt_of_lt_of_le hqgt (factor_le_last hne hq)
  have hp11 : 11 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num at hpp
  have hfact := Nat.div_mul_cancel hpd
  have hmod2 : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
  have hj := congrArg (fun z => z % 2) hfact
  rw [Nat.mul_mod, hmod2, mul_one, Nat.mod_mod] at hj
  have hsize : 11 * (s / p) ≤ s := by
    have hm := Nat.mul_le_mul_left (s / p) hp11
    rw [hfact] at hm
    simpa only [mul_comm 11] using hm
  have hmod3 : s / p % 3 = 0 ↔ s % 3 = 0 := by
    have he := congrArg (fun z => z % 3) hfact
    rw [Nat.mul_mod] at he
    have h₁ := Nat.mod_lt (s / p) (by decide : 0 < 3)
    have h₂ := Nat.mod_lt p (by decide : 0 < 3)
    have h₃ := prime_mod_three_ne_zero hpp (by omega)
    interval_cases h₄ : s / p % 3 <;> interval_cases h₅ : p % 3 <;> omega
  rw [reduceSum, if_neg hp, hget]
  exact ⟨hj, Or.inr ⟨hsize, hmod3⟩⟩

private theorem reduce_pos {s : ℕ} (hs : 2 ≤ s) : 0 < reduceSum s := by
  by_cases hp : s.Prime
  · simpa [reduceSum, hp] using (by omega : 0 < s)
  · have hne : s.primeFactorsList ≠ [] := by
      intro h
      rcases (Nat.primeFactorsList_eq_nil s).1 h with h | h <;> omega
    have hmem := List.getLast_mem hne
    rw [reduceSum, if_neg hp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hmem))
      (Nat.prime_of_mem_primeFactorsList hmem).pos

private theorem term_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) : 0 < term a b i := by
  induction i using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more i h₀ h₁ =>
    show 0 < reduceSum (term a b i + term a b (i + 1))
    exact reduce_pos (by omega)

/-- The first 7-smooth sum is reached in logarithmically many iterations. -/
theorem logarithmic_return (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ i < 36 * (Nat.log 2 (3 * max a b) + 1) + 2,
      ∀ p ∈ (term a b i + term a b (i + 1)).primeFactorsList, p ≤ 7 := by
  let f := term a b
  have hsize : 3 * pairMax f 0 < 2 ^ (Nat.log 2 (3 * max a b) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨i, hi, hfail⟩ := first_failure _ f (term_pos ha hb) hsize
  refine ⟨i, hi, ?_⟩
  by_contra h
  apply hfail
  change Step (f i) (f (i + 1)) (reduceSum (f i + f (i + 1)))
  exact no_smooth_step (f i) (f (i + 1)) h

end SmoothReturnLog


theorem OMA.solution : OMA.R_oeis_a117339_R2_H2_R2.H2 :=
  SmoothReturnLog.logarithmic_return
