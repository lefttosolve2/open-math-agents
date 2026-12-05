import OMAReductions.R_oeis_a357595_R1

-- Step oeis-a357595.R1.H1: hypothesis H1 of reduction oeis-a357595.R1
-- Credit: @Whiteoak789
-- H1 := ∀ m : ℕ, 1 ≤ m → m ≤ 100 → ∃ n : ℕ, a n = m
-- Method: a computable, fuel-bounded copy of the greedy rule is shown to agree with `next`/`pre`;
-- the kernel then evaluates the first 193 terms, which contain every m in [1, 100].

namespace OMA.A357595H1

open OMA.S_oeis_a357595

def cond (l : List ℕ) (j k : ℕ) : Bool :=
  decide (1 < Nat.gcd k j) && decide (k ≠ j) && decide (0 < k) && decide (k ∉ l)

theorem cond_iff (l : List ℕ) (j k : ℕ) :
    cond l j k = true ↔ (0 < k ∧ k ∉ l ∧ k ≠ j ∧ 1 < Nat.gcd k j) := by
  simp only [cond, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h3, h4, h2, h1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h4, h3⟩, h1⟩, h2⟩

def go (l : List ℕ) (j : ℕ) : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, f + 1 => if cond l j k = true then k else go l j (k + 1) f

theorem go_spec (l : List ℕ) (j : ℕ) : ∀ f s : ℕ, (∃ k, s ≤ k ∧ k < s + f ∧ cond l j k = true) →
    cond l j (go l j s f) = true ∧ s ≤ go l j s f ∧
      ∀ i, s ≤ i → i < go l j s f → cond l j i = false := by
  intro f
  induction f with
  | zero =>
    intro s ⟨k, hk1, hk2, _⟩
    omega
  | succ f ih =>
    intro s ⟨k, hk1, hk2, hk3⟩
    by_cases h : cond l j s = true
    · have e : go l j s (f + 1) = s := by simp [go, h]
      rw [e]
      exact ⟨h, le_refl _, fun i hi1 hi2 => by omega⟩
    · have e : go l j s (f + 1) = go l j (s + 1) f := by simp [go, h]
      rw [e]
      have hks : k ≠ s := by
        rintro rfl
        exact h hk3
      obtain ⟨r1, r2, r3⟩ := ih (s + 1) ⟨k, by omega, by omega, hk3⟩
      refine ⟨r1, by omega, ?_⟩
      intro i hi1 hi2
      rcases Nat.eq_or_lt_of_le hi1 with hi | hi
      · subst hi
        simpa using h
      · exact r3 i hi hi2

def nextC (l : List ℕ) : ℕ :=
  if l = [] then 1 else
    go l (l.length + l.getLastD 0) 0 ((l.length + l.getLastD 0) * (l.sum + 2) + 1)

theorem next_eq (l : List ℕ) (hl : l = [] ∨ 2 ≤ l.length + l.getLastD 0) : next l = nextC l := by
  unfold next nextC
  split_ifs with h
  · rfl
  · have hj : 2 ≤ l.length + l.getLastD 0 := hl.resolve_left h
    set j := l.length + l.getLastD 0 with hjdef
    have hw : cond l j (j * (l.sum + 2)) = true := by
      rw [cond_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : 0 < l.sum + 2 := by omega
        positivity
      · intro hmem
        have h1 := List.le_sum_of_mem hmem
        have h2 : 2 * (l.sum + 2) ≤ j * (l.sum + 2) := Nat.mul_le_mul_right _ hj
        omega
      · intro h'
        have h2 : j * 1 < j * (l.sum + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]
        omega
    obtain ⟨g1, -, g3⟩ := go_spec l j (j * (l.sum + 2) + 1) 0 ⟨_, Nat.zero_le _, by omega, hw⟩
    set g := go l j 0 (j * (l.sum + 2) + 1)
    have gmem : g ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ j ∧ 1 < Nat.gcd k j} := (cond_iff l j g).1 g1
    apply le_antisymm (Nat.sInf_le gmem)
    by_contra hlt
    push Not at hlt
    have hm := Nat.sInf_mem ⟨g, gmem⟩
    have := g3 _ (Nat.zero_le _) hlt
    have hm' : 0 < sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ j ∧ 1 < Nat.gcd k j} ∧ _ := hm
    rw [(cond_iff l j _).2 hm'] at this
    exact Bool.noConfusion this

theorem pre_ok (k : ℕ) : pre k = [] ∨ 2 ≤ (pre k).length + (pre k).getLastD 0 := by
  rcases k with _ | k
  · left; rfl
  · right
    have hlen := (OMA.R_oeis_a357595_R1.inv (k + 1)).2.2
    have hpos := OMA.R_oeis_a357595_R1.a_pos k
    rw [hlen, OMA.R_oeis_a357595_R1.pre_succ]
    simp
    omega

def build : ℕ → List ℕ → List ℕ
  | 0, l => l
  | f + 1, l => build f (l ++ [nextC l])

theorem build_pre : ∀ f k : ℕ, build f (pre k) = pre (k + f) := by
  intro f
  induction f with
  | zero => intro k; rfl
  | succ f ih =>
    intro k
    have e : build (f + 1) (pre k) = build f (pre k ++ [nextC (pre k)]) := rfl
    rw [e, ← next_eq _ (pre_ok k)]
    have e2 : pre k ++ [next (pre k)] = pre (k + 1) := rfl
    rw [e2, ih]
    congr 1
    omega

theorem mem_pre : ∀ n z : ℕ, z ∈ pre n → ∃ i, a i = z := by
  intro n
  induction n with
  | zero => intro z hz; simp [pre] at hz
  | succ n ih =>
    intro z hz
    rw [OMA.R_oeis_a357595_R1.pre_succ] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ih z hz
    · rw [List.mem_singleton] at hz
      exact ⟨n, hz.symm⟩

set_option maxHeartbeats 0 in
theorem build_val : build 193 [] = [1, 4, 2, 10, 6, 22, 7, 8, 12, 3, 26, 74, 14, 9, 46, 122, 15, 16, 17, 18, 19, 5, 21, 11, 20, 24, 25, 13, 82, 27, 30, 183, 35, 28, 31, 32, 34, 142, 33, 36, 38, 158, 40, 166, 39, 42, 44, 49, 194, 45, 50, 202, 48, 303, 51, 52, 54, 37, 55, 56, 29, 57, 63, 58, 60, 65, 262, 47, 23, 62, 64, 66, 68, 69, 77, 70, 72, 298, 76, 75, 80, 84, 78, 91, 85, 86, 43, 88, 90, 358, 92, 61, 81, 87, 362, 914, 94, 382, 93, 96, 98, 398, 95, 99, 105, 100, 102, 110, 104, 71, 543, 106, 108, 117, 111, 112, 114, 119, 79, 116, 59, 115, 120, 123, 130, 125, 502, 136, 118, 133, 526, 73, 41, 124, 126, 129, 53, 128, 132, 542, 121, 131, 135, 134, 138, 566, 89, 140, 141, 144, 146, 143, 145, 148, 150, 155, 622, 152, 154, 626, 147, 156, 153, 160, 159, 162, 164, 662, 83, 161, 993, 97, 538, 165, 113, 168, 170, 694, 109, 171, 169, 172, 174, 175, 718, 177, 176, 180, 178, 734, 182, 746, 67] := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover : ∀ m < 101, 1 ≤ m → m ∈ ([1, 4, 2, 10, 6, 22, 7, 8, 12, 3, 26, 74, 14, 9, 46, 122, 15, 16, 17, 18, 19, 5, 21, 11, 20, 24, 25, 13, 82, 27, 30, 183, 35, 28, 31, 32, 34, 142, 33, 36, 38, 158, 40, 166, 39, 42, 44, 49, 194, 45, 50, 202, 48, 303, 51, 52, 54, 37, 55, 56, 29, 57, 63, 58, 60, 65, 262, 47, 23, 62, 64, 66, 68, 69, 77, 70, 72, 298, 76, 75, 80, 84, 78, 91, 85, 86, 43, 88, 90, 358, 92, 61, 81, 87, 362, 914, 94, 382, 93, 96, 98, 398, 95, 99, 105, 100, 102, 110, 104, 71, 543, 106, 108, 117, 111, 112, 114, 119, 79, 116, 59, 115, 120, 123, 130, 125, 502, 136, 118, 133, 526, 73, 41, 124, 126, 129, 53, 128, 132, 542, 121, 131, 135, 134, 138, 566, 89, 140, 141, 144, 146, 143, 145, 148, 150, 155, 622, 152, 154, 626, 147, 156, 153, 160, 159, 162, 164, 662, 83, 161, 993, 97, 538, 165, 113, 168, 170, 694, 109, 171, 169, 172, 174, 175, 718, 177, 176, 180, 178, 734, 182, 746, 67] : List ℕ) := by decide +kernel

end OMA.A357595H1

theorem OMA.solution : OMA.R_oeis_a357595_R1.H1 := by
  intro m h1 h2
  have hb : OMA.A357595H1.build 193 (OMA.S_oeis_a357595.pre 0) = OMA.S_oeis_a357595.pre 193 :=
    OMA.A357595H1.build_pre 193 0
  have hpre0 : OMA.S_oeis_a357595.pre 0 = [] := rfl
  rw [hpre0, OMA.A357595H1.build_val] at hb
  have hm := OMA.A357595H1.cover m (by omega) h1
  rw [hb] at hm
  exact OMA.A357595H1.mem_pre 193 m hm
