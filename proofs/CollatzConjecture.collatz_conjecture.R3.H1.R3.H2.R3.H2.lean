import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R3
import Mathlib

/-! The finite affine comparisons below reduce all directed gap-nine losses to three tripling progressions. A finite signed reindexing controls losses and gains together, and unweighting the ternary coordinates gives the mixed-triple bound. -/

/- Ordinary Collatz arithmetic for the edges created by binary refinement. -/

namespace CollatzBirthArithmetic

abbrev C := CollatzConjecture.collatzStep

def Invariant {α : Type*} (b : ℕ → α) := ∀ n, b (C n) = b n

def Good (n : ℕ) : Prop := ∃ i : ℕ, C^[i] n = 1

private theorem even_step (n : ℕ) : C (2*n) = n := by
  have h : Even (2*n) := ⟨n, by omega⟩
  simp [C, CollatzConjecture.collatzStep, h]

private theorem odd_step (n : ℕ) : C (2*n+1) = 2*(3*n+2) := by
  have h : ¬ Even (2*n+1) := by simp
  simp [C, CollatzConjecture.collatzStep, h]
  omega

private theorem even_label {α : Type*} {b : ℕ → α} (hb : Invariant b) (n : ℕ) :
    b (2*n) = b n := by simpa [even_step] using (hb (2*n)).symm

private theorem odd_label {α : Type*} {b : ℕ → α} (hb : Invariant b) (n : ℕ) :
    b (2*n+1) = b (3*n+2) := by
  simpa [odd_step, even_label hb] using (hb (2*n+1)).symm

private theorem good_step (n : ℕ) : Good (C n) ↔ Good n := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i+1, by simpa [Function.iterate_succ_apply] using hi⟩
  · rintro ⟨i, hi⟩
    cases i with
    | zero =>
      have hn : n = 1 := hi
      subst n
      exact ⟨2, by decide⟩
    | succ i => exact ⟨i, by simpa [Function.iterate_succ_apply] using hi⟩

private theorem good_invariant : Invariant Good := fun n => propext (good_step n)

/-- The two endpoints reach $3m+1$ and $3m+2$ on the ordinary clock. -/
theorem edge_four_add_one {α : Type*} {b : ℕ → α} (hb : Invariant b) (m : ℕ) :
    (b (4*m+1) ≠ b (4*m+2)) ↔ (b (3*m+1) ≠ b (3*m+2)) := by
  have h₁ : b (4*m+1) = b (3*m+1) := by
    rw [show 4*m+1 = 2*(2*m)+1 by omega, odd_label hb,
      show 3*(2*m)+2 = 2*(3*m+1) by omega, even_label hb]
  have h₂ : b (4*m+2) = b (3*m+2) := by
    rw [show 4*m+2 = 2*(2*m+1) by omega, even_label hb, odd_label hb]
  rw [h₁, h₂]

/-- The even edge at twice an odd index passes to twice the next shortcut index. -/
theorem edge_four_add_two {α : Type*} {b : ℕ → α} (hb : Invariant b) (m : ℕ) :
    (b (4*m+2) ≠ b (4*m+3)) ↔ (b (6*m+4) ≠ b (6*m+5)) := by
  have h₁ : b (4*m+2) = b (6*m+4) := by
    rw [show 4*m+2 = 2*(2*m+1) by omega, even_label hb, odd_label hb,
      show 6*m+4 = 2*(3*m+2) by omega, even_label hb]
  have h₂ : b (4*m+3) = b (6*m+5) := by
    rw [show 4*m+3 = 2*(2*m+1)+1 by omega, odd_label hb]
    congr 1; omega
  rw [h₁, h₂]

/-- The exterior trajectories for this progression meet within four ordinary steps. -/
theorem outer_meeting (m : ℕ) : C^[4] (8*m+4) = C^[4] (8*m+5) := by
  have h₁ : C (8*m+4) = 4*m+2 := by
    rw [show 8*m+4 = 2*(4*m+2) by omega, even_step]
  have h₂ : C (4*m+2) = 2*m+1 := by
    rw [show 4*m+2 = 2*(2*m+1) by omega, even_step]
  have h₃ : C (8*m+5) = 8*(3*m+2) := by
    rw [show 8*m+5 = 2*(4*m+2)+1 by omega, odd_step]
    omega
  have h₄ : C (8*(3*m+2)) = 4*(3*m+2) := by
    rw [show 8*(3*m+2) = 2*(4*(3*m+2)) by omega, even_step]
  have h₅ : C (4*(3*m+2)) = 2*(3*m+2) := by
    rw [show 4*(3*m+2) = 2*(2*(3*m+2)) by omega, even_step]
  simp only [show (4:ℕ) = 3+1 by decide, show (3:ℕ) = 2+1 by decide,
    show (2:ℕ) = 1+1 by decide, Function.iterate_succ_apply,
    h₁, h₂, h₃, h₄, h₅, odd_step]

private theorem iterate_invariant {α : Type*} {b : ℕ → α} (hb : Invariant b)
    (i n : ℕ) : b (C^[i] n) = b n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', hb, ih]

theorem edge_eight_add_four {α : Type*} {b : ℕ → α} (hb : Invariant b) (m : ℕ) :
    b (8*m+4) = b (8*m+5) := by
  rw [← iterate_invariant hb 4 (8*m+4), ← iterate_invariant hb 4 (8*m+5), outer_meeting]

private theorem gap_nine_values {α : Type*} {b : ℕ → α} (hb : Invariant b) (m : ℕ) :
    b (4*m) = b m ∧ b (8*m+1) = b (9*m+2) := by
  constructor
  · rw [show 4*m = 2*(2*m) by omega, even_label hb, even_label hb]
  · rw [show 8*m+1 = 2*(4*m)+1 by omega, odd_label hb,
      show 3*(4*m)+2 = 2*(6*m+1) by omega, even_label hb,
      show 6*m+1 = 2*(3*m)+1 by omega, odd_label hb]
    congr 1; omega

/-- A mixed birth in the progression $8m+4$ is exactly one gap-nine disagreement. -/
theorem merged_exteriors_birth {α : Type*} {b : ℕ → α} (hb : Invariant b) (m : ℕ) :
    (b (8*m+4) = b (8*m+5) ∧ b (8*m+4) ≠ b (2*(8*m+4)+1)) ↔
      b (2*m+1) ≠ b (9*(2*m+1)+2) := by
  have h := gap_nine_values hb (2*m+1)
  constructor
  · intro hm
    have he := hm.2
    rw [show 2*(8*m+4)+1 = 8*(2*m+1)+1 by omega, h.2,
      show 8*m+4 = 4*(2*m+1) by omega, h.1] at he
    exact he
  · intro hm
    refine ⟨edge_eight_add_four hb m, ?_⟩
    rw [show 2*(8*m+4)+1 = 8*(2*m+1)+1 by omega, h.2,
      show 8*m+4 = 4*(2*m+1) by omega, h.1]
    exact hm

private theorem odd_run_step {α : Type*} {b : ℕ → α} (hb : Invariant b) (u : ℕ)
    (hu : 0 < u) : b (2*u-1) = b (3*u-1) := by
  rw [show 2*u-1 = 2*(u-1)+1 by omega, odd_label hb]
  congr 1; omega

private theorem odd_run_values {α : Type*} {b : ℕ → α} (hb : Invariant b) (s u : ℕ)
    (hu : 0 < u) : b (2^s*u-1) = b (3^s*u-1) ∧
      b (2*(2^s*u)-1) = b (2*(3^s*u)-1) := by
  induction s generalizing u with
  | zero => simp
  | succ s ih =>
    obtain ⟨h₁, h₂⟩ := ih (3*u) (by omega)
    have hp : 0 < 2^s*u := by positivity
    have he : 2^(s+1)*u = 2*(2^s*u) := by rw [pow_succ]; ring
    have ht : 3^(s+1)*u = 3^s*(3*u) := by rw [pow_succ]; ring
    rw [he, ht]
    constructor
    · rw [odd_run_step hb _ hp]
      simpa only [show 3*(2^s*u) = 2^s*(3*u) by ring] using h₁
    · rw [odd_run_step hb _ (by omega)]
      simpa only [show 3*(2*(2^s*u)) = 2*(2^s*(3*u)) by ring] using h₂

private theorem factor_two (n : ℕ) (hn : 0 < n) :
    ∃ s u : ℕ, Odd u ∧ n = 2^s*u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Odd n
    · exact ⟨0, n, h, by simp⟩
    · rw [Nat.odd_iff] at h
      have hp : 0 < n/2 := by omega
      have hl : n/2 < n := by omega
      obtain ⟨s,u,hu,he⟩ := ih (n/2) hl hp
      have h₂ : n = 2*(n/2) := by omega
      refine ⟨s+1,u,hu,?_⟩
      calc
        n = 2*(n/2) := h₂
        _ = 2^(s+1)*u := by rw [he, pow_succ]; ring

/-- Every mixed birth transfers its exterior and interior labels to $(m,9m+2)$.
The formula also gives the original index from the root and its short odd run. -/
theorem gap_nine_of_even_edge {α : Type*} {b : ℕ → α} (hb : Invariant b)
    (n : ℕ) (he : b n ≠ b (2*n+1)) :
    ∃ s u m : ℕ, Odd u ∧ n+1 = 2^s*u ∧ 4*m+1 = 3^s*u ∧
      b n = b m ∧ b (2*n+1) = b (9*m+2) := by
  obtain ⟨s,u,hu,h⟩ := factor_two (n+1) (by omega)
  obtain ⟨h₁,h₂⟩ := odd_run_values hb s u hu.pos
  set a := 3^s*u with ha
  have hi : a % 2 = 1 := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow.mul hu)
  have hn : b n = b (a-1) := by
    rw [← h, show n+1-1 = n by omega] at h₁
    exact h₁
  have hmid : b (2*n+1) = b (2*a-1) := by
    rw [← h, show 2*(n+1)-1 = 2*n+1 by omega] at h₂
    exact h₂
  let m := a/4
  have hmod : a % 4 = 1 := by
    by_contra hm
    have h₃ : a = 4*m+3 := by dsimp [m]; omega
    apply he
    rw [hn, hmid, h₃, show 4*m+3-1 = 4*m+2 by omega,
      ← even_label hb (4*m+2),
      show 2*(4*m+2) = 8*m+4 by omega,
      show 2*(4*m+3)-1 = 8*m+5 by omega]
    exact edge_eight_add_four hb m
  have hm : 4*m+1 = a := by dsimp [m]; omega
  have hv := gap_nine_values hb m
  refine ⟨s,u,m,hu,h,hm,?_,?_⟩
  · rw [hn, ← hm, show 4*m+1-1 = 4*m by omega, hv.1]
  · rw [hmid, ← hm, show 2*(4*m+1)-1 = 8*m+1 by omega, hv.2]

/-- The arithmetic transfer is reversible for every odd quotient of $4m+1$ by a power of three. -/
theorem even_edge_of_gap_nine {α : Type*} {b : ℕ → α} (hb : Invariant b) (s u m : ℕ)
    (hu : Odd u) (hm : 4*m+1 = 3^s*u) :
    let n := 2^s*u-1
    n+1 = 2^s*u ∧ b n = b m ∧ b (2*n+1) = b (9*m+2) := by
  have hp : 0 < 2^s*u := mul_pos (by positivity) hu.pos
  obtain ⟨h₁,h₂⟩ := odd_run_values hb s u hu.pos
  have hh := gap_nine_values hb m
  rw [← hm, show 4*m+1-1 = 4*m by omega, hh.1] at h₁
  rw [← hm, show 2*(4*m+1)-1 = 8*m+1 by omega, hh.2] at h₂
  dsimp
  refine ⟨by omega, h₁, ?_⟩
  rw [show 2*(2^s*u-1)+1 = 2*(2^s*u)-1 by omega]
  exact h₂

private theorem factor_two_unique {s t u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2^s*u = 2^t*v) : s=t ∧ u=v := by
  induction s generalizing t with
  | zero =>
    cases t with
    | zero => simpa using h
    | succ t =>
      rw [pow_zero, one_mul, pow_succ,
        show 2^t*2*v = 2*(2^t*v) by ring] at h
      have hm := Nat.odd_iff.mp hu
      rw [h] at hm
      omega
  | succ s ih =>
    cases t with
    | zero =>
      rw [pow_zero, one_mul, pow_succ,
        show 2^s*2*u = 2*(2^s*u) by ring] at h
      have hm := Nat.odd_iff.mp hv
      rw [← h] at hm
      omega
    | succ t =>
      rw [pow_succ, pow_succ, show 2^s*2*u = 2*(2^s*u) by ring,
        show 2^t*2*v = 2*(2^t*v) by ring] at h
      obtain ⟨he,hv⟩ := ih (t := t) (by omega)
      exact ⟨congrArg Nat.succ he, hv⟩

/-- The gap location and its ternary depth, with the corresponding odd quotient. -/
def GapWitness {α : Type*} (b : ℕ → α) :=
  {p : ℕ × ℕ × ℕ // Odd p.2.2 ∧ 4*p.1+1 = 3^p.2.1*p.2.2 ∧ b p.1 ≠ b (9*p.1+2)}

/-- Each gap witness accounts for one even boundary at each ternary depth. -/
noncomputable def gapWitnessEquiv {α : Type*} {b : ℕ → α} (hb : Invariant b) :
    GapWitness b ≃ {n : ℕ // b n ≠ b (2*n+1)} := by
  let f (p : GapWitness b) : {n : ℕ // b n ≠ b (2*n+1)} :=
    ⟨2^p.1.2.1*p.1.2.2-1, by
      obtain ⟨_,h₁,h₂⟩ := even_edge_of_gap_nine hb _ _ _ p.2.1 p.2.2.1
      rw [h₁, h₂]
      exact p.2.2.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hh
    obtain ⟨hp,_,_⟩ := even_edge_of_gap_nine hb _ _ _ p.2.1 p.2.2.1
    obtain ⟨hq,_,_⟩ := even_edge_of_gap_nine hb _ _ _ q.2.1 q.2.2.1
    have he : 2^p.1.2.1*p.1.2.2 = 2^q.1.2.1*q.1.2.2 := by
      rw [← hp, ← hq]
      exact congrArg (fun n => n.val+1) hh
    obtain ⟨hs,hu⟩ := factor_two_unique p.2.1 q.2.1 he
    apply Subtype.ext
    have hmp := p.2.2.1
    rw [hs, hu, ← q.2.2.1] at hmp
    exact Prod.ext (by omega) (Prod.ext hs hu)
  · intro n
    obtain ⟨s,u,m,hu,hn,hm,h₁,h₂⟩ := gap_nine_of_even_edge hb n.1 n.2
    have he : b m ≠ b (9*m+2) := by simpa only [h₁,h₂] using n.2
    refine ⟨⟨⟨m,s,u⟩,hu,hm,he⟩, Subtype.ext ?_⟩
    change 2^s*u-1 = n.1
    omega

/-- The origin-regularized harmonic series of even edges reindexes exactly by
$(m,s,u)$ with $4m+1=3^s u$, with weights $3^s/(2^s(4m+1))$. -/
theorem reindex_harmonic {α : Type*} {b : ℕ → α} (hb : Invariant b) :
    Summable (fun n : {n : ℕ // b n ≠ b (2*n+1)} => (1:ℝ)/(n.1+1)) ↔
    Summable (fun p : GapWitness b => (3:ℝ)^p.1.2.1/(2^p.1.2.1*(4*(p.1.1:ℝ)+1))) := by
  let f (n : {n : ℕ // b n ≠ b (2*n+1)}) := (1:ℝ)/(n.1+1)
  change Summable f ↔ _
  rw [← (gapWitnessEquiv hb).summable_iff (f := f)]
  apply Iff.of_eq
  congr 1
  funext p
  obtain ⟨h,_,_⟩ := even_edge_of_gap_nine hb _ _ _ p.2.1 p.2.2.1
  change (1:ℝ)/((2^p.1.2.1*p.1.2.2-1:ℕ)+1) = _
  have he : ((2^p.1.2.1*p.1.2.2-1:ℕ):ℝ)+1 = 2^p.1.2.1*p.1.2.2 := by exact_mod_cast h
  have ht : (4*(p.1.1:ℝ)+1) = (3:ℝ)^p.1.2.1*p.1.2.2 := by exact_mod_cast p.2.2.1
  have hu : (0:ℝ) < p.1.2.2 := by exact_mod_cast p.2.1.pos
  rw [he, ht]
  field_simp


end CollatzBirthArithmetic


/- Harmonic masses of birth and even disagreement events. -/

namespace CollatzBirthArithmetic.Mass

private def edge (b : ℕ → Bool) (n : ℕ) : ℝ :=
  if b n = b (n+1) then 0 else 1

private def birth (b : ℕ → Bool) (n : ℕ) : ℝ :=
  if b n = b (n+1) ∧ b n ≠ b (2*n+1) then 1 else 0

noncomputable def edgeTerm (b : ℕ → Bool) (n : ℕ) : ℝ := edge b n / n
noncomputable def birthTerm (b : ℕ → Bool) (n : ℕ) : ℝ := birth b n / n

private theorem edge_nonneg (b : ℕ → Bool) (n : ℕ) : 0 ≤ edge b n := by
  unfold edge
  split <;> norm_num

private theorem birth_nonneg (b : ℕ → Bool) (n : ℕ) : 0 ≤ birth b n := by
  unfold birth
  split <;> norm_num

private theorem edgeTerm_nonneg (b : ℕ → Bool) (n : ℕ) : 0 ≤ edgeTerm b n :=
  div_nonneg (edge_nonneg b n) (by positivity)

private theorem birthTerm_nonneg (b : ℕ → Bool) (n : ℕ) : 0 ≤ birthTerm b n :=
  div_nonneg (birth_nonneg b n) (by positivity)

private theorem birth_bound (b : ℕ → Bool) (even : ∀ n, b (2*n) = b n) (n : ℕ) :
    birth b n ≤ edge b (2*n) := by
  unfold birth edge
  rw [even]
  split <;> split <;> simp_all

private theorem children_exact (b : ℕ → Bool) (even : ∀ n, b (2*n) = b n) (n : ℕ) :
    edge b (2*n) + edge b (2*n+1) = edge b n + 2 * birth b n := by
  unfold edge birth
  rw [even, show 2*n+1+1 = 2*(n+1) by omega, even]
  cases b n <;> cases b (n+1) <;> cases b (2*n+1) <;> norm_num

private theorem odd_child (b : ℕ → Bool) (even : ∀ n, b (2*n) = b n) (n : ℕ) :
    edge b (2*n+1) ≤ edge b n + edge b (2*n) := by
  unfold edge
  rw [even, show 2*n+1+1 = 2*(n+1) by omega, even]
  cases b n <;> cases b (n+1) <;> cases b (2*n+1) <;> norm_num

private theorem even_term (b : ℕ → Bool) (n : ℕ) :
    edgeTerm b (2*n) = (edge b (2*n) / n) / 2 := by
  unfold edgeTerm
  push_cast
  rw [div_div, mul_comm (2:ℝ)]

private theorem odd_term (b : ℕ → Bool) (even : ∀ n, b (2*n) = b n) (n : ℕ) :
    edgeTerm b (2*n+1) ≤ (edge b (2*n+1) / n) / 2 := by
  by_cases hn : n = 0
  · subst n
    have he := even 1
    norm_num at he
    simp [edgeTerm, edge, he]
  · have hp : (0:ℝ) < n := by positivity
    unfold edgeTerm
    rw [div_div]
    apply div_le_div_of_nonneg_left (edge_nonneg ..) (by positivity)
    push_cast
    linarith

private theorem childTerm_upper_birth (b : ℕ → Bool) (even : ∀ n, b (2*n) = b n) (n : ℕ) :
    edgeTerm b (2*n) + edgeTerm b (2*n+1) ≤ edgeTerm b n / 2 + birthTerm b n := by
  calc
    edgeTerm b (2*n) + edgeTerm b (2*n+1) ≤
        (edge b (2*n) / n) / 2 + (edge b (2*n+1) / n) / 2 := by
      rw [even_term]
      exact add_le_add (le_refl _) (odd_term b even n)
    _ = edgeTerm b n / 2 + birthTerm b n := by
      rw [← add_div, ← add_div, children_exact b even]
      unfold edgeTerm birthTerm
      ring

private theorem childTerm_upper_even (b : ℕ → Bool) (even : ∀ n, b (2*n) = b n) (n : ℕ) :
    edgeTerm b (2*n) + edgeTerm b (2*n+1) ≤ edgeTerm b n / 2 + 2 * edgeTerm b (2*n) := by
  have h := div_le_div_of_nonneg_right (odd_child b even n) (show (0:ℝ) ≤ n by positivity)
  have he := even_term b n
  have ho := odd_term b even n
  rw [add_div] at h
  unfold edgeTerm at he ho ⊢
  linarith

private theorem birthTerm_bound (b : ℕ → Bool) (even : ∀ n, b (2*n) = b n) (n : ℕ) :
    birthTerm b n ≤ 2 * edgeTerm b (2*n) := by
  rw [even_term, show 2*(edge b (2*n) / n / 2) = edge b (2*n) / n by ring]
  exact div_le_div_of_nonneg_right (birth_bound b even n) (by positivity)

private theorem pairPrefix (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (2*N), f n = ∑ n ∈ Finset.range N, (f (2*n)+f (2*n+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = 2*N+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private theorem halvePrefix (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hh : ∀ n, f (2*n) + f (2*n+1) ≤ f n/2+g n) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n ≤ 2 * ∑ n ∈ Finset.range N, g n := by
  have hmono : ∑ n ∈ Finset.range N, f n ≤ ∑ n ∈ Finset.range (2*N), f n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun n _ _ => hf n)
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun n _ => hh n)
  rw [← pairPrefix, Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  linarith

/-- Convergence of the harmonic sum of mixed births is equivalent to convergence
of the harmonic sum of the even boundaries. The zero index has weight zero. -/
theorem summable_birth_iff_even_edge (b : ℕ → Bool) (even : ∀ n, b (2*n) = b n) :
    Summable (birthTerm b) ↔ Summable (fun n : ℕ => edgeTerm b (2*n)) := by
  constructor
  · intro hb
    have hprefix := halvePrefix _ _ (edgeTerm_nonneg b) (childTerm_upper_birth b even)
    have he : Summable (edgeTerm b) := by
      refine summable_of_sum_range_le (c := 2 * ∑' n, birthTerm b n) (edgeTerm_nonneg b) (fun N => ?_)
      have hn := hb.sum_le_tsum (Finset.range N) (fun n _ => birthTerm_nonneg b n)
      linarith [hprefix N]
    exact he.comp_injective (fun a z h => by omega)
  · intro he
    have hs := he.mul_left 2
    exact Summable.of_nonneg_of_le (birthTerm_nonneg b) (birthTerm_bound b even) hs

/-- If the even-edge harmonic mass is finite, then the entire boundary mass is finite. -/
theorem summable_even_edge_iff_edge (b : ℕ → Bool) (even : ∀ n, b (2*n) = b n) :
    Summable (fun n : ℕ => edgeTerm b (2*n)) ↔ Summable (edgeTerm b) := by
  constructor
  · intro he
    have hprefix := halvePrefix _ _ (edgeTerm_nonneg b) (childTerm_upper_even b even)
    refine summable_of_sum_range_le (c := 4 * ∑' n, edgeTerm b (2*n)) (edgeTerm_nonneg b) (fun N => ?_)
    have hn := he.sum_le_tsum (Finset.range N) (fun n _ => edgeTerm_nonneg b (2*n))
    have hh := hprefix N
    rw [← Finset.mul_sum] at hh
    linarith
  · intro he
    exact he.comp_injective (fun a z h => by omega)

private theorem summable_even_edge_iff_support (b : ℕ → Bool) (even : ∀ n, b (2*n) = b n) :
    Summable (fun n : ℕ => edgeTerm b (2*n)) ↔
    Summable (fun n : {n : ℕ // b n ≠ b (2*n+1)} => (1:ℝ)/(n.1+1)) := by
  let S : Set ℕ := {n | b n ≠ b (2*n+1)}
  let w := S.indicator (fun n : ℕ => (1:ℝ)/(n+1))
  let e (n : ℕ) := edgeTerm b (2*n)
  change Summable e ↔ Summable ((fun n : ℕ => (1:ℝ)/(n+1)) ∘ (Subtype.val : S → ℕ))
  rw [summable_subtype_iff_indicator]
  change Summable e ↔ Summable w
  rw [← summable_nat_add_iff (f := e) 1, ← summable_nat_add_iff (f := w) 1]
  have w_nonneg (n : ℕ) : 0 ≤ w n := Set.indicator_nonneg (fun _ _ => by positivity) _
  have cmp (i : ℕ) : e (i+1) ≤ w (i+1) ∧ w (i+1) ≤ 2*e (i+1) := by
    let n := i+1
    change e n ≤ w n ∧ w n ≤ 2*e n
    have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
    dsimp [e, w]
    unfold edgeTerm edge
    rw [even]
    by_cases h : b n ≠ b (2*n+1)
    · rw [if_neg h, Set.indicator_of_mem (show n ∈ S from h)]
      push_cast
      constructor
      · exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      · rw [show 2*((1:ℝ)/(2*(n:ℝ))) = 1/n by field_simp]
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    · rw [if_pos (not_not.mp h), Set.indicator_of_notMem (show n ∉ S from h)]
      simp
  constructor
  · intro hs
    exact Summable.of_nonneg_of_le (fun i => w_nonneg (i+1)) (fun i => (cmp i).2) (hs.mul_left 2)
  · intro hs
    exact Summable.of_nonneg_of_le (fun i => edgeTerm_nonneg b _) (fun i => (cmp i).1) hs

/-- The mixed-birth harmonic criterion can be checked on the gap-nine comparisons
with the exact ternary reweighting. -/
theorem summable_birth_iff_gap_nine (b : ℕ → Bool) (hb : Invariant b) :
    Summable (birthTerm b) ↔
    Summable (fun p : GapWitness b => (3:ℝ)^p.1.2.1/(2^p.1.2.1*(4*(p.1.1:ℝ)+1))) := by
  have even (n : ℕ) : b (2*n) = b n := by
    have h : Even (2*n) := ⟨n, by omega⟩
    simpa [C, CollatzConjecture.collatzStep, h] using (hb (2*n)).symm
  exact (summable_birth_iff_even_edge b even).trans
    ((summable_even_edge_iff_support b even).trans (reindex_harmonic hb))

end CollatzBirthArithmetic.Mass



/- Compressing large ternary depths of gap-nine disagreements. -/

namespace CollatzBirthArithmetic.Compression

private def V (m : ℕ) := (4*m+1).factorization 3
private def unit (m : ℕ) := (4*m+1)/3^(V m)

private theorem decompose (m : ℕ) : 4*m+1 = 3^(V m)*unit m :=
  (Nat.ordProj_mul_ordCompl_eq_self (4*m+1) 3).symm

private theorem unit_odd (m : ℕ) : Odd (unit m) := by
  have h : Odd (4*m+1) := ⟨2*m, by omega⟩
  rw [decompose m, Nat.odd_mul] at h
  exact h.2

private theorem unit_mod_three (m : ℕ) : ¬3 ∣ unit m :=
  Nat.not_dvd_ordCompl Nat.prime_three (by omega)

private def shift (m : ℕ) : ℕ :=
  let t := V m-2
  if (2^t*unit m)%3 = 1 then t else t+1

private def driver (m : ℕ) : ℕ := (2^(shift m)*unit m)/3

private theorem shift_bounds (m : ℕ) (h : 3 ≤ V m) :
    1 ≤ shift m ∧ (shift m+1 = V m ∨ shift m+2 = V m) := by
  dsimp only [shift]
  split <;> omega

private theorem driver_eq (m : ℕ) : 3*driver m+1 = 2^(shift m)*unit m := by
  let t := V m-2
  have hmod : (2^t*unit m)%3 ≠ 0 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with he|hu
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow he)
    · exact unit_mod_three m hu
  have hs : (2^(shift m)*unit m)%3 = 1 := by
    change (2^(if (2^t*unit m)%3 = 1 then t else t+1)*unit m)%3 = 1
    split
    · assumption
    · rw [pow_succ, show 2^t*2*unit m = 2*(2^t*unit m) by ring]
      omega
  unfold driver
  omega

private theorem driver_odd (m : ℕ) (hm : 3 ≤ V m) : Odd (driver m) := by
  obtain ⟨hs,_⟩ := shift_bounds m hm
  have h := driver_eq m
  rw [show shift m = (shift m-1)+1 by omega, pow_succ,
    show 2^(shift m-1)*2*unit m = 2*(2^(shift m-1)*unit m) by ring] at h
  rw [Nat.odd_iff]
  omega

private theorem even_label {α : Type*} {b : ℕ → α} (hb : Invariant b) (n : ℕ) :
    b (2*n) = b n := by
  have h : Even (2*n) := ⟨n, by omega⟩
  simpa [C, CollatzConjecture.collatzStep, h] using (hb (2*n)).symm

private theorem odd_label {α : Type*} {b : ℕ → α} (hb : Invariant b) (n : ℕ) :
    b (2*n+1) = b (3*n+2) := by
  have h : ¬ Even (2*n+1) := by simp
  have he : C (2*n+1) = 2*(3*n+2) := by
    simp [C, CollatzConjecture.collatzStep, h]
    omega
  rw [← hb (2*n+1), he, even_label hb]

private theorem odd_run {α : Type*} {b : ℕ → α} (hb : Invariant b) (s u : ℕ)
    (hu : 0 < u) : b (2^s*u-1) = b (3^s*u-1) := by
  induction s generalizing u with
  | zero => simp
  | succ s ih =>
    have hp : 0 < 2^s*u := by positivity
    have he : 2^(s+1)*u-1 = 2*(2^s*u-1)+1 := by
      rw [pow_succ,show 2^s*2*u = 2*(2^s*u) by ring]
      omega
    have hc : 3*(2^s*u-1)+2 = 2^s*(3*u)-1 := by
      rw [show 2^s*(3*u) = 3*(2^s*u) by ring]
      omega
    have ht : 3^(s+1)*u = 3^s*(3*u) := by rw [pow_succ]; ring
    rw [he, odd_label hb, hc, ht]
    exact ih _ (by omega)

private theorem F_label {α : Type*} {b : ℕ → α} (hb : Invariant b) {n : ℕ}
    (h : Odd n) : b (4*n+1) = b n := by
  rw [show 4*n+1 = 2*(2*n)+1 by omega, odd_label hb,
    show 3*(2*n)+2 = 2*(3*n+1) by omega, even_label hb]
  obtain ⟨k,hk⟩ := h
  have he : n=2*k+1 := by omega
  rw [he, odd_label hb, show 3*(2*k+1)+1 = 2*(3*k+2) by omega, even_label hb]

private theorem unaligned {α : Type*} {b : ℕ → α} (hb : Invariant b) {a : ℕ}
    (ha : a%4 = 3) : b (a-1) = b (3*a-1) := by
  let k := a/4
  have hk : a = 4*k+3 := by dsimp [k]; omega
  have he : b (a-1) = b (2*a-1) := by
    rw [hk, show 4*k+3-1 = 4*k+2 by omega, ← even_label hb (4*k+2),
      show 2*(4*k+2) = 8*k+4 by omega, show 2*(4*k+3)-1 = 8*k+5 by omega]
    exact edge_eight_add_four hb k
  have ho : b (2*a-1) = b (3*a-1) := by
    rw [show 2*a-1 = 2*(a-1)+1 by omega, odd_label hb]
    congr 1; omega
  exact he.trans ho

private theorem driver_labels {α : Type*} {b : ℕ → α} (hb : Invariant b) (m : ℕ)
    (hm : 3 ≤ V m) :
    b (9*driver m+2) = b m ∧ b (9*(4*driver m+1)+2) = b (9*m+2) := by
  let s := shift m
  let u := unit m
  let z := driver m
  let v := V m
  have hd : 3*z+1 = 2^s*u := driver_eq m
  have hp : 0 < u := (unit_odd m).pos
  have hstart : 9*z+2 = 2^s*(3*u)-1 := by
    rw [show 2^s*(3*u)=3*(2^s*u) by ring, ← hd]
    omega
  have hnext : 9*(4*z+1)+2 = 2^(s+2)*(3*u)-1 := by
    rw [pow_add, show (2:ℕ)^2=4 by decide,
      show 2^s*4*(3*u) = 12*(2^s*u) by ring, ← hd]
    omega
  have hfirst : b (9*z+2) = b (3^(s+1)*u-1) := by
    rw [hstart, odd_run hb s (3*u) (by omega), pow_succ, mul_assoc]
  have hsecond : b (9*(4*z+1)+2) = b (3^(s+3)*u-1) := by
    have he : 3^(s+3)*u = 3^(s+2)*(3*u) := by
      rw [show s+3=(s+2)+1 by omega, pow_succ, mul_assoc]
    rw [hnext, odd_run hb (s+2) (3*u) (by omega), he]
  have hx : 3^v*u=4*m+1 := (decompose m).symm
  have hy : 3^(v+2)*u = 4*(9*m+2)+1 := by
    rw [pow_add, show (3:ℕ)^2=9 by decide, show 3^v*9*u = 9*(3^v*u) by ring, hx]
    omega
  change b (9*z+2) = b m ∧ b (9*(4*z+1)+2) = b (9*m+2)
  rw [hfirst, hsecond]
  have hx' : b (3^v*u-1) = b m := by
    rw [hx, show 4*m+1-1=2*(2*m) by omega, even_label hb, even_label hb]
  have hy' : b (3^(v+2)*u-1) = b (9*m+2) := by
    rw [hy, show 4*(9*m+2)+1-1=2*(2*(9*m+2)) by omega, even_label hb, even_label hb]
  obtain ⟨_,hs⟩ := shift_bounds m hm
  change s+1=v ∨ s+2=v at hs
  rcases hs with hs|hs
  · rw [hs, show s+3=v+2 by omega]
    exact ⟨hx',hy'⟩
  · have hm₁ : 3*(3^(s+1)*u) = 3^v*u := by rw [← hs,pow_succ]; ring
    have hm₂ : 3*(3^(s+3)*u) = 3^(v+2)*u := by
      rw [show v+2=(s+3)+1 by omega,pow_succ]
      ring
    rw [hx] at hm₁
    rw [hy] at hm₂
    have hh₁ : (3^(s+1)*u)%4 = 3 := by omega
    have hh₂ : (3^(s+3)*u)%4 = 3 := by omega
    constructor
    · rw [unaligned hb hh₁, hm₁, ← hx]
      exact hx'
    · rw [unaligned hb hh₂, hm₂, ← hy]
      exact hy'

/-- Every gap-nine disagreement at ternary valuation at least three has a witness
at one of two explicit positive odd arguments. This holds for even original roots as well. -/
theorem high_disagreement_transport {α : Type*} {b : ℕ → α} (hb : Invariant b) {m : ℕ}
    (hm : 3 ≤ V m) (h : b m ≠ b (9*m+2)) :
    Odd (driver m) ∧
      (b (driver m) ≠ b (9*driver m+2) ∨ b (4*driver m+1) ≠ b (9*(4*driver m+1)+2)) := by
  have ho := driver_odd m hm
  refine ⟨ho, ?_⟩
  obtain ⟨h₁,h₂⟩ := driver_labels hb m hm
  by_contra! hno
  exact h (h₁.symm.trans (hno.1.symm.trans ((F_label hb ho).symm.trans (hno.2.trans h₂))))

private theorem driver_inj {m n : ℕ} (hm : 3 ≤ V m) (hn : 3 ≤ V n)
    (h : driver m = driver n) : m=n := by
  have he : 2^(shift m)*unit m = 2^(shift n)*unit n := by
    rw [← driver_eq m, ← driver_eq n, h]
  have fact (s u : ℕ) (hu : Odd u) : (2^s*u).factorization 2 = s := by
    have hno : ¬2∣u := by
      rw [Nat.odd_iff] at hu
      omega
    rw [Nat.factorization_mul (by positivity) hu.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hno, add_zero]
  have hs : shift m = shift n := by
    simpa only [fact _ _ (unit_odd m), fact _ _ (unit_odd n)] using
      congrArg (fun x : ℕ => x.factorization 2) he
  have hu : unit m = unit n := by
    rw [hs] at he
    exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  have hVm := (shift_bounds m hm).2
  have hVn := (shift_bounds n hn).2
  have hvm : V m = V n := by
    by_contra hv
    have hcases : V m+1=V n ∨ V n+1=V m := by omega
    have hm' := decompose m
    have hn' := decompose n
    rcases hcases with hlt|hlt
    · rw [← hlt, pow_succ, ← hu, show 3^(V m)*3*unit m = 3*(3^(V m)*unit m) by ring, ← hm'] at hn'
      omega
    · rw [← hlt, pow_succ, hu, show 3^(V n)*3*unit n = 3*(3^(V n)*unit n) by ring, ← hn'] at hm'
      omega
  have hm' := decompose m
  rw [hvm, hu, ← decompose n] at hm'
  omega

private theorem driver_size (m : ℕ) (hm : 3 ≤ V m) :
    4*driver m+2 ≤ 2*(2^(V m)*unit m) := by
  have hs := (shift_bounds m hm).2
  have hd := driver_eq m
  have hp : (2:ℕ)^(shift m+1) ≤ 2^(V m) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hp
  have hh := Nat.mul_le_mul_right (unit m) hp
  have hform : 2^(shift m)*2*unit m = 2*(2^(shift m)*unit m) := by ring
  rw [hform, ← hd] at hh
  omega

/-- The arithmetic roots of gap-nine disagreements. -/
def Roots (b : ℕ → Bool) (S : Set ℕ) := {m : ℕ // m ∈ S ∧ b m ≠ b (9*m+2)}

/-- The witnesses of the exact weighted series restricted to a set of roots. -/
def Restricted (b : ℕ → Bool) (S : Set ℕ) := {p : GapWitness b // p.1.1 ∈ S}

private def root (b : ℕ → Bool) (p : GapWitness b) : ℕ := p.1.1
private def depth (b : ℕ → Bool) (p : GapWitness b) : ℕ := p.1.2.1

private theorem depth_le {b : ℕ → Bool} (p : GapWitness b) : depth b p ≤ V (root b p) := by
  apply (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp
  exact ⟨p.1.2.2, p.2.2.1⟩

private def targetTag (b : ℕ → Bool) (m : ℕ) : Fin 3 :=
  if V m < 3 then 0 else if b (driver m) ≠ b (9*driver m+2) then 1 else 2

private def targetSeed (b : ℕ → Bool) (m : ℕ) : ℕ :=
  if V m < 3 then m else if b (driver m) ≠ b (9*driver m+2) then driver m else 4*driver m+1

private theorem tag_seed_inj (b : ℕ → Bool) :
    Function.Injective (fun m => (targetTag b m,targetSeed b m)) := by
  intro m n h
  have ht := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  change targetTag b m = targetTag b n at ht
  change targetSeed b m = targetSeed b n at hs
  by_cases hm : V m < 3 <;> by_cases hn : V n < 3
  · simpa [targetSeed, hm, hn] using hs
  · by_cases hdn : b (driver n) ≠ b (9*driver n+2) <;>
      simp [targetTag, hm, hn, hdn] at ht
  · by_cases hdm : b (driver m) ≠ b (9*driver m+2) <;>
      simp [targetTag, hm, hn, hdm] at ht
  · by_cases hdm : b (driver m) ≠ b (9*driver m+2) <;>
      by_cases hdn : b (driver n) ≠ b (9*driver n+2)
    · apply driver_inj (by omega) (by omega)
      simpa [targetSeed, hm, hn, hdm, hdn] using hs
    · simp [targetTag, hm, hn, hdm, hdn] at ht
    · simp [targetTag, hm, hn, hdm, hdn] at ht
    · apply driver_inj (by omega) (by omega)
      simp [targetSeed, hm, hn, hdm, hdn] at hs
      omega

private theorem endpoint_mem {b : ℕ → Bool} {S : Set ℕ} (hb : Invariant b)
    (hS : ∀ n : ℕ, Odd n → n ∈ S) (p : Restricted b S) :
    targetSeed b (root b p.1) ∈ S ∧
      b (targetSeed b (root b p.1)) ≠ b (9*targetSeed b (root b p.1)+2) := by
  let m := root b p.1
  have hmS : m ∈ S := p.2
  have hd : b m ≠ b (9*m+2) := p.1.2.2.2
  change targetSeed b m ∈ S ∧ b (targetSeed b m) ≠ b (9*targetSeed b m+2)
  by_cases h : V m < 3
  · simpa [targetSeed, h] using And.intro hmS hd
  · obtain ⟨ho,hd'⟩ := high_disagreement_transport hb (show 3 ≤ V m by omega) hd
    by_cases hz : b (driver m) ≠ b (9*driver m+2)
    · simpa [targetSeed,h,hz] using And.intro (hS _ ho) hz
    · have hF : Odd (4*driver m+1) := ⟨2*driver m, by omega⟩
      simpa [targetSeed,h,hz] using And.intro (hS _ hF) (hd'.resolve_left hz)

private def index {b : ℕ → Bool} {S : Set ℕ} (hb : Invariant b)
    (hS : ∀ n : ℕ, Odd n → n ∈ S) (p : Restricted b S) : Fin 3 × (Roots b S × ℕ) :=
  (targetTag b (root b p.1),
    (⟨targetSeed b (root b p.1), endpoint_mem hb hS p⟩, V (root b p.1) - depth b p.1))

private theorem index_injective {b : ℕ → Bool} {S : Set ℕ} (hb : Invariant b)
    (hS : ∀ n : ℕ, Odd n → n ∈ S) : Function.Injective (index hb hS) := by
  intro p q hh
  have hr : root b p.1 = root b q.1 :=
    tag_seed_inj b (congrArg (fun v => (v.1,v.2.1.val)) hh)
  have hd' := congrArg (fun x => x.2.2) hh
  change V (root b p.1)-depth b p.1 = V (root b q.1)-depth b q.1 at hd'
  have hp := depth_le p.1
  have hq := depth_le q.1
  rw [hr] at hd' hp
  have hd : depth b p.1=depth b q.1 := by omega
  have h₁ := p.1.2.2.1
  have h₂ := q.1.2.2.1
  change 4*(root b p.1)+1 = 3^(depth b p.1)*p.1.1.2.2 at h₁
  change 4*(root b q.1)+1 = 3^(depth b q.1)*q.1.1.2.2 at h₂
  rw [hr, hd, h₂] at h₁
  have hquot : p.1.1.2.2=q.1.1.2.2 :=
    (Nat.eq_of_mul_eq_mul_left (by positivity) h₁).symm
  exact Subtype.ext (Subtype.ext (Prod.ext hr (Prod.ext hd hquot)))

private theorem target_size (b : ℕ → Bool) (m : ℕ) :
    targetSeed b m+1 ≤ 3*(2^(V m)*unit m) := by
  by_cases hm : V m < 3
  · have hs : (3:ℕ)^(V m) ≤ 3*2^(V m) := by
      have h : V m=0 ∨ V m=1 ∨ V m=2 := by omega
      rcases h with h|h|h <;> norm_num [h]
    have hp := Nat.mul_le_mul_right (unit m) hs
    rw [← decompose m, mul_assoc] at hp
    simpa only [targetSeed, if_pos hm] using (show m+1 ≤ 3*(2^(V m)*unit m) by omega)
  · have hh := driver_size m (by omega)
    have h : targetSeed b m+1 ≤ 4*driver m+2 := by
      unfold targetSeed
      rw [if_neg hm]
      split <;> omega
    omega

private noncomputable def w {b : ℕ → Bool} (p : GapWitness b) : ℝ :=
  (3:ℝ)^p.1.2.1/(2^p.1.2.1*(4*(p.1.1:ℝ)+1))

private theorem weight_factor {b : ℕ → Bool} (p : GapWitness b) :
    w p = ((2:ℝ)/3)^(V (root b p)-depth b p)/((2:ℝ)^(V (root b p))*unit (root b p)) := by
  let m := root b p
  let d := depth b p
  let r := V m-d
  have hd : d ≤ V m := depth_le p
  have hu : (0:ℝ)<unit m := by exact_mod_cast (unit_odd m).pos
  have he : 4*(m:ℝ)+1 = (3:ℝ)^(V m)*(unit m:ℝ) := by exact_mod_cast decompose m
  have h₃ : (3:ℝ)^(V m) = (3:ℝ)^d*3^r := by rw [← pow_add]; congr 1; dsimp [r]; omega
  have h₂ : (2:ℝ)^(V m) = (2:ℝ)^d*2^r := by rw [← pow_add]; congr 1; dsimp [r]; omega
  change (3:ℝ)^d/(2^d*(4*(m:ℝ)+1)) = ((2:ℝ)/3)^r/(2^(V m)*unit m)
  rw [he, h₃, h₂, div_pow]
  field_simp

private theorem compressed_weight {b : ℕ → Bool} (p : GapWitness b) :
    w p ≤ ((3:ℝ)/(targetSeed b (root b p)+1))*((2:ℝ)/3)^(V (root b p)-depth b p) := by
  let m := root b p
  let r := V m-depth b p
  have hu : (0:ℝ)<unit m := by exact_mod_cast (unit_odd m).pos
  have hs : (targetSeed b m:ℝ)+1 ≤ 3*((2:ℝ)^(V m)*unit m) := by exact_mod_cast target_size b m
  have h : (1:ℝ)/((2:ℝ)^(V m)*unit m) ≤ 3/((targetSeed b m:ℝ)+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul] using hs
  rw [weight_factor]
  change ((2:ℝ)/3)^r/((2:ℝ)^(V m)*unit m) ≤
    (3/((targetSeed b m:ℝ)+1))*((2:ℝ)/3)^r
  have hw := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ ((2:ℝ)/3)^r by positivity)
  calc
    _ = (1/((2:ℝ)^(V m)*unit m))*((2:ℝ)/3)^r := by
      simp only [div_eq_mul_inv, one_mul, mul_comm]
    _ ≤ _ := hw

private noncomputable def rootWeight {b : ℕ → Bool} {S : Set ℕ} (m : Roots b S) : ℝ := 1/(m.1+1)

/-- The ternary weight can be dropped on the actual disagreement set. The result
applies globally or after restriction to odd roots. -/
theorem restricted_summable_iff {b : ℕ → Bool} (hb : Invariant b) (S : Set ℕ)
    (hS : ∀ n : ℕ, Odd n → n ∈ S) :
    Summable (fun p : Restricted b S => w p.1) ↔ Summable (rootWeight (b:=b) (S:=S)) := by
  constructor
  · intro hs
    let f (m : Roots b S) : Restricted b S :=
      ⟨⟨⟨m.1,0,4*m.1+1⟩,⟨2*m.1,by change 4*m.1+1=2*(2*m.1)+1; ring⟩,by simp,m.2.2⟩,m.2.1⟩
    have hf : Function.Injective f := by
      intro p q hh
      exact Subtype.ext (congrArg (fun z : Restricted b S => z.1.1.1) hh)
    apply Summable.of_nonneg_of_le (fun _ => by unfold rootWeight; positivity) _ ((hs.comp_injective hf).mul_left 4)
    intro m
    have he : w (f m).1 = (1:ℝ)/(4*(m.1:ℝ)+1) := by simp [w,f]
    unfold rootWeight
    change (1:ℝ)/(m.1+1) ≤ 4*w (f m).1
    rw [he, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  · intro hs
    let g (t : Roots b S × ℕ) : ℝ := (3*rootWeight t.1)*((2:ℝ)/3)^t.2
    have hgn : 0 ≤ g := by intro t; unfold g rootWeight; positivity
    have he : Summable (fun r : ℕ => ((2:ℝ)/3)^r) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hg : Summable g := by
      apply (summable_prod_of_nonneg hgn).mpr
      refine ⟨fun m => he.mul_left (3*rootWeight m), ?_⟩
      simp only [g, tsum_mul_left]
      exact (hs.mul_left 3).mul_right _
    let G (t : Fin 3 × (Roots b S × ℕ)) : ℝ := g t.2
    have hGn : 0 ≤ G := fun _ => hgn _
    have hG : Summable G := (summable_prod_of_nonneg hGn).mpr
      ⟨fun _ => hg, (hasSum_fintype _).summable⟩
    apply Summable.of_nonneg_of_le (fun p => by unfold w; positivity) _
      (hG.comp_injective (index_injective hb hS))
    intro p
    have hw := compressed_weight p.1
    change w p.1 ≤ (3*(1/((targetSeed b (root b p.1):ℝ)+1)))*
      ((2:ℝ)/3)^(V (root b p.1)-depth b p.1)
    simpa only [mul_one_div] using hw

set_option maxHeartbeats 800000 in
/-- Global unweighting of the harmonic gap-nine criterion. -/
theorem summable_iff {b : ℕ → Bool} (hb : Invariant b) :
    Summable (fun p : GapWitness b => (3:ℝ)^p.1.2.1/(2^p.1.2.1*(4*(p.1.1:ℝ)+1))) ↔
    Summable (fun m : {m : ℕ // b m ≠ b (9*m+2)} => (1:ℝ)/(m.1+1)) := by
  let E : Restricted b Set.univ ≃ GapWitness b :=
    ⟨Subtype.val, fun p => ⟨p, Set.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  let F : Roots b Set.univ ≃ {m : ℕ // b m ≠ b (9*m+2)} :=
    ⟨fun m => ⟨m.1,m.2.2⟩, fun m => ⟨m.1,Set.mem_univ _,m.2⟩, fun _ => rfl, fun _ => rfl⟩
  have he : Summable (fun p : Restricted b Set.univ => w p.1) ↔ Summable (w (b:=b)) :=
    E.summable_iff (f := w (b:=b))
  let f (m : {m : ℕ // b m ≠ b (9*m+2)}) : ℝ := 1/((m.1:ℝ)+1)
  have hf' : Summable (f ∘ ⇑F) ↔ Summable f := F.summable_iff (f := f)
  have hf : Summable (rootWeight (b:=b) (S:=Set.univ)) ↔ Summable f := hf' 
  change Summable (w (b:=b)) ↔ Summable f
  rw [← he, ← hf]
  exact restricted_summable_iff hb Set.univ (fun _ _ => Set.mem_univ _)


end CollatzBirthArithmetic.Compression


/- A bounded signed sum with positive, comparable coefficients balances
the two directed disagreement sums. The last theorem supplies the elementary
signed estimate for an arbitrary bounded doubling-invariant label. -/
namespace CollatzSignedPrefixBalance
open scoped Classical

noncomputable def weight (n : ℕ) : ℝ := 1/((n:ℝ)+1)

private theorem wpos (n : ℕ) : 0 < weight n := by unfold weight; positivity

private theorem sum_indicator (P : Set ℕ) (D : Finset ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ D, P.indicator f n = ∑ n ∈ D.filter (·∈P), f n := by
  rw [Finset.sum_filter]
  simp only [Set.indicator_apply]

noncomputable def part (c : ℕ → ℕ → ℝ) (F : ℕ → Finset ℕ) (P : Set ℕ) (X : ℕ) : ℝ :=
  ∑ z ∈ (F X).filter (·∈P), c X z

private theorem one_direction (P Q : Set ℕ) (c : ℕ → ℕ → ℝ) (F : ℕ → Finset ℕ) (B : ℝ)
    (pos : ∀ X z, 0 ≤ c X z)
    (upper : ∀ X z, c X z ≤ 14 * weight z)
    (cover : ∀ X z, 4*z+1 ≤ X → z∈F X ∧ weight z ≤ 80*c X z)
    (bal : ∀ X, part c F Q X ≤ part c F P X + B)
    (hP : Summable (fun z : P => weight z.1)) : Summable (fun z : Q => weight z.1) := by
  change Summable (weight ∘ (Subtype.val : Q → ℕ))
  rw [summable_subtype_iff_indicator]
  change Summable (weight ∘ (Subtype.val : P → ℕ)) at hP
  rw [summable_subtype_iff_indicator] at hP
  have ip (n : ℕ) : 0 ≤ P.indicator weight n := Set.indicator_nonneg (fun z _ => (wpos z).le) n
  have iq (n : ℕ) : 0 ≤ Q.indicator weight n := Set.indicator_nonneg (fun z _ => (wpos z).le) n
  have cap (X : ℕ) : part c F P X ≤ 14 * ∑' n, P.indicator weight n := by
    calc
      _ ≤ ∑ z ∈ (F X).filter (·∈P), 14 * weight z := Finset.sum_le_sum (fun z _ => upper X z)
      _ = 14 * ∑ n ∈ F X, P.indicator weight n := by rw [sum_indicator,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hP.sum_le_tsum _ fun n _ => ip n) (by norm_num)
  refine summable_of_sum_range_le (c:=80*(14*(∑' n, P.indicator weight n)+B)) iq (fun N => ?_)
  let X := 4*N+1
  have sub : (Finset.range N).filter (·∈Q) ⊆ (F X).filter (·∈Q) := by
    intro z hz
    obtain ⟨hz,hq⟩ := Finset.mem_filter.mp hz
    have h := Finset.mem_range.mp hz
    exact Finset.mem_filter.mpr ⟨(cover X z (by dsimp [X]; omega)).1,hq⟩
  calc
    _ = ∑ z ∈ (Finset.range N).filter (·∈Q), weight z := sum_indicator _ _ _
    _ ≤ ∑ z ∈ (Finset.range N).filter (·∈Q), 80*c X z := by
      apply Finset.sum_le_sum
      intro z hz
      have h := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
      exact (cover X z (by dsimp [X]; omega)).2
    _ ≤ ∑ z ∈ (F X).filter (·∈Q), 80*c X z :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => mul_nonneg (by norm_num) (pos X z))
    _ = 80 * part c F Q X := by rw [part,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [bal X,cap X]) (by norm_num)

/-- Coefficients vanish off a finite set and compare uniformly with reciprocal
weights. Bounded signed prefixes then force both orientations to be summable
together. The support may grow arbitrarily quickly with X. -/
theorem orientations_iff (P Q : Set ℕ) (c : ℕ → ℕ → ℝ) (F : ℕ → Finset ℕ) (B : ℝ)
    (pos : ∀ X z, 0 ≤ c X z)
    (upper : ∀ X z : ℕ, c X z ≤ 14/(4*(z:ℝ)+1))
    (lower : ∀ X z : ℕ, 4*z+1 ≤ X → (1/20:ℝ)/(4*(z:ℝ)+1) ≤ c X z)
    (support : ∀ X z, z∉F X → c X z=0)
    (balanced : ∀ X, |part c F P X - part c F Q X| ≤ B) :
    Summable (fun z : P => (1:ℝ)/(z.1+1)) ↔ Summable (fun z : Q => (1:ℝ)/(z.1+1)) := by
  have up (X z : ℕ) : c X z ≤ 14*weight z := by
    apply (upper X z).trans
    unfold weight
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) z])
  have cv (X z : ℕ) (h : 4*z+1≤X) : z∈F X ∧ weight z ≤ 80*c X z := by
    have hc := lower X z h
    constructor
    · by_contra hn
      rw [support X z hn] at hc
      exact (not_le_of_gt (by positivity)) hc
    · calc
        weight z ≤ 4/(4*(z:ℝ)+1) := by
          unfold weight
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          linarith
        _ = 80*((1/20:ℝ)/(4*(z:ℝ)+1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)
  constructor
  · apply one_direction P Q c F B pos up cv
    intro X
    have h := (abs_le.mp (balanced X)).1
    linarith
  · apply one_direction Q P c F B pos up cv
    intro X
    have h := (abs_le.mp (balanced X)).2
    linarith


private theorem split_twice (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (2*N), f i = ∑ n ∈ Finset.range N, (f (2*n) + f (2*n+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=2*N+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ring

private theorem reciprocal_step (x : ℝ) (hx : 0<x) :
    1/x - 1/(x+1) = 1/(x*(x+1)) := by
  field_simp
  ring

/-- Signed even-edge harmonic variation is bounded at every finite prefix
for every bounded real label invariant under doubling. -/
theorem even_edge_bound (b : ℕ → ℝ) (h0 : ∀ n, 0 ≤ b n) (h1 : ∀ n, b n ≤ 1)
    (even : ∀ n, b (2*n)=b n) (N : ℕ) :
    |∑ n ∈ Finset.range N, (b n - b (2*n+1))/((n:ℝ)+1)| ≤ 2 := by
  let f (n : ℕ) := b n/((n:ℝ)+1)
  let r (n : ℕ) := b n*(1/(2*(n:ℝ)+1)-1/(2*(n:ℝ)+2))
  let A (M : ℕ) := ∑ n ∈ Finset.range M, f n
  let R (M : ℕ) := ∑ n ∈ Finset.range M, r n
  have f0 (n : ℕ) : 0≤f n := div_nonneg (h0 n) (by positivity)
  have rm (n : ℕ) : 0≤r n ∧ r n ≤ 1/((n:ℝ)+1)-1/((n:ℝ)+2) := by
    have hn : (0:ℝ)≤n := Nat.cast_nonneg n
    have hd0 : 0 ≤ 1/(2*(n:ℝ)+1)-1/(2*(n:ℝ)+2) := sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith))
    refine ⟨mul_nonneg (h0 n) hd0,?_⟩
    calc
      _ ≤ 1/(2*(n:ℝ)+1)-1/(2*(n:ℝ)+2) := by
        simpa [r] using mul_le_mul_of_nonneg_right (h1 n) hd0
      _ = 1/((2*(n:ℝ)+1)*(2*(n:ℝ)+2)) := by
        convert reciprocal_step (2*(n:ℝ)+1) (by positivity) using 1 <;> ring_nf
      _ ≤ 1/(((n:ℝ)+1)*((n:ℝ)+2)) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = _ := by convert (reciprocal_step ((n:ℝ)+1) (by positivity)).symm using 1 <;> ring_nf
  have r0 : 0 ≤ R N := Finset.sum_nonneg fun n _ => (rm n).1
  have rcap (M : ℕ) : R M ≤ 1-1/((M:ℝ)+1) := by
    induction M with
    | zero => simp [R]
    | succ M ih =>
      change (∑ n ∈ Finset.range (M+1), r n) ≤ _
      rw [Finset.sum_range_succ]
      change R M + r M ≤ _
      push_cast
      rw [show (M:ℝ)+1+1=(M:ℝ)+2 by ring]
      linarith [ih,(rm M).2]
  have tail : A (2*N) - A N = ∑ n ∈ Finset.range N, f (N+n) := by
    simp only [A, two_mul, Finset.sum_range_add]
    ring
  have tail0 : 0 ≤ A (2*N)-A N := by rw [tail]; exact Finset.sum_nonneg fun n _ => f0 _
  have tail1 : A (2*N)-A N ≤ 1 := by
    rw [tail]
    calc
      _ ≤ ∑ _n ∈ Finset.range N, (1:ℝ)/((N:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro n _
        unfold f
        push_cast
        exact (div_le_div_of_nonneg_right (h1 _) (by positivity)).trans
          (one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
      _ ≤ 1 := by simp; field_simp; linarith
  have eq : (∑ n ∈ Finset.range N, (b n-b (2*n+1))/((n:ℝ)+1)) = 2*(R N-(A (2*N)-A N)) := by
    unfold R A
    rw [split_twice,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [r,f]
    rw [even]
    push_cast
    field_simp
    ring
  rw [eq,abs_le]
  constructor <;> linarith [rcap N,show (0:ℝ)≤1/((N:ℝ)+1) by positivity]


def down (b : ℕ → Bool) : Set ℕ := {z | b z=true ∧ b (9*z+2)=false}
def up (b : ℕ → Bool) : Set ℕ := {z | b z=false ∧ b (9*z+2)=true}

theorem signed_to_parts (b : ℕ → Bool) (c : ℕ → ℕ → ℝ) (F : ℕ → Finset ℕ) (X : ℕ) :
    (∑ z ∈ F X, c X z * (((b z).toNat:ℝ) - ((b (9*z+2)).toNat:ℝ))) =
      part c F (down b) X - part c F (up b) X := by
  unfold part
  simp only [Finset.sum_filter, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  cases h : b z <;> cases j : b (9*z+2) <;> simp [down,up,h,j]

theorem even_edge_bool (b : ℕ → Bool) (he : ∀ n, b (2*n)=b n) (N : ℕ) :
    |∑ n ∈ Finset.range N, (((b n).toNat:ℝ)-((b (2*n+1)).toNat:ℝ))/((n:ℝ)+1)| ≤ 2 := by
  apply even_edge_bound (fun n => ((b n).toNat:ℝ))
  · intro n; positivity
  · intro n; cases h : b n <;> norm_num
  · intro n; rw [he]

end CollatzSignedPrefixBalance


/- Capped reciprocal weights for the finite signed prefix of the actual
even-edge decomposition. The previous high-valuation root pays the entire
negative driver term from valuation five onwards. -/
namespace CollatzSignedCap

def den (v u j : ℕ) := 2^j*3^(v-j)*u
noncomputable def piece (X v u j : ℕ) : ℝ :=
  if den v u j ≤ X then (1:ℝ)/(den v u j : ℝ) else 0
noncomputable def W (X v u : ℕ) : ℝ := ∑ j∈Finset.range (v+1),piece X v u j
noncomputable def B (X v u : ℕ) : ℝ := min (W X v u) (6/((3:ℝ)^v*(u:ℝ)))
noncomputable def R (X v u : ℕ) : ℝ := W X v u-B X v u

theorem nonneg_piece (X v u j : ℕ) : 0 ≤ piece X v u j := by
  unfold piece; split <;> positivity
theorem nonnegW (X v u : ℕ) : 0 ≤ W X v u := Finset.sum_nonneg fun j _ => nonneg_piece X v u j
theorem nonnegB (X v u : ℕ) : 0 ≤ B X v u := le_min (nonnegW ..) (by positivity)
theorem nonnegR (X v u : ℕ) : 0 ≤ R X v u := sub_nonneg.mpr (min_le_left ..)
theorem splitW (X v u : ℕ) : W X v u=B X v u+R X v u := by unfold R; ring
theorem base_upper (X v u : ℕ) : B X v u≤6/((3:ℝ)^v*(u:ℝ)) := min_le_right ..
theorem rem_le_full (X v u : ℕ) : R X v u≤W X v u := sub_le_self _ (nonnegB ..)

private theorem full_piece (v u j : ℕ) (hu : 0<u) (hj : j≤v) :
    (1:ℝ)/(den v u j:ℝ) = ((3:ℝ)/2)^j/((3:ℝ)^v*(u:ℝ)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hp : (u:ℝ)≠0 := by exact_mod_cast hu.ne'
  unfold den
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add,div_pow]; field_simp

private theorem series (v : ℕ) : (∑ j∈Finset.range (v+1),((3:ℝ)/2)^j)=3*((3:ℝ)/2)^v-2 := by
  induction v with
  | zero => norm_num
  | succ v ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

private theorem full_upper (X v u : ℕ) (hu : 0<u) :
    W X v u ≤ (3*((3:ℝ)/2)^v-2)/((3:ℝ)^v*(u:ℝ)) := by
  rw [←series,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  rw [←full_piece _ _ _ hu (by have := Finset.mem_range.mp hj;omega)]
  unfold piece; split
  · exact le_rfl
  · positivity

private theorem residual_formula (X v u : ℕ) :
    R X v u = max 0 (W X v u-6/((3:ℝ)^v*(u:ℝ))) := by
  unfold R B
  by_cases h : W X v u≤6/((3:ℝ)^v*(u:ℝ))
  · rw [min_eq_left h,max_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith),max_eq_right (by linarith)]

theorem zero_low (X v u : ℕ) (hu : 0<u) (hv : v≤2) : R X v u=0 := by
  rw [residual_formula,max_eq_left]
  have h := full_upper X v u hu
  have hnum : 3*((3:ℝ)/2)^v-2≤6 := by interval_cases v <;> norm_num
  linarith only [h,div_le_div_of_nonneg_right hnum (show 0≤(3:ℝ)^v*(u:ℝ) by positivity)]

theorem baseline (X v u : ℕ) (hu : 0<u) (hx : 3^v*u≤X) :
    1/((3:ℝ)^v*(u:ℝ))≤B X v u := by
  apply le_min
  · have hh : piece X v u 0 ≤ W X v u := Finset.single_le_sum
      (fun j _ => nonneg_piece X v u j) (Finset.mem_range.mpr (by omega))
    simpa [piece,den,hx] using hh
  · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

private theorem min_den (v u j : ℕ) (hj : j≤v) : 2^v*u≤den v u j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  unfold den
  rw [Nat.add_sub_cancel_left,pow_add]
  exact Nat.mul_le_mul_right u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) d))

theorem minimum_visible (X v u : ℕ) (h : 0<R X v u) : 2^v*u≤X := by
  by_contra! hno
  have hz : W X v u=0 := Finset.sum_eq_zero fun j hj => by
    have hh := min_den v u j (by have := Finset.mem_range.mp hj; omega)
    simp [piece,show ¬den v u j≤X by omega]
  linarith only [h,hz,rem_le_full X v u]

theorem driver_visible (X v u s z : ℕ) (_hu : 0<u) (hs : s<v)
    (hz : 3*z+1=2^s*u) (hr : 0<R X v u) : 4*z+1≤X := by
  have h := minimum_visible X v u hr
  have ha := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) (show s+1≤v by omega))
  rw [pow_succ',Nat.mul_assoc,←hz] at ha
  omega

private theorem residual_upper (X v u : ℕ) (hu : 0<u) (hr : 0<R X v u) :
    R X v u≤(3/(2:ℝ)^v-8/(3:ℝ)^v)/(u:ℝ) := by
  have eq := residual_formula X v u
  rw [max_eq_right (by by_contra! h; rw [max_eq_left h.le] at eq; linarith)] at eq
  rw [eq]
  have h := full_upper X v u hu
  have hp : (u:ℝ)≠0 := by exact_mod_cast hu.ne'
  have e : (3*((3:ℝ)/2)^v-2)/((3:ℝ)^v*(u:ℝ))-6/((3:ℝ)^v*(u:ℝ)) =
      (3/(2:ℝ)^v-8/(3:ℝ)^v)/(u:ℝ) := by rw [div_pow]; field_simp; ring
  linarith only [h,e]

theorem small_driver (X v u s z : ℕ) (hu : 0<u) (hv : v=3 ∨ v=4) (hs : s<v)
    (hz : 3*z+1=2^s*u) : R X v u≤(19/20:ℝ)/(4*(z:ℝ)+1) := by
  by_cases ha : 0<R X v u
  · have upper := residual_upper X v u hu ha
    have hp : (0:ℝ)<u := by exact_mod_cast hu
    have hpos : (0:ℝ)<4*(z:ℝ)+1 := by positivity
    apply upper.trans
    apply (div_le_div_iff₀ hp hpos).mpr
    rcases hv with rfl | rfl
    · have hlim := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) (show s≤2 by omega))
      change 2^s*u≤4*u at hlim
      have hh : (3:ℝ)*z+1≤4*u := by exact_mod_cast (hz.trans_le hlim)
      norm_num; linarith
    · have hlim := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) (show s≤3 by omega))
      change 2^s*u≤8*u at hlim
      have hh : (3:ℝ)*z+1≤8*u := by exact_mod_cast (hz.trans_le hlim)
      norm_num; linarith
  · exact (le_of_not_gt ha).trans (by positivity)

theorem image_upper (X v u s z : ℕ) (hu : 0<u) (hs : s<v)
    (hz : 3*z+1=2^s*u) : R X v u≤8/(4*((4*z+1:ℕ):ℝ)+1) := by
  by_cases ha : 0<R X v u
  · have ub := residual_upper X v u hu ha
    have hu' : (0:ℝ)<u := by exact_mod_cast hu
    have h₁ : (3/(2:ℝ)^v-8/(3:ℝ)^v)/(u:ℝ)≤3/((2:ℝ)^v*u) := by
      rw [←div_div]
      apply div_le_div_of_nonneg_right _ hu'.le
      exact sub_le_self _ (by positivity)
    have h₂ := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) (show s+1≤v by omega))
    rw [pow_succ',Nat.mul_assoc,←hz] at h₂
    have hreal : 2*(3*(z:ℝ)+1) ≤ (2:ℝ)^v*u := by exact_mod_cast h₂
    apply (ub.trans h₁).trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast; linarith
  · exact (le_of_not_gt ha).trans (by positivity)

private theorem four_terms (X k u : ℕ) (hu : 0<u) (hx : 2^(k+5)*u≤X) :
    (260/27:ℝ)/((2:ℝ)^(k+5)*(u:ℝ)) ≤ W X (k+3) u := by
  have hx' : 32*(2^k*u)≤X := calc
    _ = 2^(k+5)*u := by rw [pow_add]; ring
    _ ≤ _ := hx
  have term (j K : ℕ) (e : den (k+3) u j=K*(2^k*u)) (hK : K≤32) :
      piece X (k+3) u j=1/((K:ℝ)*((2:ℝ)^k*(u:ℝ))) := by
    have hle : den (k+3) u j≤X := e ▸ ((Nat.mul_le_mul_right _ hK).trans hx')
    unfold piece
    rw [if_pos hle,e]
    push_cast; rfl
  have t0 := term k 27 (by unfold den; rw [show k+3-k=3 by omega]; ring) (by decide)
  have t1 := term (k+1) 18 (by unfold den; rw [show k+3-(k+1)=2 by omega]; rw [pow_add]; ring) (by decide)
  have t2 := term (k+2) 12 (by unfold den; rw [show k+3-(k+2)=1 by omega]; rw [pow_add]; ring) (by decide)
  have t3 := term (k+3) 8 (by unfold den; rw [show k+3-(k+3)=0 by omega]; rw [pow_add]; ring) (by decide)
  have hn : 0≤∑ j∈Finset.range k,piece X (k+3) u j :=
    Finset.sum_nonneg fun j _ => nonneg_piece .. 
  unfold W
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,t0,t1,t2,t3]
  have hpos : (u:ℝ)≠0 := by exact_mod_cast hu.ne'
  have eq : (260/27:ℝ)/((2:ℝ)^(k+5)*(u:ℝ)) =
    1/(27*((2:ℝ)^k*u))+1/(18*((2:ℝ)^k*u))+1/(12*((2:ℝ)^k*u))+1/(8*((2:ℝ)^k*u)) := by
    rw [pow_add]; field_simp; ring
  linarith only [hn,eq]

theorem paired (X v u : ℕ) (hu : 0<u) (hv : 5≤v) :
    R X v u≤R X (v-2) u := by
  by_cases ha : 0<R X v u
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hv
    have vk : v=k+5 := by omega
    have hfour := four_terms X k u hu (vk ▸ minimum_visible X v u ha)
    rw [←vk,show k+3=v-2 by omega] at hfour
    have hp : (u:ℝ)≠0 := by exact_mod_cast hu.ne'
    have hcap := base_upper X (v-2) u
    have deq : 6/((3:ℝ)^(v-2)*(u:ℝ))=54/((3:ℝ)^v*(u:ℝ)) := by
      rw [vk,show k+5-2=k+3 by omega,show k+5=(k+3)+2 by omega,
        pow_add 3 (k+3) 2]
      field_simp; ring
    rw [deq] at hcap
    have pp : (48*27:ℝ)*2^v ≤ 179*3^v := by
      have nat : 48*27*2^v≤179*3^v := by
        rw [vk,pow_add,pow_add]
        have c : 48*27*2^5≤179*3^5 := by decide
        have h := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) k) c
        nlinarith only [h]
      exact_mod_cast nat
    have bound : (3/(2:ℝ)^v-8/(3:ℝ)^v)/(u:ℝ) ≤
        (260/27:ℝ)/((2:ℝ)^v*u)-54/((3:ℝ)^v*u) := by
      field_simp
      nlinarith only [pp, show (0:ℝ)≤2^v by positivity]
    have hi := residual_upper X v u hu ha
    change _ ≤ W X (v-2) u-B X (v-2) u
    linarith only [hi,bound,hfour,hcap]
  · exact (le_of_not_gt ha).trans (nonnegR ..)

end CollatzSignedCap


/- Signed arithmetic of the gap-nine driver and its predecessor. -/
namespace CollatzSignedDriver

open CollatzBirthArithmetic

def V (m : ℕ) := (4*m+1).factorization 3
def unit (m : ℕ) := (4*m+1)/3^(V m)

theorem decompose (m : ℕ) : 4*m+1 = 3^(V m)*unit m :=
  (Nat.ordProj_mul_ordCompl_eq_self (4*m+1) 3).symm

theorem unit_odd (m : ℕ) : Odd (unit m) := by
  have h : Odd (4*m+1) := ⟨2*m, by omega⟩
  rw [decompose m, Nat.odd_mul] at h
  exact h.2

theorem unit_mod_three (m : ℕ) : ¬3 ∣ unit m :=
  Nat.not_dvd_ordCompl Nat.prime_three (by omega)

def shift (m : ℕ) : ℕ :=
  let t := V m-2
  if (2^t*unit m)%3 = 1 then t else t+1

def driver (m : ℕ) : ℕ := (2^(shift m)*unit m)/3

theorem shift_bounds (m : ℕ) (h : 3 ≤ V m) :
    1 ≤ shift m ∧ (shift m+1 = V m ∨ shift m+2 = V m) := by
  dsimp only [shift]
  split <;> omega

theorem driver_eq (m : ℕ) : 3*driver m+1 = 2^(shift m)*unit m := by
  let t := V m-2
  have hmod : (2^t*unit m)%3 ≠ 0 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with he|hu
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow he)
    · exact unit_mod_three m hu
  have hs : (2^(shift m)*unit m)%3 = 1 := by
    change (2^(if (2^t*unit m)%3 = 1 then t else t+1)*unit m)%3 = 1
    split
    · assumption
    · rw [pow_succ, show 2^t*2*unit m = 2*(2^t*unit m) by ring]
      omega
  unfold driver
  omega

theorem driver_odd (m : ℕ) (hm : 3 ≤ V m) : Odd (driver m) := by
  obtain ⟨hs,_⟩ := shift_bounds m hm
  have h := driver_eq m
  rw [show shift m = (shift m-1)+1 by omega, pow_succ,
    show 2^(shift m-1)*2*unit m = 2*(2^(shift m-1)*unit m) by ring] at h
  rw [Nat.odd_iff]
  omega

theorem even_label {α : Type*} {b : ℕ → α} (hb : Invariant b) (n : ℕ) :
    b (2*n) = b n := by
  have h : Even (2*n) := ⟨n, by omega⟩
  simpa [C, CollatzConjecture.collatzStep, h] using (hb (2*n)).symm

private theorem odd_label {α : Type*} {b : ℕ → α} (hb : Invariant b) (n : ℕ) :
    b (2*n+1) = b (3*n+2) := by
  have h : ¬ Even (2*n+1) := by simp
  have he : C (2*n+1) = 2*(3*n+2) := by
    simp [C, CollatzConjecture.collatzStep, h]
    omega
  rw [← hb (2*n+1), he, even_label hb]

private theorem odd_run {α : Type*} {b : ℕ → α} (hb : Invariant b) (s u : ℕ)
    (hu : 0 < u) : b (2^s*u-1) = b (3^s*u-1) := by
  induction s generalizing u with
  | zero => simp
  | succ s ih =>
    have hp : 0 < 2^s*u := by positivity
    have he : 2^(s+1)*u-1 = 2*(2^s*u-1)+1 := by
      rw [pow_succ,show 2^s*2*u = 2*(2^s*u) by ring]
      omega
    have hc : 3*(2^s*u-1)+2 = 2^s*(3*u)-1 := by
      rw [show 2^s*(3*u) = 3*(2^s*u) by ring]
      omega
    have ht : 3^(s+1)*u = 3^s*(3*u) := by rw [pow_succ]; ring
    rw [he, odd_label hb, hc, ht]
    exact ih _ (by omega)

private theorem F_label {α : Type*} {b : ℕ → α} (hb : Invariant b) {n : ℕ}
    (h : Odd n) : b (4*n+1) = b n := by
  rw [show 4*n+1 = 2*(2*n)+1 by omega, odd_label hb,
    show 3*(2*n)+2 = 2*(3*n+1) by omega, even_label hb]
  obtain ⟨k,hk⟩ := h
  have he : n=2*k+1 := by omega
  rw [he, odd_label hb, show 3*(2*k+1)+1 = 2*(3*k+2) by omega, even_label hb]

private theorem unaligned {α : Type*} {b : ℕ → α} (hb : Invariant b) {a : ℕ}
    (ha : a%4 = 3) : b (a-1) = b (3*a-1) := by
  let k := a/4
  have hk : a = 4*k+3 := by dsimp [k]; omega
  have he : b (a-1) = b (2*a-1) := by
    rw [hk, show 4*k+3-1 = 4*k+2 by omega, ← even_label hb (4*k+2),
      show 2*(4*k+2) = 8*k+4 by omega, show 2*(4*k+3)-1 = 8*k+5 by omega]
    exact edge_eight_add_four hb k
  have ho : b (2*a-1) = b (3*a-1) := by
    rw [show 2*a-1 = 2*(a-1)+1 by omega, odd_label hb]
    congr 1; omega
  exact he.trans ho

theorem driver_labels {α : Type*} {b : ℕ → α} (hb : Invariant b) (m : ℕ)
    (hm : 3 ≤ V m) :
    b (9*driver m+2) = b m ∧ b (9*(4*driver m+1)+2) = b (9*m+2) := by
  let s := shift m
  let u := unit m
  let z := driver m
  let v := V m
  have hd : 3*z+1 = 2^s*u := driver_eq m
  have hp : 0 < u := (unit_odd m).pos
  have hstart : 9*z+2 = 2^s*(3*u)-1 := by
    rw [show 2^s*(3*u)=3*(2^s*u) by ring, ← hd]
    omega
  have hnext : 9*(4*z+1)+2 = 2^(s+2)*(3*u)-1 := by
    rw [pow_add, show (2:ℕ)^2=4 by decide,
      show 2^s*4*(3*u) = 12*(2^s*u) by ring, ← hd]
    omega
  have hfirst : b (9*z+2) = b (3^(s+1)*u-1) := by
    rw [hstart, odd_run hb s (3*u) (by omega), pow_succ, mul_assoc]
  have hsecond : b (9*(4*z+1)+2) = b (3^(s+3)*u-1) := by
    have he : 3^(s+3)*u = 3^(s+2)*(3*u) := by
      rw [show s+3=(s+2)+1 by omega, pow_succ, mul_assoc]
    rw [hnext, odd_run hb (s+2) (3*u) (by omega), he]
  have hx : 3^v*u=4*m+1 := (decompose m).symm
  have hy : 3^(v+2)*u = 4*(9*m+2)+1 := by
    rw [pow_add, show (3:ℕ)^2=9 by decide, show 3^v*9*u = 9*(3^v*u) by ring, hx]
    omega
  change b (9*z+2) = b m ∧ b (9*(4*z+1)+2) = b (9*m+2)
  rw [hfirst, hsecond]
  have hx' : b (3^v*u-1) = b m := by
    rw [hx, show 4*m+1-1=2*(2*m) by omega, even_label hb, even_label hb]
  have hy' : b (3^(v+2)*u-1) = b (9*m+2) := by
    rw [hy, show 4*(9*m+2)+1-1=2*(2*(9*m+2)) by omega, even_label hb, even_label hb]
  obtain ⟨_,hs⟩ := shift_bounds m hm
  change s+1=v ∨ s+2=v at hs
  rcases hs with hs|hs
  · rw [hs, show s+3=v+2 by omega]
    exact ⟨hx',hy'⟩
  · have hm₁ : 3*(3^(s+1)*u) = 3^v*u := by rw [← hs,pow_succ]; ring
    have hm₂ : 3*(3^(s+3)*u) = 3^(v+2)*u := by
      rw [show v+2=(s+3)+1 by omega,pow_succ]
      ring
    rw [hx] at hm₁
    rw [hy] at hm₂
    have hh₁ : (3^(s+1)*u)%4 = 3 := by omega
    have hh₂ : (3^(s+3)*u)%4 = 3 := by omega
    constructor
    · rw [unaligned hb hh₁, hm₁, ← hx]
      exact hx'
    · rw [unaligned hb hh₂, hm₂, ← hy]
      exact hy'

/-- Every gap-nine disagreement at ternary valuation at least three has a witness
at one of two explicit positive odd arguments. This holds for even original roots as well. -/
theorem high_disagreement_transport {α : Type*} {b : ℕ → α} (hb : Invariant b) {m : ℕ}
    (hm : 3 ≤ V m) (h : b m ≠ b (9*m+2)) :
    Odd (driver m) ∧
      (b (driver m) ≠ b (9*driver m+2) ∨ b (4*driver m+1) ≠ b (9*(4*driver m+1)+2)) := by
  have ho := driver_odd m hm
  refine ⟨ho, ?_⟩
  obtain ⟨h₁,h₂⟩ := driver_labels hb m hm
  by_contra! hno
  exact h (h₁.symm.trans (hno.1.symm.trans ((F_label hb ho).symm.trans (hno.2.trans h₂))))

theorem driver_inj {m n : ℕ} (hm : 3 ≤ V m) (hn : 3 ≤ V n)
    (h : driver m = driver n) : m=n := by
  have he : 2^(shift m)*unit m = 2^(shift n)*unit n := by
    rw [← driver_eq m, ← driver_eq n, h]
  have fact (s u : ℕ) (hu : Odd u) : (2^s*u).factorization 2 = s := by
    have hno : ¬2∣u := by
      rw [Nat.odd_iff] at hu
      omega
    rw [Nat.factorization_mul (by positivity) hu.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hno, add_zero]
  have hs : shift m = shift n := by
    simpa only [fact _ _ (unit_odd m), fact _ _ (unit_odd n)] using
      congrArg (fun x : ℕ => x.factorization 2) he
  have hu : unit m = unit n := by
    rw [hs] at he
    exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  have hVm := (shift_bounds m hm).2
  have hVn := (shift_bounds n hn).2
  have hvm : V m = V n := by
    by_contra hv
    have hcases : V m+1=V n ∨ V n+1=V m := by omega
    have hm' := decompose m
    have hn' := decompose n
    rcases hcases with hlt|hlt
    · rw [← hlt, pow_succ, ← hu, show 3^(V m)*3*unit m = 3*(3^(V m)*unit m) by ring, ← hm'] at hn'
      omega
    · rw [← hlt, pow_succ, hu, show 3^(V n)*3*unit n = 3*(3^(V n)*unit n) by ring, ← hn'] at hm'
      omega
  have hm' := decompose m
  rw [hvm, hu, ← decompose n] at hm'
  omega

/-- The convergence indicator regarded as a real number. -/
def value (b : ℕ → Bool) (x : ℕ) : ℝ := if b x then 1 else 0

/-- The signed difference between the two gap-nine labels. -/
noncomputable def delta (b : ℕ → Bool) (m : ℕ) : ℝ := value b m-value b (9*m+2)

/-- The arithmetic transfer preserves the signed difference with opposite driver signs. -/
theorem signed_transfer {b : ℕ → Bool} (hb : Invariant b) (m : ℕ) (hm : 3≤V m) :
    delta b m = delta b (4*driver m+1)-delta b (driver m) := by
  obtain ⟨hl,hr⟩ := driver_labels hb m hm
  have he := F_label hb (driver_odd m hm)
  unfold delta value
  rw [← hl,← hr,he]
  ring

/-- The previous root in the affine sequence $m\mapsto9m+2$. -/
def previous (m : ℕ) : ℕ := (m-2)/9

theorem previous_eq (m : ℕ) (h : 2≤V m) : m=9*previous m+2 := by
  have hd := decompose m
  have hdiv : 9∣4*m+1 := by
    rw [hd]
    exact dvd_mul_of_dvd_left (show 9∣3^(V m) by exact pow_dvd_pow 3 h) _
  unfold previous
  omega

theorem previous_smaller (m : ℕ) (h : 2≤V m) : previous m < m := by
  have := previous_eq m h
  omega

theorem previous_inj {m n : ℕ} (hm : 2≤V m) (hn : 2≤V n)
    (h : previous m=previous n) : m=n := by
  rw [previous_eq m hm,previous_eq n hn,h]

theorem affine_coordinate (m : ℕ) : 4*(9*m+2)+1 = 9*(4*m+1) := by omega

theorem affine_V (m : ℕ) : V (9*m+2)=V m+2 := by
  unfold V
  rw [affine_coordinate,Nat.factorization_mul (by decide : (9:ℕ)≠0) (by omega),Finsupp.add_apply,
    show (9:ℕ).factorization 3=2 by
      rw [show (9:ℕ)=3^2 by decide, Nat.factorization_pow_self Nat.prime_three]]
  omega

theorem affine_unit (m : ℕ) : unit (9*m+2)=unit m := by
  have h₁ := decompose (9*m+2)
  have h₂ := decompose m
  rw [affine_coordinate,affine_V,pow_add,show (3:ℕ)^2=9 by decide,h₂] at h₁
  have hh : 3^(V m)*9*unit m=3^(V m)*9*unit (9*m+2) := by
    rw [← h₁]
    ring
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) hh).symm

theorem affine_shift (m : ℕ) (h : 2≤V m) : shift (9*m+2)=shift m+2 := by
  dsimp only [shift]
  rw [affine_V,affine_unit,show V m+2-2=(V m-2)+2 by omega]
  have he : (2^(V m-2+2)*unit m)%3 = (2^(V m-2)*unit m)%3 := by
    rw [pow_add,show (2:ℕ)^2=4 by decide,show 2^(V m-2)*4*unit m = 4*(2^(V m-2)*unit m) by ring]
    omega
  rw [he]
  split <;> omega

theorem affine_driver (m : ℕ) (h : 2≤V m) : driver (9*m+2)=4*driver m+1 := by
  have h₁ := driver_eq (9*m+2)
  have h₂ := driver_eq m
  rw [affine_shift m h,affine_unit,pow_add,show (2:ℕ)^2=4 by decide,
    show 2^(shift m)*4*unit m=4*(2^(shift m)*unit m) by ring, ← h₂] at h₁
  omega

/-- The preimage at valuation two less supplies the positive driver image. -/
theorem previous_couples (m : ℕ) (hm : 5≤V m) :
    3≤V (previous m) ∧ V (previous m)=V m-2 ∧ unit (previous m)=unit m ∧
      4*driver (previous m)+1=driver m := by
  have hp := previous_eq m (by omega)
  have hv := affine_V (previous m)
  have hu := affine_unit (previous m)
  rw [← hp] at hv hu
  have h := affine_driver (previous m) (by omega)
  rw [← hp] at h
  exact ⟨by omega,by omega,hu.symm,h.symm⟩

end CollatzSignedDriver



/- Reindex the signed disagreement on a finite original prefix. -/
namespace CollatzSignedReindex

open CollatzBirthArithmetic CollatzSignedDriver
open scoped Classical

/-- The finite root range contains every contribution from the original prefix. -/
def rootLimit (X : ℕ) : ℕ := X^2+1

/-- The original index plus one of a root and a ternary divisor. -/
def index (m s : ℕ) : ℕ := 2^s*(3^(V m-s)*unit m)

/-- Root weight in the original prefix, retaining the exact index cutoff. -/
noncomputable def W (X m : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (V m+1), if index m s≤X then 1/(index m s:ℝ) else 0

private theorem unit_pos (m : ℕ) : 0<unit m := (unit_odd m).pos
private theorem quotient_odd (m s : ℕ) : Odd (3^(V m-s)*unit m) :=
  (show Odd (3:ℕ) by decide).pow.mul (unit_odd m)

private theorem index_pos (m s : ℕ) : 0 < index m s := by unfold index; have := unit_pos m; positivity

private theorem root_coordinate (m s : ℕ) (hs : s≤V m) :
    4*m+1=3^s*(3^(V m-s)*unit m) := by
  rw [← mul_assoc,← pow_add,show s+(V m-s)=V m by omega]
  exact decompose m

/-- Any ternary coordinate visible in a prefix has a bounded arithmetic root. -/
theorem root_bounded {X m s : ℕ} (hs : s≤V m) (h : index m s≤X) : m<rootLimit X := by
  let u := 3^(V m-s)*unit m
  have hu : 0<u := (quotient_odd m s).pos
  have h₁ : (3:ℕ)^s ≤ (2^s)^2 := by
    rw [← pow_mul, Nat.mul_comm s 2,pow_mul]
    exact Nat.pow_le_pow_left (by decide : (3:ℕ)≤2^2) _
  have h₂ : u ≤ u^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hu
  have hx : 4*m+1 ≤ X^2 := calc
    _ = 3^s*u := root_coordinate m s hs
    _ ≤ (2^s)^2*u^2 := Nat.mul_le_mul h₁ h₂
    _ = (index m s)^2 := by unfold index; change (2^s)^2*u^2=(2^s*u)^2; ring
    _ ≤ _ := Nat.pow_le_pow_left h _
  unfold rootLimit
  omega

private theorem index_exponent (m s : ℕ) : (index m s).factorization 2=s := by
  let u := 3^(V m-s)*unit m
  have hu : Odd u := quotient_odd m s
  have hnd : ¬2∣u := by rw [Nat.odd_iff] at hu; omega
  change (2^s*u).factorization 2=s
  rw [Nat.factorization_mul (by positivity) hu.pos.ne',Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]

private theorem index_injective {m s m' s' : ℕ} (hs : s≤V m) (hs' : s'≤V m')
    (he : index m s=index m' s') : m=m' ∧ s=s' := by
  have hh : s=s' := by simpa only [index_exponent] using congrArg (fun x : ℕ => x.factorization 2) he
  subst s'
  have hq : 3^(V m-s)*unit m=3^(V m'-s)*unit m' := by
    change 2^s*(3^(V m-s)*unit m)=2^s*(3^(V m'-s)*unit m') at he
    exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  have h := root_coordinate m s hs
  rw [hq,← root_coordinate m' s hs'] at h
  exact ⟨by omega,rfl⟩

private theorem transport_values {α : Type*} {b : ℕ→α} (hb : Invariant b) (m s : ℕ) (hs : s≤V m) :
    let n := index m s-1
    n+1=index m s ∧ b n=b m ∧ b (2*n+1)=b (9*m+2) := by
  have h := even_edge_of_gap_nine hb s (3^(V m-s)*unit m) m (quotient_odd m s) (root_coordinate m s hs)
  simpa only [index,Nat.mul_assoc] using h

/-- Signed difference between exterior and interior labels at an original index. -/
noncomputable def originalDelta (b : ℕ→Bool) (n : ℕ) : ℝ := value b n-value b (2*n+1)

/-- Signed harmonic prefix in the original index. -/
noncomputable def originalPrefix (b : ℕ→Bool) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range X, originalDelta b n/(n+1)

/-- A finite signed prefix reindexes exactly by gap-nine roots and the divisor cutoff. -/
theorem finite_reindex {b : ℕ→Bool} (hb : Invariant b) (X : ℕ) :
    originalPrefix b X = ∑ m ∈ Finset.range (rootLimit X), W X m*delta b m := by
  let F := (Finset.range X).filter (fun n => b n≠b (2*n+1))
  let A (m : ℕ) := (Finset.range (V m+1)).filter (fun s => index m s≤X ∧ b m≠b (9*m+2))
  let I := (Finset.range (rootLimit X)).sigma A
  let g (p : Σ _ : ℕ, ℕ) := index p.1 p.2-1
  have hF : originalPrefix b X = ∑ n ∈ F, originalDelta b n/(n+1) := by
    unfold originalPrefix
    dsimp [F]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : b n=b (2*n+1) <;> simp [h, originalDelta, value]
  have himg : I.image g=F := by
    ext n
    constructor
    · intro hn
      obtain ⟨⟨m,s⟩,hp,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨_,hs⟩ := Finset.mem_sigma.mp hp
      change s∈(Finset.range (V m+1)).filter (fun s => index m s≤X ∧ b m≠b (9*m+2)) at hs
      obtain ⟨hV,hX,hd⟩ := Finset.mem_filter.mp (show s∈(Finset.range _).filter _ from hs)
      have hVs : s≤V m := by have := Finset.mem_range.mp hV; omega
      obtain ⟨hx,h₁,h₂⟩ := transport_values hb m s hVs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by dsimp [g]; omega),?_⟩
      dsimp [g]
      rwa [h₁,h₂]
    · intro hn
      obtain ⟨hx,hd⟩ := Finset.mem_filter.mp (show n∈(Finset.range _).filter _ from hn)
      obtain ⟨s,u,m,_,hn,hm,h₁,h₂⟩ := gap_nine_of_even_edge hb n hd
      have hs : s≤V m := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp ⟨u,hm⟩
      have hq : u=3^(V m-s)*unit m := by
        exact Nat.eq_of_mul_eq_mul_left (by positivity) (hm.symm.trans (root_coordinate m s hs))
      have he : n+1=index m s := by rw [hn,hq,index]
      have hX : index m s≤X := by have := Finset.mem_range.mp hx; omega
      refine Finset.mem_image.mpr ⟨⟨m,s⟩,?_ ,?_⟩
      · apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_range.mpr (root_bounded hs hX),?_⟩
        change s∈(Finset.range (V m+1)).filter (fun s => index m s≤X ∧ b m≠b (9*m+2))
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hX,by rwa [h₁,h₂] at hd⟩
      · dsimp [g]; omega
  have hinj : Set.InjOn g (↑I:Set (Σ _ : ℕ,ℕ)) := by
    intro p hp q hq he
    obtain ⟨m,s⟩ := p
    obtain ⟨m',s'⟩ := q
    have hm := (Finset.mem_sigma.mp hp).2
    have hm' := (Finset.mem_sigma.mp hq).2
    change s∈(Finset.range (V m+1)).filter _ at hm
    change s'∈(Finset.range (V m'+1)).filter _ at hm'
    have hs := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have hs' := Finset.mem_range.mp (Finset.mem_filter.mp hm').1
    have hpos := index_pos m s
    have hpos' := index_pos m' s'
    change index m s-1=index m' s'-1 at he
    obtain ⟨hm,hs₀⟩ := index_injective (by omega) (by omega) (by omega : index m s=index m' s')
    subst m'
    subst s'
    rfl
  rw [hF,← himg,Finset.sum_image hinj]
  calc
    _ = ∑ p ∈ I, delta b p.1/(index p.1 p.2:ℝ) := by
      apply Finset.sum_congr rfl
      rintro ⟨m,s⟩ hp
      have hm := (Finset.mem_sigma.mp hp).2
      change s∈(Finset.range (V m+1)).filter _ at hm
      have hs := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      obtain ⟨hindex,h₁,h₂⟩ := transport_values hb m s (by omega)
      have he : (g ⟨m,s⟩:ℝ)+1=(index m s:ℝ) := by exact_mod_cast hindex
      change originalDelta b (g ⟨m,s⟩)/((g ⟨m,s⟩:ℝ)+1) = _
      rw [he]
      unfold originalDelta delta value
      dsimp [g]
      rw [h₁,h₂]
    _ = _ := by
      dsimp [I]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro m _
      unfold W
      rw [Finset.sum_mul]
      dsimp [A]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h₁ : index m s≤X <;> by_cases h₂ : b m=b (9*m+2) <;>
        simp [h₁,h₂,delta,value,div_eq_mul_inv]
      ring

end CollatzSignedReindex



/- Absorb the negative drivers in the finite signed disagreement prefix. -/
namespace CollatzSignedAssemble

open CollatzBirthArithmetic CollatzSignedDriver
open scoped Classical

/-- The arithmetic roots available in the cutoff. -/
def roots (X : ℕ) : Finset ℕ := Finset.range (X^2+1)

noncomputable def base (X m : ℕ) : ℝ := CollatzSignedCap.B X (V m) (unit m)
noncomputable def residual (X m : ℕ) : ℝ := CollatzSignedCap.R X (V m) (unit m)
noncomputable def active (X : ℕ) : Finset ℕ := (roots X).filter (fun m => 0<residual X m)
def positiveImage (m : ℕ) : ℕ := 4*driver m+1

noncomputable def incoming (X : ℕ) (f : ℕ→ℕ) (y : ℕ) : ℝ :=
  ∑ m ∈ active X, if f m=y then residual X m else 0

/-- The effective finite-prefix coefficient after the signed driver transfer. -/
noncomputable def coefficient (X y : ℕ) : ℝ :=
  if y∈roots X then base X y+incoming X positiveImage y-incoming X driver y else 0

private theorem unit_pos (m : ℕ) : 0<unit m := (unit_odd m).pos
private theorem base_nonneg (X m : ℕ) : 0≤base X m := CollatzSignedCap.nonnegB ..
theorem residual_nonneg (X m : ℕ) : 0≤residual X m := CollatzSignedCap.nonnegR ..

private theorem coordinate_real (m : ℕ) : (4*(m:ℝ)+1)=(3:ℝ)^(V m)*(unit m:ℝ) := by exact_mod_cast decompose m

private theorem base_lower (X m : ℕ) (hm : 4*m+1≤X) : 1/(4*(m:ℝ)+1)≤base X m := by
  rw [coordinate_real]
  exact CollatzSignedCap.baseline X (V m) (unit m) (unit_pos m) (by rwa [← decompose m])

private theorem base_upper (X m : ℕ) : base X m≤6/(4*(m:ℝ)+1) := by
  rw [coordinate_real]
  exact CollatzSignedCap.base_upper ..

theorem active_V {X m : ℕ} (hm : m∈active X) : 3≤V m := by
  have hr := (Finset.mem_filter.mp (show m∈(roots X).filter _ from hm)).2
  by_contra! h
  have hz := CollatzSignedCap.zero_low X (V m) (unit m) (unit_pos m) (by omega)
  exact (not_lt_of_ge hz.le) hr

private theorem driver_visible {X m : ℕ} (hm : m∈active X) : 4*driver m+1≤X := by
  have hs := (shift_bounds m (active_V hm)).2
  exact CollatzSignedCap.driver_visible X (V m) (unit m) (shift m) (driver m) (unit_pos m)
    (by omega) (driver_eq m) ((Finset.mem_filter.mp (show m∈(roots X).filter _ from hm)).2)

theorem driver_to_roots {X m : ℕ} (hm : m∈active X) : driver m∈roots X := by
  have h := driver_visible hm
  have hx : X≤X^2 := by
    by_cases hz : X=0
    · simp [hz]
    · rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  apply Finset.mem_range.mpr
  omega

theorem positive_to_roots {X m : ℕ} (hm : m∈active X) : positiveImage m∈roots X := by
  have h := driver_visible hm
  have hx : X≤X^2 := by
    by_cases hz : X=0
    · simp [hz]
    · rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  apply Finset.mem_range.mpr
  unfold positiveImage
  omega

private theorem driver_injective {X : ℕ} : Set.InjOn driver (↑(active X):Set ℕ) := by
  intro m hm n hn h
  exact driver_inj (active_V (show m∈active X from hm)) (active_V (show n∈active X from hn)) h

private theorem positive_injective {X : ℕ} : Set.InjOn positiveImage (↑(active X):Set ℕ) := by
  intro m hm n hn h
  apply driver_injective hm hn
  unfold positiveImage at h
  omega

private theorem incoming_nonneg (X : ℕ) (f : ℕ→ℕ) (y : ℕ) : 0 ≤ incoming X f y := by
  unfold incoming
  apply Finset.sum_nonneg
  intro m _
  split
  · exact residual_nonneg X m
  · exact le_rfl

private theorem incoming_unique {X m : ℕ} {f : ℕ→ℕ} (hi : Set.InjOn f (↑(active X):Set ℕ))
    (hm : m∈active X) : incoming X f (f m)=residual X m := by
  unfold incoming
  have hs : ∑ n ∈ active X, (if f n=f m then residual X n else 0) =
      (if f m=f m then residual X m else 0) := by
    apply Finset.sum_eq_single m
    · intro n hn hnm
      exact if_neg (fun h => hnm (hi hn hm h))
    · exact fun h => (h hm).elim
  simpa using hs

private theorem incoming_zero {X y : ℕ} {f : ℕ→ℕ}
    (h : ¬∃ m∈active X, f m=y) : incoming X f y=0 := by
  unfold incoming
  apply Finset.sum_eq_zero
  intro m hm
  exact if_neg (fun he => h ⟨m,hm,he⟩)

private theorem positive_upper (X y : ℕ) : incoming X positiveImage y≤8/(4*(y:ℝ)+1) := by
  by_cases h : ∃ m∈active X, positiveImage m=y
  · obtain ⟨m,hm,rfl⟩ := h
    rw [incoming_unique positive_injective hm]
    have hs := (shift_bounds m (active_V hm)).2
    exact CollatzSignedCap.image_upper X (V m) (unit m) (shift m) (driver m) (unit_pos m)
      (by omega) (driver_eq m)
  · rw [incoming_zero h]
    positivity

private theorem negative_control (X y : ℕ) :
    incoming X driver y ≤ incoming X positiveImage y ∨
    (4*y+1≤X ∧ incoming X driver y≤(19/20)/(4*(y:ℝ)+1)) := by
  by_cases h : ∃ m∈active X, driver m=y
  · obtain ⟨m,hm,rfl⟩ := h
    rw [incoming_unique driver_injective hm]
    by_cases hv : 5≤V m
    · obtain ⟨_,hV,hu,hcouple⟩ := previous_couples m hv
      have hp : residual X m≤residual X (previous m) := by
        unfold residual
        rw [hV,hu]
        exact CollatzSignedCap.paired X (V m) (unit m) (unit_pos m) hv
      have hact : previous m∈active X := by
        obtain ⟨hr,hmr⟩ := Finset.mem_filter.mp (show m∈(roots X).filter _ from hm)
        have ht := Finset.mem_range.mp (show m∈Finset.range (X^2+1) from hr)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((previous_smaller m (by omega)).trans ht),hmr.trans_le hp⟩
      have he : positiveImage (previous m)=driver m := hcouple
      rw [← he,incoming_unique positive_injective hact]
      exact Or.inl hp
    · have hsmall : V m=3 ∨ V m=4 := by have := active_V hm; omega
      have hs := (shift_bounds m (active_V hm)).2
      exact Or.inr ⟨driver_visible hm,CollatzSignedCap.small_driver X (V m) (unit m) (shift m)
        (driver m) (unit_pos m) hsmall (by omega) (driver_eq m)⟩
  · rw [incoming_zero h]
    exact Or.inl (incoming_nonneg ..)

/-- Every effective prefix coefficient is nonnegative. -/
theorem coefficient_nonneg (X y : ℕ) : 0≤coefficient X y := by
  unfold coefficient
  split
  · rcases negative_control X y with h|⟨hx,h⟩
    · linarith only [base_nonneg X y,h]
    · have hb := base_lower X y hx
      have hp : (0:ℝ)<1/(4*(y:ℝ)+1) := by positivity
      have he : (19/20:ℝ)/(4*(y:ℝ)+1) = (19/20)*(1/(4*(y:ℝ)+1)) := by ring
      rw [he] at h
      linarith only [hb,h,hp,incoming_nonneg X positiveImage y]
  · exact le_rfl

/-- A fixed maximum coefficient is available over the whole cutoff. -/
theorem coefficient_upper (X y : ℕ) : coefficient X y≤14/(4*(y:ℝ)+1) := by
  unfold coefficient
  split
  · have hb := base_upper X y
    have hp := positive_upper X y
    have hn := incoming_nonneg X driver y
    have he : (6:ℝ)/(4*(y:ℝ)+1)+8/(4*(y:ℝ)+1)=14/(4*(y:ℝ)+1) := by ring
    linarith only [hb,hp,hn,he]
  · positivity

/-- A fixed positive fraction of the ordinary reciprocal survives in the interior. -/
theorem coefficient_lower (X y : ℕ) (hx : 4*y+1≤X) : (1/20:ℝ)/(4*(y:ℝ)+1)≤coefficient X y := by
  have ht : y∈roots X := by
    have h : X≤X^2 := by
      by_cases hz : X=0
      · simp [hz]
      · rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
    apply Finset.mem_range.mpr
    omega
  unfold coefficient
  rw [if_pos ht]
  have hb := base_lower X y hx
  have hp := incoming_nonneg X positiveImage y
  have hd : (0:ℝ)<1/(4*(y:ℝ)+1) := by positivity
  have he (r : ℝ) : r/(4*(y:ℝ)+1)=r*(1/(4*(y:ℝ)+1)) := by rw [mul_one_div]
  rw [he]
  rcases negative_control X y with h|⟨_,h⟩
  · linarith only [hb,hd,h]
  · rw [he] at h
    linarith only [hb,hp,h]

theorem coefficient_support (X y : ℕ) (h : y∉roots X) : coefficient X y=0 := by simp [coefficient,h]

end CollatzSignedAssemble



/- Absorb the negative drivers in the finite signed disagreement prefix. -/
namespace CollatzSignedAssemble

open CollatzBirthArithmetic CollatzSignedDriver CollatzSignedReindex
open scoped Classical

private theorem W_eq (X m : ℕ) : W X m=base X m+residual X m := by
  have h : W X m=CollatzSignedCap.W X (V m) (unit m) := by
    unfold W CollatzSignedCap.W
    apply Finset.sum_congr rfl
    intro s _
    have he : index m s = CollatzSignedCap.den (V m) (unit m) s := by
      simp only [index,CollatzSignedCap.den,Nat.mul_assoc]
    simp only [CollatzSignedCap.piece,he]
  rw [h]
  exact CollatzSignedCap.splitW ..

private theorem push_sum (X : ℕ) (f : ℕ→ℕ) (g : ℕ→ℝ) (hf : ∀ m∈active X, f m∈roots X) :
    ∑ y ∈ roots X, incoming X f y*g y = ∑ m ∈ active X,residual X m*g (f m) := by
  calc
    _ = ∑ y ∈ roots X, ∑ m ∈ active X, if f m=y then residual X m*g y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      unfold incoming
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      split <;> simp_all
    _ = ∑ m ∈ active X, ∑ y ∈ roots X, if f m=y then residual X m*g y else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_ite_eq,if_pos (hf m hm)]

/-- The signed finite prefix equals the effective-coefficient sum exactly. -/
theorem prefix_identity {b : ℕ→Bool} (hb : Invariant b) (X : ℕ) :
    originalPrefix b X = ∑ m ∈ roots X, coefficient X m*delta b m := by
  rw [finite_reindex hb]
  have hW : ∑ m ∈ roots X, W X m*delta b m =
      (∑ m ∈ roots X,base X m*delta b m)+(∑ m ∈ active X,residual X m*delta b m) := by
    simp only [W_eq,add_mul,Finset.sum_add_distrib]
    congr 1
    unfold active
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : 0<residual X m
    · simp [h]
    · have hz : residual X m=0 := (le_of_not_gt h).antisymm (residual_nonneg X m)
      simp [hz]
  have hR : ∑ m ∈ active X,residual X m*delta b m =
      (∑ m ∈ active X,residual X m*delta b (positiveImage m))-
      (∑ m ∈ active X,residual X m*delta b (driver m)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [signed_transfer hb m (active_V hm),mul_sub]
    rfl
  change (∑ m ∈ roots X,W X m*delta b m) = _
  rw [hW,hR,← push_sum X positiveImage (delta b) (fun _ hm => positive_to_roots hm),
    ← push_sum X driver (delta b) (fun _ hm => driver_to_roots hm)]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [coefficient,if_pos hm]
  ring

/-- The effective signed sum remains uniformly bounded with the real original cutoff. -/
theorem signed_bound {b : ℕ→Bool} (hb : Invariant b) (X : ℕ) :
    |∑ m ∈ roots X, coefficient X m*delta b m|≤2 := by
  rw [← prefix_identity hb X]
  exact CollatzSignedPrefixBalance.even_edge_bound (value b)
    (fun m => by unfold value; split <;> norm_num)
    (fun m => by unfold value; split <;> norm_num)
    (fun m => by unfold value; rw [CollatzSignedDriver.even_label hb]) X

private theorem value_toNat (b : ℕ→Bool) (x : ℕ) : value b x=((b x).toNat:ℝ) := by
  cases h : b x <;> simp [value,h]

/-- The two directed ordinary harmonic series converge together. -/
theorem orientations_iff (b : ℕ→Bool) (hb : Invariant b) :
    Summable (fun m : CollatzSignedPrefixBalance.down b => (1:ℝ)/(m.1+1)) ↔
    Summable (fun m : CollatzSignedPrefixBalance.up b => (1:ℝ)/(m.1+1)) := by
  apply CollatzSignedPrefixBalance.orientations_iff _ _ coefficient roots 2
    coefficient_nonneg coefficient_upper coefficient_lower coefficient_support
  intro X
  rw [← CollatzSignedPrefixBalance.signed_to_parts]
  simpa only [delta,value_toNat] using signed_bound hb X

end CollatzSignedAssemble



/- All directed gap-nine losses of a shortcut-invariant Boolean label
have bounded finite harmonic mass if and only if the positive odd losses do.
The 35 affine paths are checked in the forward direction. The finite-path
witnesses and unsigned comparison templates are due to the collaborating
arithmetic branch. -/
namespace CollatzDirectedTransport
private abbrev Aff := ℕ × ℕ
private def ev (a : Aff) (q : ℕ) := a.1*q+a.2
private def double (a b : Aff) : Prop := 2*a.1=b.1 ∧ 2*a.2=b.2
private def odd (a b : Aff) : Prop := 3*a.1=2*b.1 ∧ 3*a.2+1=2*b.2
private def nine (allow : List Aff) (a b : Aff) : Prop :=
  a ∈ allow ∧ 9*a.1=b.1 ∧ 9*a.2+2=b.2
private def edge (allow : List Aff) (a b : Aff) : Prop :=
  double a b ∨ double b a ∨ odd a b ∨ odd b a ∨ nine allow a b
private instance (allow : List Aff) (a b : Aff) : Decidable (edge allow a b) := by
  unfold edge double odd nine
  infer_instance

private def check (allow : List Aff) (s a : Aff) : List Aff → Bool
  | [] => a == (3*s.1,3*s.2)
  | b::tl => decide (edge allow a b) && check allow s b tl

private theorem double_value (a b : Aff) (q : ℕ) (h : double a b) : 2*ev a q=ev b q := by
  obtain ⟨h1,h2⟩ := h
  unfold ev
  rw [Nat.mul_add,←Nat.mul_assoc,h1,h2]

private theorem odd_value (a b : Aff) (q : ℕ) (h : odd a b) : 3*ev a q+1=2*ev b q := by
  obtain ⟨h1,h2⟩ := h
  unfold ev
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,h1]
  omega

private theorem sound {P : ℕ → Prop} (he : ∀ n, P (2*n) ↔ P n)
    (ho : ∀ n, P (2*n+1) ↔ P (3*n+2)) (s : Aff) (q : ℕ) (allow : List Aff)
    (tr : ∀ v ∈ allow, P (ev v q) → P (9*ev v q+2))
    (a : Aff) (p : List Aff) (hp : check allow s a p=true) :
    P (ev a q) → P (3*ev s q) := by
  induction p generalizing a with
  | nil =>
    have e : a = (3*s.1,3*s.2) := by simpa [check] using hp
    rw [e]
    have eq : ev (3*s.1,3*s.2) q=3*ev s q := by unfold ev; dsimp; ring
    rw [eq]; exact id
  | cons b tl ih =>
    obtain ⟨hab,hpath⟩ := Bool.and_eq_true_iff.mp hp
    have hab' : edge allow a b := of_decide_eq_true hab
    apply (ih b hpath).comp
    have od {v w : ℕ} (h : 3*v+1=2*w) : P v ↔ P w := by
      have hv : v=2*(v/2)+1 := by omega
      have hw : w=3*(v/2)+2 := by omega
      simpa only [←hv,←hw] using ho (v/2)
    rcases hab' with d | d | o | o | ⟨ha,hb,hc⟩
    · rw [←double_value _ _ q d]; exact (he _).mpr
    · rw [←double_value _ _ q d]; exact (he _).mp
    · exact (od (odd_value _ _ q o)).mp
    · exact (od (odd_value _ _ q o)).mpr
    · have e : ev b q=9*ev a q+2 := by
        unfold ev; rw [Nat.mul_add,←Nat.mul_assoc,hb,←hc]; ring
      rw [e]; exact tr a ha

private abbrev Entry := Aff × Aff
private def stencil : Finset Entry := {
  ((12,1),(12,1)),
  ((12,1),(256,25)),
  ((12,5),(12,5)),
  ((12,5),(64,27)),
  ((24,21),(24,21)),
  ((24,21),(216,191)),
  ((24,21),(1152,1019)),
  ((48,9),(48,9)),
  ((144,33),(144,33)),
  ((144,33),(1024,235)),
  ((144,81),(1024,577)),
  ((144,129),(2048,1837)),
  ((12,11),(12,11)),
  ((12,11),(64,59)),
  ((24,3),(24,3)),
  ((24,19),(24,19)),
  ((48,15),(72,23)),
  ((48,15),(384,123)),
  ((48,31),(72,47)),
  ((48,31),(384,251)),
  ((144,87),(144,87)),
  ((144,87),(1024,619)),
  ((144,135),(144,135)),
  ((144,135),(4096,3843)),
  ((144,135),(32768,30745)),
  ((144,7),(512,25)),
  ((144,103),(128,91)),
  ((864,39),(4096,185)),
  ((864,327),(2048,775)),
  ((864,615),(864,615)),
  ((864,615),(65536,46657)),
  ((864,199),(1024,235)),
  ((864,487),(4096,2307)),
  ((864,487),(32768,18457)),
  ((10368,775),(131072,9793)),
  ((10368,4231),(18432,7521)),
  ((10368,4231),(131072,53483)),
  ((10368,7687),(262144,194349)),
  ((10368,2503),(262144,63277)),
  ((10368,5959),(131072,75329)),
  ((10368,9415),(18432,16737)),
  ((10368,9415),(131072,119019)),
  ((10368,1639),(18432,2913)),
  ((10368,1639),(131072,20715)),
  ((10368,5095),(262144,128813)),
  ((10368,8551),(131072,108097)),
  ((10368,3367),(131072,42561)),
  ((10368,6823),(18432,12129)),
  ((10368,6823),(131072,86251)),
  ((10368,10279),(262144,259885))}

private structure Row where
  start : Aff
  allow : List Aff
  path : List Aff
deriving DecidableEq

private def valid (r : Row) : Bool := check r.allow r.start r.start r.path &&
  r.allow.all (fun a => decide ((r.start,a) ∈ stencil))
private def row0 : Row := ⟨(12,1), [(12,1), (256,25)], [
  (108,11), (216,22), (432,44), (288,29), (192,19),
  (384,38), (256,25), (2304,227), (3456,341), (5184,512),
  (2592,256), (1296,128), (648,64), (324,32), (162,16),
  (81,8), (54,5), (36,3)
]⟩

private def row1 : Row := ⟨(12,5), [(12,5), (64,27)], [
  (108,47), (72,31), (144,62), (96,41), (64,27),
  (576,245), (864,368), (432,184), (216,92), (108,46),
  (54,23), (36,15)
]⟩

private def row2 : Row := ⟨(24,21), [(24,21), (216,191), (1152,1019)], [
  (216,191), (1944,1721), (1296,1147), (2592,2294), (1728,1529),
  (1152,1019), (10368,9173), (15552,13760), (7776,6880), (3888,3440),
  (1944,1720), (972,860), (486,430), (243,215), (162,143),
  (108,95), (72,63)
]⟩

private def row3 : Row := ⟨(48,9), [(48,9)], [
  (432,83), (648,125), (972,188), (486,94), (243,47),
  (162,31), (324,62), (216,41), (144,27)
]⟩

private def row4 : Row := ⟨(144,33), [(144,33), (1024,235)], [
  (1296,299), (864,199), (1728,398), (1152,265), (2304,530),
  (1536,353), (1024,235), (9216,2117), (13824,3176), (6912,1588),
  (3456,794), (1728,397), (2592,596), (1296,298), (648,149),
  (432,99)
]⟩

private def row5 : Row := ⟨(144,81), [(1024,577)], [
  (216,122), (432,244), (864,488), (576,325), (1152,650),
  (768,433), (1536,866), (1024,577), (9216,5195), (13824,7793),
  (20736,11690), (10368,5845), (15552,8768), (7776,4384), (3888,2192),
  (1944,1096), (972,548), (648,365), (432,243)
]⟩

private def row6 : Row := ⟨(144,129), [(2048,1837)], [
  (216,194), (432,388), (864,776), (576,517), (1152,1034),
  (768,689), (1536,1378), (3072,2756), (2048,1837), (18432,16535),
  (27648,24803), (41472,37205), (62208,55808), (31104,27904), (15552,13952),
  (7776,6976), (3888,3488), (1944,1744), (972,872), (648,581),
  (432,387)
]⟩

private def row7 : Row := ⟨(12,11), [(12,11), (64,59)], [
  (108,101), (72,67), (144,134), (96,89), (64,59),
  (576,533), (864,800), (432,400), (216,200), (108,100),
  (54,50), (36,33)
]⟩

private def row8 : Row := ⟨(24,3), [(24,3)], [
  (216,29), (324,44), (162,22), (81,11), (54,7),
  (108,14), (72,9)
]⟩

private def row9 : Row := ⟨(24,19), [(24,19)], [
  (216,173), (324,260), (162,130), (81,65), (54,43),
  (108,86), (72,57)
]⟩

private def row10 : Row := ⟨(48,15), [(72,23), (384,123)], [
  (72,23), (648,209), (432,139), (864,278), (576,185),
  (384,123), (3456,1109), (5184,1664), (2592,832), (1296,416),
  (648,208), (324,104), (162,52), (81,26), (54,17),
  (108,34), (216,68), (144,45)
]⟩

private def row11 : Row := ⟨(48,31), [(72,47), (384,251)], [
  (72,47), (648,425), (432,283), (864,566), (576,377),
  (384,251), (3456,2261), (5184,3392), (2592,1696), (1296,848),
  (648,424), (324,212), (162,106), (81,53), (54,35),
  (108,70), (216,140), (144,93)
]⟩

private def row12 : Row := ⟨(144,87), [(144,87), (1024,619)], [
  (1296,785), (864,523), (1728,1046), (1152,697), (2304,1394),
  (1536,929), (1024,619), (9216,5573), (13824,8360), (6912,4180),
  (3456,2090), (1728,1045), (2592,1568), (1296,784), (648,392),
  (432,261)
]⟩

private def row13 : Row := ⟨(144,135), [(144,135), (4096,3843), (32768,30745)], [
  (1296,1217), (864,811), (1728,1622), (1152,1081), (2304,2162),
  (4608,4324), (9216,8648), (6144,5765), (4096,3843), (36864,34589),
  (24576,23059), (49152,46118), (32768,30745), (294912,276707), (442368,415061),
  (663552,622592), (331776,311296), (165888,155648), (82944,77824), (41472,38912),
  (20736,19456), (10368,9728), (5184,4864), (2592,2432), (1296,1216),
  (648,608), (432,405)
]⟩

private def row14 : Row := ⟨(144,7), [(512,25)], [
  (216,11), (432,22), (864,44), (576,29), (384,19),
  (768,38), (512,25), (4608,227), (6912,341), (10368,512),
  (5184,256), (2592,128), (1296,64), (648,32), (432,21)
]⟩

private def row15 : Row := ⟨(144,103), [(128,91)], [
  (288,206), (192,137), (128,91), (1152,821), (1728,1232),
  (864,616), (432,308), (216,154), (108,77), (162,116),
  (324,232), (648,464), (432,309)
]⟩

private def row16 : Row := ⟨(288,183), [], [
  (432,275), (648,413), (972,620), (486,310), (243,155),
  (162,103), (324,206), (648,412), (1296,824), (864,549)
]⟩

private def row17 : Row := ⟨(288,55), [], [
  (432,83), (648,125), (972,188), (486,94), (243,47),
  (162,31), (324,62), (648,124), (1296,248), (864,165)
]⟩

private def row18 : Row := ⟨(864,39), [(4096,185)], [
  (1296,59), (2592,118), (5184,236), (3456,157), (6912,314),
  (4608,209), (3072,139), (6144,278), (4096,185), (36864,1667),
  (55296,2501), (82944,3752), (41472,1876), (20736,938), (10368,469),
  (15552,704), (7776,352), (3888,176), (2592,117)
]⟩

private def row19 : Row := ⟨(864,327), [(2048,775)], [
  (1296,491), (2592,982), (5184,1964), (3456,1309), (6912,2618),
  (4608,1745), (3072,1163), (2048,775), (18432,6977), (27648,10466),
  (13824,5233), (20736,7850), (10368,3925), (15552,5888), (7776,2944),
  (3888,1472), (2592,981)
]⟩

private def row20 : Row := ⟨(864,615), [(864,615), (65536,46657)], [
  (7776,5537), (5184,3691), (10368,7382), (6912,4921), (13824,9842),
  (27648,19684), (55296,39368), (36864,26245), (73728,52490), (49152,34993),
  (98304,69986), (65536,46657), (589824,419915), (884736,629873), (1327104,944810),
  (663552,472405), (995328,708608), (497664,354304), (248832,177152), (124416,88576),
  (62208,44288), (31104,22144), (15552,11072), (7776,5536), (3888,2768),
  (2592,1845)
]⟩

private def row21 : Row := ⟨(864,199), [(1024,235)], [
  (1728,398), (1152,265), (2304,530), (1536,353), (1024,235),
  (9216,2117), (13824,3176), (6912,1588), (3456,794), (1728,397),
  (2592,596), (1296,298), (648,149), (972,224), (1944,448),
  (3888,896), (2592,597)
]⟩

private def row22 : Row := ⟨(864,487), [(4096,2307), (32768,18457)], [
  (1728,974), (1152,649), (2304,1298), (4608,2596), (9216,5192),
  (6144,3461), (4096,2307), (36864,20765), (24576,13843), (49152,27686),
  (32768,18457), (294912,166115), (442368,249173), (663552,373760), (331776,186880),
  (165888,93440), (82944,46720), (41472,23360), (20736,11680), (10368,5840),
  (5184,2920), (2592,1460), (1296,730), (648,365), (972,548),
  (1944,1096), (3888,2192), (2592,1461)
]⟩

private def row23 : Row := ⟨(10368,775), [(131072,9793)], [
  (20736,1550), (13824,1033), (27648,2066), (55296,4132), (110592,8264),
  (73728,5509), (147456,11018), (98304,7345), (196608,14690), (131072,9793),
  (1179648,88139), (1769472,132209), (2654208,198314), (1327104,99157), (1990656,148736),
  (995328,74368), (497664,37184), (248832,18592), (124416,9296), (62208,4648),
  (31104,2324), (15552,1162), (7776,581), (11664,872), (23328,1744),
  (46656,3488), (31104,2325)
]⟩

private def row24 : Row := ⟨(10368,4231), [(18432,7521), (131072,53483)], [
  (20736,8462), (13824,5641), (27648,11282), (18432,7521), (165888,67691),
  (110592,45127), (221184,90254), (147456,60169), (294912,120338), (196608,80225),
  (131072,53483), (1179648,481349), (1769472,722024), (884736,361012), (442368,180506),
  (221184,90253), (331776,135380), (165888,67690), (82944,33845), (124416,50768),
  (62208,25384), (31104,12692), (15552,6346), (7776,3173), (11664,4760),
  (23328,9520), (46656,19040), (31104,12693)
]⟩

private def row25 : Row := ⟨(10368,7687), [(262144,194349)], [
  (20736,15374), (13824,10249), (27648,20498), (55296,40996), (110592,81992),
  (73728,54661), (147456,109322), (98304,72881), (196608,145762), (393216,291524),
  (262144,194349), (2359296,1749143), (3538944,2623715), (5308416,3935573), (7962624,5903360),
  (3981312,2951680), (1990656,1475840), (995328,737920), (497664,368960), (248832,184480),
  (124416,92240), (62208,46120), (31104,23060), (15552,11530), (7776,5765),
  (11664,8648), (23328,17296), (46656,34592), (31104,23061)
]⟩

private def row26 : Row := ⟨(10368,2503), [(262144,63277)], [
  (20736,5006), (13824,3337), (27648,6674), (55296,13348), (110592,26696),
  (73728,17797), (147456,35594), (98304,23729), (196608,47458), (393216,94916),
  (262144,63277), (2359296,569495), (3538944,854243), (5308416,1281365), (7962624,1922048),
  (3981312,961024), (1990656,480512), (995328,240256), (497664,120128), (248832,60064),
  (124416,30032), (62208,15016), (31104,7508), (15552,3754), (7776,1877),
  (11664,2816), (23328,5632), (46656,11264), (31104,7509)
]⟩

private def row27 : Row := ⟨(10368,5959), [(131072,75329)], [
  (20736,11918), (13824,7945), (27648,15890), (55296,31780), (110592,63560),
  (73728,42373), (147456,84746), (98304,56497), (196608,112994), (131072,75329),
  (1179648,677963), (1769472,1016945), (2654208,1525418), (1327104,762709), (1990656,1144064),
  (995328,572032), (497664,286016), (248832,143008), (124416,71504), (62208,35752),
  (31104,17876), (15552,8938), (7776,4469), (11664,6704), (23328,13408),
  (46656,26816), (31104,17877)
]⟩

private def row28 : Row := ⟨(10368,9415), [(18432,16737), (131072,119019)], [
  (20736,18830), (13824,12553), (27648,25106), (18432,16737), (165888,150635),
  (110592,100423), (221184,200846), (147456,133897), (294912,267794), (196608,178529),
  (131072,119019), (1179648,1071173), (1769472,1606760), (884736,803380), (442368,401690),
  (221184,200845), (331776,301268), (165888,150634), (82944,75317), (124416,112976),
  (62208,56488), (31104,28244), (15552,14122), (7776,7061), (11664,10592),
  (23328,21184), (46656,42368), (31104,28245)
]⟩

private def row29 : Row := ⟨(10368,1639), [(18432,2913), (131072,20715)], [
  (20736,3278), (13824,2185), (27648,4370), (18432,2913), (165888,26219),
  (110592,17479), (221184,34958), (147456,23305), (294912,46610), (196608,31073),
  (131072,20715), (1179648,186437), (1769472,279656), (884736,139828), (442368,69914),
  (221184,34957), (331776,52436), (165888,26218), (82944,13109), (124416,19664),
  (62208,9832), (31104,4916), (15552,2458), (7776,1229), (11664,1844),
  (23328,3688), (46656,7376), (31104,4917)
]⟩

private def row30 : Row := ⟨(10368,5095), [(262144,128813)], [
  (20736,10190), (13824,6793), (27648,13586), (55296,27172), (110592,54344),
  (73728,36229), (147456,72458), (98304,48305), (196608,96610), (393216,193220),
  (262144,128813), (2359296,1159319), (3538944,1738979), (5308416,2608469), (7962624,3912704),
  (3981312,1956352), (1990656,978176), (995328,489088), (497664,244544), (248832,122272),
  (124416,61136), (62208,30568), (31104,15284), (15552,7642), (7776,3821),
  (11664,5732), (23328,11464), (46656,22928), (31104,15285)
]⟩

private def row31 : Row := ⟨(10368,8551), [(131072,108097)], [
  (20736,17102), (13824,11401), (27648,22802), (55296,45604), (110592,91208),
  (73728,60805), (147456,121610), (98304,81073), (196608,162146), (131072,108097),
  (1179648,972875), (1769472,1459313), (2654208,2188970), (1327104,1094485), (1990656,1641728),
  (995328,820864), (497664,410432), (248832,205216), (124416,102608), (62208,51304),
  (31104,25652), (15552,12826), (7776,6413), (11664,9620), (23328,19240),
  (46656,38480), (31104,25653)
]⟩

private def row32 : Row := ⟨(10368,3367), [(131072,42561)], [
  (20736,6734), (13824,4489), (27648,8978), (55296,17956), (110592,35912),
  (73728,23941), (147456,47882), (98304,31921), (196608,63842), (131072,42561),
  (1179648,383051), (1769472,574577), (2654208,861866), (1327104,430933), (1990656,646400),
  (995328,323200), (497664,161600), (248832,80800), (124416,40400), (62208,20200),
  (31104,10100), (15552,5050), (7776,2525), (11664,3788), (23328,7576),
  (46656,15152), (31104,10101)
]⟩

private def row33 : Row := ⟨(10368,6823), [(18432,12129), (131072,86251)], [
  (20736,13646), (13824,9097), (27648,18194), (18432,12129), (165888,109163),
  (110592,72775), (221184,145550), (147456,97033), (294912,194066), (196608,129377),
  (131072,86251), (1179648,776261), (1769472,1164392), (884736,582196), (442368,291098),
  (221184,145549), (331776,218324), (165888,109162), (82944,54581), (124416,81872),
  (62208,40936), (31104,20468), (15552,10234), (7776,5117), (11664,7676),
  (23328,15352), (46656,30704), (31104,20469)
]⟩

private def row34 : Row := ⟨(10368,10279), [(262144,259885)], [
  (20736,20558), (13824,13705), (27648,27410), (55296,54820), (110592,109640),
  (73728,73093), (147456,146186), (98304,97457), (196608,194914), (393216,389828),
  (262144,259885), (2359296,2338967), (3538944,3508451), (5308416,5262677), (7962624,7894016),
  (3981312,3947008), (1990656,1973504), (995328,986752), (497664,493376), (248832,246688),
  (124416,123344), (62208,61672), (31104,30836), (15552,15418), (7776,7709),
  (11664,11564), (23328,23128), (46656,46256), (31104,30837)
]⟩

private def rows : List Row := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem all_valid : rows.all valid=true := by decide

private theorem covering (n : ℕ) (hn : n%2=1) : ∃ r∈rows, n%r.start.1=r.start.2 := by
  by_cases h0 : n%12=1
  · exact ⟨row0,by decide,h0⟩
  by_cases h1 : n%12=5
  · exact ⟨row1,by decide,h1⟩
  by_cases h2 : n%24=21
  · exact ⟨row2,by decide,h2⟩
  by_cases h3 : n%48=9
  · exact ⟨row3,by decide,h3⟩
  by_cases h4 : n%144=33
  · exact ⟨row4,by decide,h4⟩
  by_cases h5 : n%144=81
  · exact ⟨row5,by decide,h5⟩
  by_cases h6 : n%144=129
  · exact ⟨row6,by decide,h6⟩
  by_cases h7 : n%12=11
  · exact ⟨row7,by decide,h7⟩
  by_cases h8 : n%24=3
  · exact ⟨row8,by decide,h8⟩
  by_cases h9 : n%24=19
  · exact ⟨row9,by decide,h9⟩
  by_cases h10 : n%48=15
  · exact ⟨row10,by decide,h10⟩
  by_cases h11 : n%48=31
  · exact ⟨row11,by decide,h11⟩
  by_cases h12 : n%144=87
  · exact ⟨row12,by decide,h12⟩
  by_cases h13 : n%144=135
  · exact ⟨row13,by decide,h13⟩
  by_cases h14 : n%144=7
  · exact ⟨row14,by decide,h14⟩
  by_cases h15 : n%144=103
  · exact ⟨row15,by decide,h15⟩
  by_cases h16 : n%288=183
  · exact ⟨row16,by decide,h16⟩
  by_cases h17 : n%288=55
  · exact ⟨row17,by decide,h17⟩
  by_cases h18 : n%864=39
  · exact ⟨row18,by decide,h18⟩
  by_cases h19 : n%864=327
  · exact ⟨row19,by decide,h19⟩
  by_cases h20 : n%864=615
  · exact ⟨row20,by decide,h20⟩
  by_cases h21 : n%864=199
  · exact ⟨row21,by decide,h21⟩
  by_cases h22 : n%864=487
  · exact ⟨row22,by decide,h22⟩
  by_cases h23 : n%10368=775
  · exact ⟨row23,by decide,h23⟩
  by_cases h24 : n%10368=4231
  · exact ⟨row24,by decide,h24⟩
  by_cases h25 : n%10368=7687
  · exact ⟨row25,by decide,h25⟩
  by_cases h26 : n%10368=2503
  · exact ⟨row26,by decide,h26⟩
  by_cases h27 : n%10368=5959
  · exact ⟨row27,by decide,h27⟩
  by_cases h28 : n%10368=9415
  · exact ⟨row28,by decide,h28⟩
  by_cases h29 : n%10368=1639
  · exact ⟨row29,by decide,h29⟩
  by_cases h30 : n%10368=5095
  · exact ⟨row30,by decide,h30⟩
  by_cases h31 : n%10368=8551
  · exact ⟨row31,by decide,h31⟩
  by_cases h32 : n%10368=3367
  · exact ⟨row32,by decide,h32⟩
  by_cases h33 : n%10368=6823
  · exact ⟨row33,by decide,h33⟩
  have h_12 : n%12=3 ∨ n%12=7 ∨ n%12=9 := by
    clear * - hn h0 h1 h7
    have cert : n%12%2=n%2 := Nat.mod_mod_of_dvd n (by decide)
    have hbound : n%12/2 < 6 := by omega
    generalize hd : n%12/2 = dig at hbound
    interval_cases dig <;> omega
  have h_24 : n%24=7 ∨ n%24=9 ∨ n%24=15 := by
    clear * - h_12 h2 h8 h9
    have cert : n%24%12=n%12 := Nat.mod_mod_of_dvd n (by decide)
    have hbound : n%24/12 < 2 := by omega
    generalize hd : n%24/12 = dig at hbound
    interval_cases dig <;> omega
  have h_48 : n%48=7 ∨ n%48=33 ∨ n%48=39 := by
    clear * - h_24 h3 h10 h11
    have cert : n%48%24=n%24 := Nat.mod_mod_of_dvd n (by decide)
    have hbound : n%48/24 < 2 := by omega
    generalize hd : n%48/24 = dig at hbound
    interval_cases dig <;> omega
  have h_144 : n%144=39 ∨ n%144=55 := by
    clear * - h_48 h4 h5 h6 h12 h13 h14 h15
    have cert : n%144%48=n%48 := Nat.mod_mod_of_dvd n (by decide)
    have hbound : n%144/48 < 3 := by omega
    generalize hd : n%144/48 = dig at hbound
    interval_cases dig <;> omega
  have h_288 : n%288=39 ∨ n%288=199 := by
    clear * - h_144 h16 h17
    have cert : n%288%144=n%144 := Nat.mod_mod_of_dvd n (by decide)
    have hbound : n%288/144 < 2 := by omega
    generalize hd : n%288/144 = dig at hbound
    interval_cases dig <;> omega
  have h_864 : n%864=775 := by
    clear * - h_288 h18 h19 h20 h21 h22
    have cert : n%864%288=n%288 := Nat.mod_mod_of_dvd n (by decide)
    have hbound : n%864/288 < 3 := by omega
    generalize hd : n%864/288 = dig at hbound
    interval_cases dig <;> omega
  have h_10368 : n%10368=10279 := by
    clear * - h_864 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33
    have cert : n%10368%864=n%864 := Nat.mod_mod_of_dvd n (by decide)
    have hbound : n%10368/864 < 12 := by omega
    generalize hd : n%10368/864 = dig at hbound
    interval_cases dig <;> omega
  exact ⟨row34,by decide,h_10368⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem properties : ∀ e∈stencil, 0<e.1.1 ∧ e.1.2<e.1.1 ∧ 0<e.2.1 ∧
    0<e.2.2 ∧ e.2.1%2=0 ∧ e.2.2%2=1 ∧ e.2.1≤228*e.1.1 ∧ e.2.2≤228*e.1.2 := by decide

abbrev Loss (b : ℕ→Bool) (x y : ℕ) := b x=true ∧ b y=false

private theorem witness (b : ℕ→Bool) (he : ∀n,b (2*n)=b n) (ho : ∀n,b (2*n+1)=b (3*n+2))
    (n : ℕ) (hn : n%2=1) (diff : Loss b n (3*n)) :
    ∃ e∈stencil, ∃ q, ev e.1 q=n ∧ Loss b (ev e.2 q) (9*ev e.2 q+2) := by
  obtain ⟨r,hr,hmod⟩ := covering n hn
  let q := n/r.start.1
  have h := (List.all_eq_true.mp all_valid) r hr
  simp only [valid,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at h
  have eq : ev r.start q=n := by unfold ev; rw [←hmod,Nat.add_comm]; exact Nat.mod_add_div n _
  by_contra! hno
  have route := sound (P:=fun i => b i=true) (fun u => by rw [he]) (fun u => by rw [ho])
      r.start q r.allow (fun z hz hv => by
        cases hh : b (9*ev z q+2) with
        | true => rfl
        | false => exact ((hno (r.start,z) (h.2 _ hz) q eq) ⟨hv,hh⟩).elim)
      r.start r.path h.1
  rw [eq] at route
  have := route diff.1
  simp [diff.2] at this

noncomputable def d (b : ℕ→Bool) (x y : ℕ) : ℝ := if Loss b x y then 1 else 0
noncomputable def t3 (b : ℕ→Bool) (n : ℕ) := d b n (3*n)/(n:ℝ)
noncomputable def t9 (b : ℕ→Bool) (n : ℕ) := d b n (9*n+2)/(n:ℝ)
noncomputable def oddTotal (v : ℕ→ℝ) (X : ℕ) :=
  ∑ n ∈ (Finset.range X).filter (fun n => n%2=1), v n
noncomputable def total (v : ℕ→ℝ) (X : ℕ) := ∑ n ∈ Finset.range X, v n

theorem dn (b : ℕ→Bool) (x y : ℕ) : 0≤d b x y := by unfold d; split <;> norm_num
theorem t3n (b : ℕ→Bool) (x : ℕ) : 0≤t3 b x := div_nonneg (dn ..) (Nat.cast_nonneg _)
theorem t9n (b : ℕ→Bool) (x : ℕ) : 0≤t9 b x := div_nonneg (dn ..) (Nat.cast_nonneg _)

theorem push {S V : Finset ℕ} {f : ℕ→ℕ} (w : ℕ→ℝ) (hn : ∀ i, 0≤w i)
    (hinj : Set.InjOn f (↑S : Set ℕ)) (hf : ∀x∈S,f x∈V) :
    ∑ x∈S,w (f x) ≤ ∑ y∈V,w y := by
  rw [←Finset.sum_image hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hf _ hx
  · exact fun y _ _ => hn y

private def val (e : Entry) (n : ℕ) := ev e.2 (n/e.1.1)
private noncomputable def term (b : ℕ→Bool) (e : Entry) (n : ℕ) : ℝ :=
  if n%e.1.1=e.1.2 then t9 b (val e n) else 0
private theorem term_nonneg (b : ℕ→Bool) (e : Entry) (n : ℕ) : 0≤term b e n := by
  unfold term; split
  · exact t9n .. 
  · exact le_rfl

private theorem val_bounds {e : Entry} (hm : e∈stencil) (n : ℕ) (h : n%e.1.1=e.1.2) :
    0<val e n ∧ val e n%2=1 ∧ val e n≤228*n := by
  obtain ⟨_,_,_,hp,h0,h1,hA,hB⟩ := properties e hm
  let q := n/e.1.1
  have eq : ev e.1 q=n := by unfold ev; dsimp [q]; have := Nat.mod_add_div n e.1.1; omega
  change 0<ev e.2 q ∧ ev e.2 q%2=1 ∧ ev e.2 q≤228*n
  refine ⟨by unfold ev; omega,by simp [ev,Nat.add_mod,Nat.mul_mod,h0,h1],?_⟩
  rw [←eq]; unfold ev; rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right q hA) hB

private theorem pointwise (b : ℕ→Bool) (he : ∀n,b (2*n)=b n) (ho : ∀n,b (2*n+1)=b (3*n+2))
    (n : ℕ) (hn : n%2=1) : t3 b n ≤ 228*∑ e∈stencil,term b e n := by
  by_cases hd : ¬Loss b n (3*n)
  · simp only [t3,d,if_neg hd,zero_div]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => term_nonneg b e n)
  obtain ⟨e,hm,q,eq,hf⟩ := witness b he ho n hn (Classical.not_not.mp hd)
  obtain ⟨hp,hr,_,_,_,_,_,_⟩ := properties e hm
  have hmod : n%e.1.1=e.1.2 := by rw [←eq]; simp [ev,Nat.add_mod,Nat.mod_eq_of_lt hr]
  have hdiv : n/e.1.1=q := by rw [←eq]; simp [ev,Nat.mul_comm e.1.1 q,Nat.add_comm, Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hr]
  have hval : val e n=ev e.2 q := by simp [val,hdiv]
  obtain ⟨hpos,_,hle⟩ := val_bounds hm n hmod
  have hx : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hy : (0:ℝ)<val e n := by exact_mod_cast hpos
  have hb : (val e n : ℝ) ≤ 228*(n:ℝ) := by exact_mod_cast hle
  have single : term b e n ≤ ∑ z∈stencil,term b z n := Finset.single_le_sum (fun z _ => term_nonneg b z n) hm
  apply le_trans _ (mul_le_mul_of_nonneg_left single (by norm_num : (0:ℝ)≤228))
  have hd' : Loss b (val e n) (9*val e n+2) := hval ▸ hf
  simp only [t3,term,if_pos hmod,t9,d,if_pos (Classical.not_not.mp hd),if_pos hd']
  rw [←mul_div_assoc,le_div_iff₀ hy,one_div,inv_mul_eq_div,div_le_iff₀ hx]
  linarith

private theorem entry_sum (b : ℕ→Bool) (e : Entry) (hm : e∈stencil) (X : ℕ) :
    (∑ n∈(Finset.range X).filter (fun n => n%2=1), term b e n) ≤ oddTotal (t9 b) (228*X+1) := by
  unfold term oddTotal
  rw [← Finset.sum_filter]
  apply push _ (t9n b)
  · intro x hx y hy hv
    have hmx := (Finset.mem_filter.mp (show x∈(_ : Finset ℕ).filter _ from hx)).2
    have hmy := (Finset.mem_filter.mp (show y∈(_ : Finset ℕ).filter _ from hy)).2
    have ha := (properties e hm).2.2.1
    change ev e.2 (x/e.1.1)=ev e.2 (y/e.1.1) at hv
    unfold ev at hv
    have hq : x/e.1.1=y/e.1.1 := Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel hv)
    have hxv := Nat.mod_add_div x e.1.1
    rw [hmx,hq,←hmy,Nat.mod_add_div] at hxv
    exact hxv.symm
  · intro n hn
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp hn
    have hX := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    obtain ⟨_,hp,hb⟩ := val_bounds hm n hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem odd_tripling_bound (b : ℕ→Bool) (he : ∀n,b (2*n)=b n) (ho : ∀n,b (2*n+1)=b (3*n+2)) (X : ℕ) :
    oddTotal (t3 b) X ≤ 11400*oddTotal (t9 b) (228*X+1) := by
  change (∑ n∈(Finset.range X).filter (fun n => n%2=1), t3 b n) ≤ _
  apply le_trans (Finset.sum_le_sum (fun n hn => pointwise b he ho n (Finset.mem_filter.mp hn).2))
  rw [←Finset.mul_sum,Finset.sum_comm]
  have hh := Finset.sum_le_sum (fun e he => entry_sum b e he X)
  have card : stencil.card=50 := by decide
  simp only [Finset.sum_const,nsmul_eq_mul,card,Nat.cast_ofNat] at hh
  linarith

end CollatzDirectedTransport


/- The discrepancy of m and 9m+2 has finite reciprocal mass precisely
when its restriction to positive odd m does. The proof uses a three-quarter
contraction on the multiples of four at each finite cutoff. -/
namespace CollatzDirectedHarmonic
open CollatzDirectedTransport

private theorem triangle (b : ℕ→Bool) (x y z : ℕ) :
    d b x z≤d b x y+d b y z := by cases H : b x <;> cases H₁ : b y <;> cases H₂ : b z <;> norm_num [d,Loss,H,H₁,H₂]

private theorem three_double (b : ℕ→Bool) (he : ∀u,b (2*u)=b u) (u : ℕ) :
    t3 b (2*u)=(1/2)*t3 b u := by
  unfold t3 d Loss
  rw [show 3*(2*u)=2*(3*u) by ring,he,he]
  push_cast
  ring

private theorem nine_double (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (u : ℕ) (hu : u%2=1) :
    t9 b (2*u)=(1/2)*t3 b u := by
  have hh : b (3*u)=b (9*u+1) := by
    have e : 3*u=2*((3*u)/2)+1 := by omega
    have et : 9*u+1=2*(3*((3*u)/2)+2) := by omega
    exact e ▸ (by rw [et,he,ho])
  unfold t3 t9 d Loss
  rw [show 9*(2*u)+2=2*(9*u+1) by ring,he,he,hh]
  push_cast
  ring

private theorem nine_four (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (u : ℕ) :
    t9 b (4*u)≤(1/4)*t3 b u+(3/4)*t9 b (3*u) := by
  have h₁ : b (4*u)=b u := by rw [show 4*u=2*(2*u) by ring,he,he]
  have h₂ : b (9*(4*u)+2)=b (9*(3*u)+2) := by
    rw [show 9*(4*u)+2=2*(2*(9*u)+1) by ring,he,ho,show 3*(9*u)=9*(3*u) by ring]
  have hD : d b (4*u) (9*(4*u)+2)=d b u (9*(3*u)+2) := by unfold d Loss; rw [h₁,h₂]
  by_cases hz : u=0
  · subst u; simp [t9,t3]
  have hp : (0:ℝ)<u := by exact_mod_cast Nat.pos_of_ne_zero hz
  have calcD := triangle b u (3*u) (9*(3*u)+2)
  unfold t9 t3
  rw [hD]
  push_cast
  calc
    _ ≤ (d b u (3*u)+d b (3*u) (9*(3*u)+2))/(4*(u:ℝ)) :=
      div_le_div_of_nonneg_right calcD (by positivity)
    _ = _ := by field_simp

private theorem partition (S : Finset ℕ) (p : ℕ→Prop) [DecidablePred p] (v : ℕ→ℝ) :
    ∑ n∈S,v n=(∑ n∈S.filter p,v n)+∑ n∈S.filter (fun n => ¬p n),v n := by
  exact (Finset.sum_filter_add_sum_filter_not S p v).symm

theorem three_bound (b : ℕ→Bool) (he : ∀u,b (2*u)=b u) (X : ℕ) :
    total (t3 b) X ≤ 2*oddTotal (t3 b) X := by
  let S := (Finset.range X).filter (fun n => ¬n%2=1)
  have change_terms : ∑ n∈S,t3 b n=(1/2)*∑ n∈S,t3 b (n/2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hg := (Finset.mem_filter.mp (show n∈(Finset.range X).filter _ from hn)).2
    simpa only [show 2*(n/2)=n by omega] using three_double b he (n/2)
  have hf : ∑ n∈S,t3 b (n/2) ≤ total (t3 b) X := by
    apply push _ (t3n b)
    · intro x hx y hy hyx
      have ha := (Finset.mem_filter.mp (show x∈(Finset.range X).filter _ from hx)).2
      have hb := (Finset.mem_filter.mp (show y∈(Finset.range X).filter _ from hy)).2
      change x/2=y/2 at hyx
      omega
    · intro n hn
      have h := Finset.mem_range.mp (Finset.mem_filter.mp (show n∈(Finset.range X).filter _ from hn)).1
      exact Finset.mem_range.mpr (by omega)
  have eq : total (t3 b) X=oddTotal (t3 b) X+∑ n∈S,t3 b n :=
    partition (Finset.range X) (fun n => n%2=1) _
  rw [change_terms] at eq
  linarith

theorem nine_bound (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (X : ℕ) :
    total (t9 b) X ≤ 4*(oddTotal (t9 b) X+oddTotal (t3 b) X) := by
  let E := (Finset.range X).filter (fun n => ¬n%2=1)
  let A := E.filter (fun n => n%4=2)
  let B := E.filter (fun n => ¬n%4=2)
  have amem {n : ℕ} (hn : n∈A) : n<X ∧ n%4=2 := by
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hn
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hl).1,hr⟩
  have bmem {n : ℕ} (hn : n∈B) : n<X ∧ n%4=0 := by
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hn
    obtain ⟨hX,he⟩ := Finset.mem_filter.mp hl
    exact ⟨Finset.mem_range.mp hX,by omega⟩
  have aeq : ∑ n∈A,t9 b n=(1/2)*∑ n∈A,t3 b (n/2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨_,hr⟩ := amem hn
    simpa only [show 2*(n/2)=n by omega] using nine_double b he ho (n/2) (by omega)
  have ab : ∑ n∈A,t3 b (n/2)≤oddTotal (t3 b) X := by
    apply push _ (t3n b)
    · intro x hx y hy hxy
      have ha := (amem hx).2
      have hb := (amem hy).2
      change x/2=y/2 at hxy; omega
    · intro n hn
      obtain ⟨hX,hr⟩ := amem hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
  have beq : ∑ n∈B,t9 b n≤(1/4)*∑ n∈B,t3 b (n/4)+(3/4)*∑ n∈B,t9 b (3*(n/4)) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    have hr := (bmem hn).2
    simpa only [show 4*(n/4)=n by omega] using nine_four b he ho (n/4)
  have bb3 : ∑ n∈B,t3 b (n/4)≤total (t3 b) X := by
    apply push _ (t3n b)
    · intro x hx y hy hxy
      have ha := (bmem hx).2
      have hb := (bmem hy).2
      change x/4=y/4 at hxy; omega
    · intro n hn
      have hX := (bmem hn).1
      exact Finset.mem_range.mpr (by omega)
  have bb9 : ∑ n∈B,t9 b (3*(n/4))≤total (t9 b) X := by
    apply push _ (t9n b)
    · intro x hx y hy hxy
      have ha := (bmem hx).2
      have hb := (bmem hy).2
      change 3*(x/4)=3*(y/4) at hxy; omega
    · intro n hn
      have hX := (bmem hn).1
      exact Finset.mem_range.mpr (by omega)
  have eq : total (t9 b) X = oddTotal (t9 b) X+∑ n∈E,t9 b n :=
    partition (Finset.range X) (fun n => n%2=1) _
  have split : ∑ n∈E,t9 b n=(∑ n∈A,t9 b n)+∑ n∈B,t9 b n := partition E _ _
  rw [split,aeq] at eq
  linarith only [eq,ab,beq,bb3,bb9,three_bound b he X]

theorem all_bound (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (X : ℕ) :
    total (t9 b) X ≤ 45604*oddTotal (t9 b) (228*X+1) := by
  have hmono : oddTotal (t9 b) X ≤ oddTotal (t9 b) (228*X+1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    · exact fun n _ _ => t9n b n
  linarith only [nine_bound b he ho X,odd_tripling_bound b he ho X,hmono]

theorem bounded_iff (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) :
    (∃ K : ℝ, ∀ X, total (t9 b) X≤K) ↔ (∃ K : ℝ, ∀ X, oddTotal (t9 b) X≤K) := by
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨K,fun X => le_trans ?_ (hK X)⟩
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    exact fun n _ _ => t9n b n
  · rintro ⟨K,hK⟩
    exact ⟨45604*K,fun X => (all_bound b he ho X).trans
      (mul_le_mul_of_nonneg_left (hK _) (by norm_num))⟩

end CollatzDirectedHarmonic


namespace CollatzDirectedHarmonic
open CollatzDirectedTransport
open scoped Classical

private theorem sum_bound_iff (v : ℕ→ℝ) (hv : ∀n,0≤v n) :
    Summable v ↔ ∃ K : ℝ, ∀ X, total v X≤K := by
  refine ⟨fun h => ⟨∑' n,v n,fun X => h.sum_le_tsum (Finset.range X) (fun n _ => hv n)⟩,?_⟩
  rintro ⟨K,hK⟩; exact summable_of_sum_range_le hv hK

private noncomputable def part (b : ℕ→Bool) (S : Set ℕ) (n : ℕ) : ℝ :=
  if n∈S then t9 b n else 0
private theorem part_nonneg (b : ℕ→Bool) (S : Set ℕ) (n : ℕ) : 0≤part b S n := by
  unfold part; split
  · exact t9n ..
  · exact le_rfl

private theorem subtype_iff (b : ℕ→Bool) (S : Set ℕ) :
    Summable (part b S) ↔ Summable (fun p : {n : ℕ // n∈S ∧ Loss b n (9*n+2)} =>
      (1:ℝ)/(p.1+1)) := by
  let R : Set ℕ := {n | n∈S ∧ Loss b n (9*n+2)}
  let w := R.indicator (fun n : ℕ => (1:ℝ)/(n+1))
  let t := part b S
  change Summable t ↔ Summable ((fun n : ℕ => (1:ℝ)/(n+1)) ∘ (Subtype.val : R→ℕ))
  rw [summable_subtype_iff_indicator]
  change Summable t ↔ Summable w
  rw [←summable_nat_add_iff (f:=t) 1,←summable_nat_add_iff (f:=w) 1]
  have wn (n : ℕ) : 0≤w n := Set.indicator_nonneg (fun _ _ => by positivity) _
  have compare (i : ℕ) : w (i+1)≤t (i+1) ∧ t (i+1)≤2*w (i+1) := by
    let n := i+1
    change w n≤t n ∧ t n≤2*w n
    have hp : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by dsimp [n]; omega)
    by_cases h : n∈R
    · obtain ⟨hs,hd⟩ := h
      rw [show w n=1/((n:ℝ)+1) from Set.indicator_of_mem (show n∈R from ⟨hs,hd⟩) _, show t n=1/(n:ℝ) by simp only [t,part,if_pos hs,t9,d,if_pos hd]]
      constructor
      · exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      · rw [←mul_div_assoc,le_div_iff₀ (by linarith),one_div,inv_mul_eq_div,div_le_iff₀ (by linarith)]; linarith
    · have h0 : t n=0 := by
        by_cases hs : n∈S
        · have hh : ¬Loss b n (9*n+2) := fun hb => h ⟨hs,hb⟩
          simp [t,part,hs,t9,d,hh]
        · simp [t,part,hs]
      rw [h0,show w n=0 from Set.indicator_of_notMem h _]; norm_num
  constructor
  · exact fun hs => Summable.of_nonneg_of_le (fun i => wn (i+1)) (fun i => (compare i).1) hs
  · exact fun hs => Summable.of_nonneg_of_le (fun i => part_nonneg b S (i+1))
      (fun i => (compare i).2) (hs.mul_left 2)

/-- The domain and weight match the ordinary roots in the gap-nine
compression theorem. -/
theorem odd_roots_iff (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) :
    Summable (fun p : {n : ℕ // n∈(Set.univ : Set ℕ) ∧ Loss b n (9*n+2)} =>
      (1:ℝ)/(p.1+1)) ↔
    Summable (fun p : {n : ℕ // Odd n ∧ Loss b n (9*n+2)} => (1:ℝ)/(p.1+1)) := by
  have counter (X : ℕ) : total (part b {n | Odd n}) X=oddTotal (t9 b) X := by
    simp only [total,part,Set.mem_ofPred_eq,Nat.odd_iff,oddTotal,Finset.sum_filter]
  change _ ↔ Summable (fun p : {n : ℕ // n∈({n | Odd n} : Set ℕ) ∧ Loss b n (9*n+2)} => (1:ℝ)/(p.1+1))
  rw [←subtype_iff b Set.univ,←subtype_iff b {n | Odd n},
    sum_bound_iff _ (part_nonneg b Set.univ),sum_bound_iff _ (part_nonneg b {n | Odd n})]
  have eu : part b Set.univ=t9 b := by funext n; simp [part]
  simp only [eu,counter]
  exact bounded_iff b he ho

end CollatzDirectedHarmonic

namespace CollatzDirectedThree
open CollatzDirectedTransport CollatzDirectedHarmonic
open scoped Classical

private theorem lawful (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (u v : ℕ)
    (h : 2*u=v ∨ 2*v=u ∨ 3*u+1=2*v ∨ 3*v+1=2*u) : b u=b v := by
  have move {x y : ℕ} (h : 3*x+1=2*y) : b x=b y := by
    have e : x=2*(x/2)+1 := by omega
    have f : y=3*(x/2)+2 := by omega
    simpa only [←e,←f] using ho (x/2)
  rcases h with h | h | h | h
  · rw [←h,he]
  · rw [←h,he]
  · exact move h
  · exact (move h).symm

private theorem chain0 (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (q : ℕ) : b (2*q+1)=b (8*q+5) := by
  calc
    b (2*q+1) = b (3*q+2) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
    _ = b (6*q+4) := lawful b he ho _ _ (Or.inl (by omega))
    _ = b (12*q+8) := lawful b he ho _ _ (Or.inl (by omega))
    _ = b (8*q+5) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inr (by omega))))

private theorem chain1 (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (q : ℕ) : b (24*q+15)=b (128*q+81) := by
  calc
    b (24*q+15) = b (36*q+23) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
    _ = b (72*q+46) := lawful b he ho _ _ (Or.inl (by omega))
    _ = b (144*q+92) := lawful b he ho _ _ (Or.inl (by omega))
    _ = b (96*q+61) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inr (by omega))))
    _ = b (192*q+122) := lawful b he ho _ _ (Or.inl (by omega))
    _ = b (128*q+81) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inr (by omega))))

private theorem chain2 (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (q : ℕ) : b (384*q+243)=b (256*q+161) := by
  calc
    b (384*q+243) = b (576*q+365) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
    _ = b (864*q+548) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
    _ = b (432*q+274) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
    _ = b (216*q+137) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
    _ = b (144*q+91) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inr (by omega))))
    _ = b (288*q+182) := lawful b he ho _ _ (Or.inl (by omega))
    _ = b (192*q+121) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inr (by omega))))
    _ = b (384*q+242) := lawful b he ho _ _ (Or.inl (by omega))
    _ = b (256*q+161) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inr (by omega))))

private theorem chain3 (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (q : ℕ) : b (768*q+483)=b (18*q+11) := by
  calc
    b (768*q+483) = b (1152*q+725) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
    _ = b (1728*q+1088) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
    _ = b (864*q+544) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
    _ = b (432*q+272) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
    _ = b (216*q+136) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
    _ = b (108*q+68) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
    _ = b (54*q+34) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
    _ = b (27*q+17) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
    _ = b (18*q+11) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inr (by omega))))

private theorem tri (b : ℕ→Bool) (x y z : ℕ) :
    d b x z≤d b x y+d b y z := by cases H : b x <;> cases H₁ : b y <;> cases H₂ : b z <;> norm_num [d,Loss,H,H₁,H₂]

theorem point (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (q : ℕ) :
    let m := 2*q+1
    let x := 8*q+5
    let y := 128*q+81
    let z := 256*q+161
    d b m (9*m+2)≤d b x (3*x)+d b y (3*y)+d b z (3*z) := by
  dsimp only
  rw [show 9*(2*q+1)+2=18*q+11 by omega,show 3*(8*q+5)=24*q+15 by omega,
      show 3*(128*q+81)=384*q+243 by omega,show 3*(256*q+161)=768*q+483 by omega]
  have h₀ := chain0 b he ho q
  have h₁ := chain1 b he ho q
  have h₂ := chain2 b he ho q
  have h₃ := chain3 b he ho q
  have t := tri b (2*q+1) (24*q+15) (18*q+11)
  have s := tri b (24*q+15) (384*q+243) (18*q+11)
  unfold d Loss at t s ⊢
  rw [←h₀,←h₁,←h₂,h₃]
  linarith

def sparse (n : ℕ) := n%8=5 ∨ n%128=81 ∨ n%256=161
instance (n : ℕ) : Decidable (sparse n) := by unfold sparse; infer_instance

noncomputable def testTotal (b : ℕ→Bool) (X : ℕ) :=
  ∑ n∈(Finset.range X).filter sparse, t3 b n

private theorem ratio (b : ℕ→Bool) (m u K : ℕ) (hm : 0 < m) (hu : 0<u) (h : u≤K*m) :
    d b u (3*u)/(m:ℝ) ≤ K*t3 b u := by
  by_cases hb : ¬Loss b u (3*u)
  · simp [t3,d,hb]
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  have hpos' : (0:ℝ)<u := by exact_mod_cast hu
  have hh : (u:ℝ)≤K*(m:ℝ) := by exact_mod_cast h
  simp only [t3,d,if_pos (Classical.not_not.mp hb),←mul_div_assoc,mul_one,div_le_div_iff₀ hpos hpos',one_mul]
  exact hh

private theorem test_sum (b : ℕ→Bool) (X A B : ℕ) (hA : 0<A) (hform : ∀ q : ℕ, sparse (A*q+B))
    (hlim : A≤322) (hlim' : B≤161) :
    (∑ m∈(Finset.range X).filter (fun n => n%2=1),t3 b (A*(m/2)+B))≤testTotal b (161*X+1) := by
  apply push _ (t3n b)
  · intro x hx y hy eq
    have ho := (Finset.mem_filter.mp (show x∈(Finset.range X).filter _ from hx)).2
    have ho' := (Finset.mem_filter.mp (show y∈(Finset.range X).filter _ from hy)).2
    change A*(x/2)+B=A*(y/2)+B at eq
    have := Nat.eq_of_mul_eq_mul_left hA (Nat.add_right_cancel eq)
    omega
  · intro m hm
    obtain ⟨hl,ho⟩ := Finset.mem_filter.mp hm
    have hl' := Finset.mem_range.mp hl
    have ha := Nat.mul_le_mul_right (m/2) hlim
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hform (m/2)⟩

theorem reverse_bound (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (X : ℕ) :
    oddTotal (t9 b) X ≤ 247*testTotal b (161*X+1) := by
  let S := (Finset.range X).filter (fun n => n%2=1)
  have local_bound (m : ℕ) (hm : m∈S) :
      t9 b m ≤ 5*t3 b (8*(m/2)+5)+81*t3 b (128*(m/2)+81)+161*t3 b (256*(m/2)+161) := by
    have hr := (Finset.mem_filter.mp (show m∈(Finset.range X).filter _ from hm)).2
    have hp : 0 < m := by omega
    have H := point b he ho (m/2)
    dsimp only at H
    rw [show 2*(m/2)+1=m by omega] at H
    have HH := div_le_div_of_nonneg_right H (Nat.cast_nonneg (α:=ℝ) m)
    have h₁ := ratio b m (8*(m/2)+5) 5 hp (by omega) (by omega)
    have h₂ := ratio b m (128*(m/2)+81) 81 hp (by omega) (by omega)
    have h₃ := ratio b m (256*(m/2)+161) 161 hp (by omega) (by omega)
    simp only [add_div] at HH
    unfold t9; linarith only [HH,h₁,h₂,h₃]
  have h := Finset.sum_le_sum local_bound
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  have h₁ := test_sum b X 8 5 (by decide) (by intro q; unfold sparse; omega) (by decide) (by decide)
  have h₂ := test_sum b X 128 81 (by decide) (by intro q; unfold sparse; omega) (by decide) (by decide)
  have h₃ := test_sum b X 256 161 (by decide) (by intro q; unfold sparse; omega) (by decide) (by decide)
  change (∑ n∈S,t9 b n) ≤ _
  dsimp only [S] at h ⊢
  linarith only [h,h₁,h₂,h₃]

theorem test_bound (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (X : ℕ) :
    testTotal b X ≤ 11400*oddTotal (t9 b) (228*X+1) := by
  apply le_trans _ (odd_tripling_bound b he ho X)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hr,hm⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hr,by rcases (show sparse n from hm) with h|h|h <;> omega⟩
  · exact fun n _ _ => t3n b n

theorem bounded_tests_iff (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) :
    (∃ K : ℝ, ∀ X, oddTotal (t9 b) X≤K) ↔ (∃ K : ℝ, ∀ X,testTotal b X≤K) := by
  constructor
  · rintro ⟨K,hK⟩
    exact ⟨11400*K,fun X => (test_bound b he ho X).trans
      (mul_le_mul_of_nonneg_left (hK _) (by norm_num))⟩
  · rintro ⟨K,hK⟩
    exact ⟨247*K,fun X => (reverse_bound b he ho X).trans
      (mul_le_mul_of_nonneg_left (hK _) (by norm_num))⟩

end CollatzDirectedThree


namespace CollatzDirectedEndpoint
open CollatzDirectedTransport CollatzDirectedHarmonic CollatzDirectedThree
open scoped Classical

private theorem finite_criterion (P : ℕ→Prop) [DecidablePred P] :
    Summable (fun n : {n : ℕ // P n} => (1:ℝ)/(n.1+1)) ↔
      ∃ M : ℝ, ∀ X : ℕ, (∑ n∈Finset.range X, if P n then 1/(n:ℝ) else 0)≤M := by
  let S : Set ℕ := {n | P n}
  let g := S.indicator (fun n : ℕ => (1:ℝ)/(n+1))
  let h (n : ℕ) : ℝ := if P n then 1/(n:ℝ) else 0
  change Summable ((fun n : ℕ => (1:ℝ)/(n+1)) ∘ (Subtype.val : S→ℕ)) ↔ _
  rw [summable_subtype_iff_indicator]
  change Summable g ↔ ∃ M : ℝ,∀ X : ℕ,(∑ n∈Finset.range X,h n)≤M
  have hn (n : ℕ) : 0≤h n := by unfold h; split <;> positivity
  have gn (n : ℕ) : 0≤g n := Set.indicator_nonneg (fun _ _ => by positivity) _
  have comp (n : ℕ) : g (n+1)≤h (n+1) ∧ h (n+1)≤2*g (n+1) := by
    let m := n+1
    change g m≤h m ∧ h m≤2*g m
    by_cases hp : P m
    · have hpos : (1:ℝ)≤ m := by exact_mod_cast (show 1≤ m by dsimp [m]; omega)
      rw [show g m=1/((m:ℝ)+1) from Set.indicator_of_mem (show m∈S from hp) _,
        show h m=1/(m:ℝ) by simp [h,hp]]
      constructor
      · exact one_div_le_one_div_of_le (by linarith) (by linarith)
      · rw [←mul_div_assoc,le_div_iff₀ (by linarith),one_div,inv_mul_eq_div,div_le_iff₀ (by linarith)]
        linarith
    · rw [show g m=0 from Set.indicator_of_notMem (show m∉S from hp) _,show h m=0 by simp [h,hp]]
      simp
  have equiv : Summable g ↔ Summable h := by
    rw [←summable_nat_add_iff (f:=g) 1,←summable_nat_add_iff (f:=h) 1]
    constructor
    · intro hg
      exact Summable.of_nonneg_of_le (fun n => hn (n+1)) (fun n => (comp n).2) (hg.mul_left 2)
    · intro hh
      exact Summable.of_nonneg_of_le (fun n => gn (n+1)) (fun n => (comp n).1) hh
  rw [equiv]
  exact ⟨fun hs => ⟨∑' n,h n,fun X => hs.sum_le_tsum (Finset.range X) (fun n _ => hn n)⟩,
    fun ⟨_,hb⟩ => summable_of_sum_range_le hn hb⟩

private theorem sparse_count (b : ℕ→Bool) (X : ℕ) :
    (∑ n∈Finset.range X, if sparse n ∧ Loss b n (3*n) then 1/(n:ℝ) else 0) = testTotal b X := by
  unfold testTotal
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases a : sparse n
  · rw [if_pos a]
    by_cases q : Loss b n (3*n)
    · rw [if_pos (And.intro a q)]
      unfold t3 d
      rw [if_pos q]
    · rw [if_neg (fun h => q h.2)]
      unfold t3 d
      rw [if_neg q,zero_div]
  · rw [if_neg a,if_neg (fun h => a h.1)]

private theorem all_count (b : ℕ→Bool) (X : ℕ) :
    (∑ n∈Finset.range X, if Loss b n (9*n+2) then 1/(n:ℝ) else 0) = total (t9 b) X := by
  apply Finset.sum_congr rfl
  intro n _
  unfold t9 d
  by_cases h : Loss b n (9*n+2)
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,zero_div]

private def Series (P : ℕ→Prop) : Prop := Summable (fun n : {n : ℕ // P n} => (1:ℝ)/(n.1+1))
private theorem iff_pred {P Q : ℕ→Prop} (h : ∀n,P n ↔ Q n) : Series P ↔ Series Q := by
  rw [show P=Q from funext (fun n => propext (h n))]

/-- Every gap-nine loss has finite reciprocal mass precisely when the
tripling losses on three fixed ordinary progressions have finite mass. -/
theorem one_sided_sparse (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) :
    Summable (fun n : {n : ℕ // b n=true ∧ b (9*n+2)=false} => (1:ℝ)/(n.1+1)) ↔
    Summable (fun n : {n : ℕ // (n%8=5 ∨ n%128=81 ∨ n%256=161) ∧ b n=true ∧ b (3*n)=false} =>
      (1:ℝ)/(n.1+1)) := by
  change Summable (fun n : {n : ℕ // Loss b n (9*n+2)} => (1:ℝ)/(n.1+1)) ↔
    Summable (fun n : {n : ℕ // sparse n ∧ Loss b n (3*n)} => (1:ℝ)/(n.1+1))
  have eqA := finite_criterion (fun n => Loss b n (9*n+2))
  have eqB := finite_criterion (fun n => sparse n ∧ Loss b n (3*n))
  apply eqA.trans
  apply Iff.trans _ eqB.symm
  have a : (∃ K : ℝ,∀ X : ℕ,(∑ n∈Finset.range X, if Loss b n (9*n+2) then 1/(n:ℝ) else 0)≤K) ↔
      (∃ K : ℝ,∀ X : ℕ,total (t9 b) X≤K) := exists_congr (fun _ => forall_congr' (fun X => by rw [all_count]))
  have q : (∃ K : ℝ,∀ X : ℕ,(∑ n∈Finset.range X, if sparse n ∧ Loss b n (3*n) then 1/(n:ℝ) else 0)≤K) ↔
      (∃ K : ℝ,∀ X : ℕ,testTotal b X≤K) := exists_congr (fun _ => forall_congr' (fun X => by rw [sparse_count]))
  exact a.trans ((bounded_iff b he ho).trans ((bounded_tests_iff b he ho).trans q.symm))

theorem one_sided_odd (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) :
    Summable (fun n : {n : ℕ // b n=true ∧ b (9*n+2)=false} => (1:ℝ)/(n.1+1)) ↔
    Summable (fun n : {n : ℕ // Odd n ∧ b n=true ∧ b (9*n+2)=false} => (1:ℝ)/(n.1+1)) := by
  apply (iff_pred (P:=fun n => Loss b n (9*n+2)) (Q:=fun n => n∈(Set.univ : Set ℕ) ∧ Loss b n (9*n+2))
    (fun n => by simp)).trans
  exact odd_roots_iff b he ho

/-- Complementing the label gives the same test for the opposite direction. -/
theorem other_side_sparse (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) :
    Summable (fun n : {n : ℕ // b n=false ∧ b (9*n+2)=true} => (1:ℝ)/(n.1+1)) ↔
    Summable (fun n : {n : ℕ // (n%8=5 ∨ n%128=81 ∨ n%256=161) ∧ b n=false ∧ b (3*n)=true} =>
      (1:ℝ)/(n.1+1)) := by
  let c := fun n => !(b n)
  have f (n : ℕ) : (c n=true) ↔ b n=false := by rcases h : b n <;> simp [c,h]
  have g (n : ℕ) : (c n=false) ↔ b n=true := by rcases h : b n <;> simp [c,h]
  apply (iff_pred (P:=fun n => b n=false ∧ b (9*n+2)=true) (Q:=fun n => Loss c n (9*n+2))
    (fun n => by simp only [Loss,f,g])).trans
  apply (one_sided_sparse c (fun u => by simp only [c,he]) (fun u => by simp only [c,ho])).trans
  apply iff_pred (P:=fun n => sparse n ∧ Loss c n (3*n)) (Q:=fun n => sparse n ∧ b n=false ∧ b (3*n)=true)
  intro n; simp only [Loss,f,g]

end CollatzDirectedEndpoint


namespace CollatzBirthArithmetic.Mass
open scoped Classical

private theorem prefix_bound_of_birth_series (b : ℕ→Bool) (ho : ∀n,b (2*n+1)=b (3*n+2))
    (hs : Summable (birthTerm b)) : ∃ K : ℝ, ∀ N : ℕ,
    (∑ n ∈ Finset.range N, if b n=b (n+1) ∧ b n≠b (3*n+2) then (1:ℝ)/((n:ℝ)+1) else 0)≤K := by
  refine ⟨∑' n,birthTerm b n,?_⟩
  intro N
  apply le_trans _ (hs.sum_le_tsum (Finset.range N) (fun n _ => birthTerm_nonneg b n))
  apply Finset.sum_le_sum
  intro n _
  rw [←ho n]
  by_cases h : b n=b (n+1) ∧ b n≠b (2*n+1)
  · have hn : n≠0 := by
      intro hz
      subst n
      exact h.2 h.1
    have hp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [birthTerm,birth,if_pos h]
    exact one_div_le_one_div_of_le hp (by linarith)
  · simp [birthTerm,birth,h]

theorem generic_mixed_bound (b : ℕ→Bool) (he : ∀n,b (2*n)=b n) (ho : ∀n,b (2*n+1)=b (3*n+2))
    (tests : Summable (fun p : {n : ℕ // (n%8=5 ∨ n%128=81 ∨ n%256=161) ∧ b n=true ∧ b (3*n)=false} => (1:ℝ)/(p.1+1))) :
    ∃ K : ℝ, ∀ N : ℕ,
    (∑ n ∈ Finset.range N, if b n=b (n+1) ∧ b n≠b (3*n+2) then (1:ℝ)/((n:ℝ)+1) else 0)≤K := by
  have inv : Invariant b := by
    intro n
    by_cases hz : n%2=0
    · have h : C n=n/2 := by simp [C,CollatzConjecture.collatzStep,Nat.even_iff,hz]
      rw [h]; simpa only [show 2*(n/2)=n by omega] using (he (n/2)).symm
    · have h : C n=2*(3*(n/2)+2) := by
        simp only [C,CollatzConjecture.collatzStep,Nat.even_iff,if_neg hz]; omega
      rw [h,he]
      simpa only [show 2*(n/2)+1=n by omega] using (ho (n/2)).symm
  have down : Summable (fun z : CollatzSignedPrefixBalance.down b => (1:ℝ)/(z.1+1)) :=
    (CollatzDirectedEndpoint.one_sided_sparse b he ho).mpr tests
  have up := (CollatzSignedAssemble.orientations_iff b inv).mp down
  let S : Set ℕ := {n | b n≠b (9*n+2)}
  let w := fun n : ℕ => (1:ℝ)/(n+1)
  have both : Summable (fun n : {n : ℕ // b n≠b (9*n+2)} => (1:ℝ)/(n.1+1)) := by
    change Summable (w ∘ (Subtype.val : S→ℕ))
    change Summable (w ∘ (Subtype.val : CollatzSignedPrefixBalance.down b→ℕ)) at down
    change Summable (w ∘ (Subtype.val : CollatzSignedPrefixBalance.up b→ℕ)) at up
    rw [summable_subtype_iff_indicator] at down up ⊢
    have eq : S.indicator w = (CollatzSignedPrefixBalance.down b).indicator w +
        (CollatzSignedPrefixBalance.up b).indicator w := by
      funext n
      cases h : b n <;> cases j : b (9*n+2) <;>
        simp [S,CollatzSignedPrefixBalance.down,CollatzSignedPrefixBalance.up,Set.indicator,h,j]
    rw [eq]; exact down.add up
  exact prefix_bound_of_birth_series b ho ((summable_birth_iff_gap_nine b inv).mpr
    ((CollatzBirthArithmetic.Compression.summable_iff inv).mpr both))

end CollatzBirthArithmetic.Mass

namespace CollatzMiddleDonor
open scoped Classical

private theorem lawful (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2)) (u v : ℕ)
    (h : 2*u=v ∨ 2*v=u ∨ 3*u+1=2*v ∨ 3*v+1=2*u) : b u=b v := by
  have move {x y : ℕ} (h : 3*x+1=2*y) : b x=b y := by
    have e : x=2*(x/2)+1 := by omega
    have f : y=3*(x/2)+2 := by omega
    simpa only [←e,←f] using ho (x/2)
  rcases h with h | h | h | h
  · rw [←h,he]
  · rw [←h,he]
  · exact move h
  · exact (move h).symm

theorem identical (b : ℕ→Bool) (he : ∀u,b (2*u)=b u) (ho : ∀u,b (2*u+1)=b (3*u+2)) (q : ℕ) :
    b (128*q+81)=b (96*q+61) ∧ b (3*(128*q+81))=b (3*(96*q+61)) := by
  constructor
  · calc
    b (128*q+81) = b (192*q+122) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
    _ = b (96*q+61) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
  · rw [show 3*(128*q+81)=384*q+243 by omega,show 3*(96*q+61)=288*q+183 by omega]
    calc
      b (384*q+243) = b (576*q+365) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
      _ = b (864*q+548) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
      _ = b (432*q+274) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
      _ = b (216*q+137) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
      _ = b (324*q+206) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
      _ = b (162*q+103) := lawful b he ho _ _ (Or.inr (Or.inl (by omega)))
      _ = b (243*q+155) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inl (by omega))))
      _ = b (486*q+310) := lawful b he ho _ _ (Or.inl (by omega))
      _ = b (972*q+620) := lawful b he ho _ _ (Or.inl (by omega))
      _ = b (648*q+413) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inr (by omega))))
      _ = b (432*q+275) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inr (by omega))))
      _ = b (288*q+183) := lawful b he ho _ _ (Or.inr (Or.inr (Or.inr (by omega))))

def loss (b : ℕ→Bool) (n : ℕ) := b n=true ∧ b (3*n)=false
def three (b : ℕ→Bool) := {n : ℕ | (n%8=5 ∨ n%128=81 ∨ n%256=161) ∧ loss b n}
def two (b : ℕ→Bool) := {n : ℕ | (n%8=5 ∨ n%256=161) ∧ loss b n}
noncomputable def wt (n : ℕ) : ℝ := 1/((n:ℝ)+1)

/-- Uniform finite-prefix inequality for the three-class and two-class
directed reciprocal masses. In particular their summability is equivalent. -/
theorem prefix_bound (b : ℕ→Bool) (he : ∀u,b (2*u)=b u) (ho : ∀u,b (2*u+1)=b (3*u+2)) (X : ℕ) :
    (∑ n∈(Finset.range X).filter (fun n => n∈three b),wt n) ≤
    2*∑ n∈(Finset.range X).filter (fun n => n∈two b),wt n := by
  let S := (Finset.range X).filter (fun n => n∈three b)
  let K := (Finset.range X).filter (fun n => n∈two b)
  let M := S.filter (fun n => n%128=81)
  let N := S.filter (fun n => ¬n%128=81)
  have nonneg (n : ℕ) : 0 ≤ wt n := by unfold wt; positivity
  have split : (∑ n∈S,wt n)=(∑ n∈M,wt n)+(∑ n∈N,wt n) := (Finset.sum_filter_add_sum_filter_not S _ wt).symm
  have sub : N ⊆ K := by
    intro n hn
    obtain ⟨hl,notmid⟩ := Finset.mem_filter.mp (show n∈S.filter _ from hn)
    obtain ⟨hr,⟨h,hb⟩⟩ := Finset.mem_filter.mp (show n∈(Finset.range X).filter (fun n => n∈three b) from hl)
    exact Finset.mem_filter.mpr ⟨hr,h.elim Or.inl (fun e => Or.inr (e.resolve_left notmid)),hb⟩
  let f (n : ℕ) := 96*(n/128)+61
  have mid {n : ℕ} (hn : n∈M) : n%128=81 := (Finset.mem_filter.mp (show n∈S.filter _ from hn)).2
  have small {n : ℕ} (hn : n∈M) : f n ≤ n := by have := mid hn; dsimp [f]; omega
  have carry {n : ℕ} (hn : n∈M) : f n∈K := by
    obtain ⟨hS,hmid⟩ := Finset.mem_filter.mp (show n∈S.filter _ from hn)
    obtain ⟨hr,⟨_,hb⟩⟩ := Finset.mem_filter.mp (show n∈(Finset.range X).filter (fun n => n∈three b) from hS)
    have hh := identical b he ho (n/128)
    rw [show 128*(n/128)+81=n by omega] at hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((small hn).trans_lt (Finset.mem_range.mp hr)),Or.inl (by dsimp [f]; omega),?_⟩
    change b (96*(n/128)+61)=true ∧ b (3*(96*(n/128)+61))=false
    rw [←hh.1,←hh.2]; exact hb
  have hM : (∑ n∈M,wt n) ≤ ∑ n∈K,wt n := by
    calc
      _ ≤ ∑ n∈M,wt (f n) := by
        apply Finset.sum_le_sum
        intro n hn
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right (small hn) 1
      _ ≤ _ := by
        apply CollatzDirectedTransport.push wt nonneg _ (fun n hn => carry hn)
        intro n hn m hm eq
        have h₁ := mid hn
        have h₂ := mid hm
        dsimp [f] at eq
        omega
  have hN := Finset.sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => nonneg n)
  change (∑ n∈S,wt n) ≤ 2*∑ n∈K,wt n
  linarith


theorem summable_three (b : ℕ→Bool) (he : ∀u,b (2*u)=b u)
    (ho : ∀u,b (2*u+1)=b (3*u+2))
    (h : Summable (fun n : two b => wt n.1)) :
    Summable (fun n : three b => wt n.1) := by
  change Summable (wt ∘ (Subtype.val : two b→ℕ)) at h
  change Summable (wt ∘ (Subtype.val : three b→ℕ))
  rw [summable_subtype_iff_indicator] at h ⊢
  have pos (v : ℕ) : 0 ≤ wt v := by unfold wt; positivity
  apply summable_of_sum_range_le (fun n => Set.indicator_nonneg (fun _ _ => pos _) _)
      (c := 2*∑' n,(two b).indicator wt n)
  intro X
  have hs := prefix_bound b he ho X
  have ht := h.sum_le_tsum (Finset.range X)
    (fun n _ => Set.indicator_nonneg (fun _ _ => pos _) n)
  simp only [Finset.sum_filter, Set.indicator_apply] at hs ht ⊢
  linarith only [hs,ht]

end CollatzMiddleDonor

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R3.H2 :=
  by
    intro b he ho hs
    apply CollatzBirthArithmetic.Mass.generic_mixed_bound b he ho
    exact CollatzMiddleDonor.summable_three b he ho hs
