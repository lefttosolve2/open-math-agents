import OMAStatements.S_oeis_a365367

-- Reduction oeis-a365367.R2 of A365367: Number of steps for iteration of map x -> (5/3)*round(x) to reach an integer > n when started at n, or -1 if no such integer is ev
-- Credit: @ksepehr

namespace OMA.R_oeis_a365367_R2


open OMA.S_oeis_a365367

/-!
# Rounded multiplication as escape from two intervals

Chai Wah Wu's question in A365367 asks for a larger integral iterate of
(5/3) round(x) from every positive integer. Instead of subdividing the
initial value into longer residue classes, consider real powers of 5/3.

Write A₀ = n, Aⱼ₊₁ = floor((5 Aⱼ+1)/3).
A counterexample has 3 Aⱼ₊₁ − 5 Aⱼ in {−1,1}. Thus parity alternates,
and the normalized intervals with endpoints (2 Aⱼ ± 1)/(6 (5/3)^j)
are nested. Equal residue words of length t force divisibility of the
difference of the starting values by 3^t. This rules out periodic tails
and ensures that both endpoints move infinitely often.

Work from an even start, advancing once if necessary. For a common
point x of the open intervals, the fractional parts of
    (x (5/3)^j + j)/2
lie in two intervals of total length 1/5. Every positive lag gives
both agreements and disagreements of the interval labels arbitrarily
late. The argument for producing this x applies to all large starts.
-/

/-- A bounded integer calculation. The bound 50 is attained at 170794880. -/
def H1 : Prop := ∀ n : ℕ, n < 3^18 →
    ∃ j < 50, (fun a : ℕ => (5*a+1)/3)^[j] n % 3 = 0

/-- Real power escape, restricted to itineraries with no periodic or
antiperiodic tail. -/
def H2 : Prop := ∀ x : ℝ, 3^17 - 1/6 < x →
    let u := fun j : ℕ => Int.fract ((x*(5/3)^j + j)/2)
    let lower := fun j => u j < 1/2
    (∀ a k : ℕ, 0 < k →
      (∃ i ≥ a, lower i ↔ lower (i+k)) ∧
      (∃ i ≥ a, ¬ (lower i ↔ lower (i+k)))) →
    ∃ j, ¬ ((1/4 < u j ∧ u j < 7/20) ∨ (13/20 < u j ∧ u j < 3/4))

lemma escapes_even (escape : H2) (n : ℕ) (large : 3^18 ≤ n) (even : n%2=0)
    (A : ℕ → ℕ) (initial : A 0 = n)
    (step : ∀ j, A (j+1) = (5*A j+1)/3)
    (h : ∀ j, A j % 3 ≠ 0) : False := by
  have hn : 0 < n := by omega
  have rises : StrictMono A := by
    have pos (j : ℕ) : 0 < A j := by
      induction j with
      | zero => rw [initial]; exact hn
      | succ j ih => rw [step]; omega
    apply strictMono_nat_of_lt_succ
    intro j
    rw [step]
    have := pos j
    omega
  have signs (j : ℕ) :
      (A j % 3 = 1 ∧ 3 * A (j+1) = 5 * A j + 1) ∨
      (A j % 3 = 2 ∧ 3 * A (j+1) + 1 = 5 * A j) := by
    rw [step]
    have := h j
    omega
  have parity (j : ℕ) : A j % 2 = (n+j) % 2 := by
    induction j with
    | zero => rw [initial, Nat.add_zero]
    | succ j ih => rcases signs j with s|s <;> omega
  have same_string {a b t : ℕ} (he : ∀ i < t, A (a+i) % 3 = A (b+i) % 3) :
      3^t ∣ A b - A a := by
    induction t generalizing a b with
    | zero => simp
    | succ t ih =>
      have hr : A a % 3 = A b % 3 := he 0 (by omega)
      have h₁ := step a
      have h₂ := step b
      have h₃ := ih (a:=a+1) (b:=b+1) fun i hi => by
        rw [add_assoc, add_assoc]
        exact he (1+i) (by omega)
      have eq : 5 * (A b - A a) = 3 * (A (b+1) - A (a+1)) := by
        rw [Nat.mul_sub, Nat.mul_sub]
        omega
      have ht : 3^(t+1) ∣ 5 * (A b - A a) := by
        rw [eq, pow_succ']
        exact Nat.mul_dvd_mul_left _ h₃
      exact ((show Nat.Coprime 3 5 by decide).pow_left (t+1)).dvd_of_dvd_mul_left ht
  have separates {a b : ℕ} (hab : a < b) :
      ∃ i ≤ Nat.log 3 (A b), A (a+i) % 3 ≠ A (b+i) % 3 := by
    by_contra! h
    have dvd := same_string (a:=a) (b:=b) (t:=Nat.log 3 (A b)+1)
      (fun i hi => h i (by omega))
    have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt (rises hab)) dvd
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (A b)
    omega
  have lag (a k : ℕ) (hk : 0 < k) :
      (∃ i ≥ a, A i % 3 = A (i+k) % 3) ∧
      (∃ i ≥ a, A i % 3 ≠ A (i+k) % 3) := by
    constructor
    · by_contra! bad
      obtain ⟨i,_,hi⟩ := separates (show a < a+k+k by omega)
      rw [show a+k+k+i = a+i+k+k by omega] at hi
      have b₁ := bad (a+i) (by omega)
      have b₂ := bad (a+i+k) (by omega)
      have h₁ := h (a+i)
      have h₂ := h (a+i+k)
      have h₃ := h (a+i+k+k)
      omega
    · obtain ⟨i,_,hi⟩ := separates (show a < a+k by omega)
      rw [show a+k+i = a+i+k by omega] at hi
      exact ⟨a+i,by omega,hi⟩
  have both (a : ℕ) :
      (∃ i ≥ a, A i % 3 = 1) ∧ (∃ i ≥ a, A i % 3 = 2) := by
    obtain ⟨i,hi,ne⟩ := (lag a 1 (by decide)).2
    have h₁ := h i
    have h₂ := h (i+1)
    rcases (show A i % 3 = 1 ∨ A i % 3 = 2 by omega) with e|e
    · exact ⟨⟨i,hi,e⟩,⟨i+1,by omega,by omega⟩⟩
    · exact ⟨⟨i+1,by omega,by omega⟩,⟨i,hi,e⟩⟩
  let edge (w : ℝ) (j : ℕ) := (2*(A j:ℝ) + w) / (6 * (5/3)^j)
  have gap (w : ℝ) (j : ℕ) :
      edge w (j+1) - edge w j =
        (3 * (A (j+1):ℝ) - 5 * (A j:ℝ) - w) / (9*(5/3)^(j+1)) := by
    unfold edge
    rw [pow_succ]
    field_simp
    ring
  have plus {j : ℕ} (e : A j % 3 = 1) :
      3 * (A (j+1):ℝ) = 5 * (A j:ℝ) + 1 := by
    exact_mod_cast ((signs j).resolve_right (by rintro ⟨f,_⟩; omega)).2
  have minus {j : ℕ} (e : A j % 3 = 2) :
      3 * (A (j+1):ℝ) + 1 = 5 * (A j:ℝ) := by
    exact_mod_cast ((signs j).resolve_left (by rintro ⟨f,_⟩; omega)).2
  let Tracks := fun x : ℝ => ∀ j : ℕ, 2*(A j:ℝ) - 1 < 6 * (x*(5/3)^j) ∧ 6 * (x*(5/3)^j) < 2*(A j:ℝ) + 1
  have tracks : ∃ x : ℝ, Tracks x := by
    have lo : Monotone (edge (-1)) := by
      apply monotone_nat_of_le_succ
      intro i
      rw [← sub_nonneg, gap]
      apply div_nonneg _ (by positivity)
      rcases signs i with s|s
      · linarith [plus s.1]
      · linarith [minus s.1]
    have hi : Antitone (edge 1) := by
      apply antitone_nat_of_succ_le
      intro i
      rw [← sub_nonpos, gap]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      rcases signs i with s|s
      · linarith [plus s.1]
      · linarith [minus s.1]
    have cross (i j : ℕ) : edge (-1) i < edge 1 j := by
      apply lt_of_le_of_lt (lo (le_max_left i j))
      apply lt_of_lt_of_le _ (hi (le_max_right i j))
      unfold edge
      exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
    let z := sSup (Set.range (edge (-1)))
    have above (i : ℕ) : edge (-1) i ≤ z :=
      le_csSup (show BddAbove (Set.range (edge (-1))) from
        ⟨edge 1 0, by rintro _ ⟨k,rfl⟩; exact (cross k 0).le⟩) (Set.mem_range_self i)
    have below (j : ℕ) : z ≤ edge 1 j := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨i,rfl⟩
      exact (cross i j).le
    refine ⟨z,fun j => ?_⟩
    obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := both j
    have hl : edge (-1) j < z := by
      apply lt_of_le_of_lt (lo ha)
      apply lt_of_lt_of_le _ (above (a+1))
      rw [← sub_pos, gap]
      exact div_pos (by linarith [plus ea]) (by positivity)
    have hr : z < edge 1 j := by
      apply lt_of_lt_of_le _ (hi hb)
      apply lt_of_le_of_lt (below (b+1))
      rw [← sub_neg, gap]
      exact div_neg_of_neg_of_pos (by linarith [minus eb]) (by positivity)
    unfold edge at hl hr
    rw [div_lt_iff₀ (by positivity)] at hl
    rw [lt_div_iff₀ (by positivity)] at hr
    constructor <;> linarith
  have frac_nat {x : ℝ} {k : ℕ} (hl : (k:ℝ) ≤ x) (hr : x < (k:ℝ)+1) :
      Int.fract x = x - (k:ℝ) := by
    have e : ⌊x⌋ = (k:ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact ⟨hl,hr⟩)
    simp [Int.fract,e]
  have offset {x : ℝ} (t : Tracks x) (j : ℕ) :
      let u := Int.fract ((x*(5/3)^j + (j:ℝ))/2)
      (A j % 3 = 1 ∧ 13/20 < u ∧ u < 3/4) ∨
      (A j % 3 = 2 ∧ 1/4 < u ∧ u < 7/20) := by
    let r := A j / 3
    let k := (r + j) / 2
    have hp : A j % 2 = j % 2 := by have := parity j; omega
    have en := t (j+1)
    rw [pow_succ] at en
    rcases signs j with s | s
    · have hv : (A j:ℝ) = 3*(r:ℝ) + 1 := by
        exact_mod_cast (show A j = 3*r + 1 by unfold r; omega)
      have hk : (r:ℝ) + (j:ℝ) = 2*(k:ℝ)+1 := by
        exact_mod_cast (show r+j = 2*k+1 by unfold k r; omega)
      have key := plus s.1
      left
      refine ⟨s.1,?_⟩
      rw [frac_nat (k:=k) (by linarith) (by linarith)]
      constructor <;> linarith
    · have hv : (A j:ℝ) = 3*(r:ℝ) + 2 := by
        exact_mod_cast (show A j = 3*r + 2 by unfold r; omega)
      have hk : (r:ℝ) + (j:ℝ) = 2*(k:ℝ) := by
        exact_mod_cast (show r+j = 2*k by unfold k r; omega)
      have key := minus s.1
      right
      refine ⟨s.1,?_⟩
      rw [frac_nat (k:=k) (by linarith) (by linarith)]
      constructor <;> linarith

  obtain ⟨x,t⟩ := tracks
  have lx : 3^17 - 1/6 < x := by
    have hs := (t 0).1
    rw [initial,pow_zero,mul_one] at hs
    have big : (3:ℝ)^18 ≤ n := by exact_mod_cast large
    linarith
  let u := fun j : ℕ => Int.fract ((x*(5/3)^j + j)/2)
  have label (j : ℕ) : u j < 1/2 ↔ A j % 3 = 2 := by
    unfold u
    rcases offset t j with ⟨e,l,r⟩|⟨e,l,r⟩
    · exact ⟨fun hu => by linarith,fun he => by omega⟩
    · exact ⟨fun _ => e,fun _ => by linarith⟩
  have recurrence (a k : ℕ) (hk : 0 < k) :
      (∃ i ≥ a, u i < 1/2 ↔ u (i+k) < 1/2) ∧
      (∃ i ≥ a, ¬ (u i < 1/2 ↔ u (i+k) < 1/2)) := by
    obtain ⟨⟨i,hi,e⟩,⟨j,hj,ne⟩⟩ := lag a k hk
    refine ⟨⟨i,hi,?_⟩,⟨j,hj,?_⟩⟩
    · rw [label,label,e]
    · rw [label,label]
      have h₁ := h j
      have h₂ := h (j+k)
      omega
  obtain ⟨j,bad⟩ := escape x lx recurrence
  exact bad (Or.symm ((offset t j).imp And.right And.right))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365367.main := by
  intro finite escape n hn
  let A := fun j : ℕ => (fun a : ℕ => (5*a+1)/3)^[j] n
  have initial : A 0 = n := rfl
  have step (j : ℕ) : A (j+1) = (5*A j+1)/3 := by
    unfold A
    rw [Function.iterate_succ_apply']
  have orbit (j : ℕ) : f^[j+1] (n : ℚ) = 5/3 * (A j : ℚ) := by
    induction j with
    | zero => simp [f,initial]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, step]
      have h : round (5/3 * (A j : ℚ)) = (↑((5*A j + 1)/3) : ℤ) := by
        rw [round_eq, Int.floor_eq_iff]
        simp only [Int.cast_natCast]
        have h₁ : 3 * (↑((5*A j+1)/3) : ℚ) ≤ 5 * (A j:ℚ) + 1 := by
          exact_mod_cast (show 3 * ((5*A j+1)/3) ≤ 5*A j+1 by omega)
        have h₂ : 5 * (A j:ℚ) ≤ 3 * (↑((5*A j+1)/3) : ℚ) + 1 := by
          exact_mod_cast (show 5*A j ≤ 3*((5*A j+1)/3)+1 by omega)
        constructor <;> linarith
      unfold f
      rw [h, Int.cast_natCast]

  have reach (j : ℕ) (zero : A j % 3 = 0) :
      ∃ m : ℕ, (f^[m] (n:ℚ)).den = 1 ∧ (n:ℚ) < f^[m] (n:ℚ) := by
    have ge : n ≤ A j := by
      clear zero
      induction j with
      | zero => exact le_rfl
      | succ i ih => rw [step]; omega
    refine ⟨j+1,?_⟩
    obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero zero
    rw [orbit,hb,show (5:ℚ)/3 * ↑(3*b) = (↑(5*b):ℚ) by push_cast; ring]
    exact ⟨Rat.den_natCast _,by exact_mod_cast (show n < 5*b by omega)⟩
  by_cases hs : n < 3^18
  · obtain ⟨j,_,h⟩ := finite n hs
    exact reach j h
  by_contra bad
  have avoid (j : ℕ) : A j % 3 ≠ 0 := fun e => bad (reach j e)
  by_cases he : n%2 = 0
  · exact escapes_even escape n (le_of_not_gt hs) he A initial step avoid
  have h₁ := avoid 0
  have h₂ : A 1 = (5 * A 0 + 1) / 3 := step 0
  rw [initial] at h₁ h₂
  exact escapes_even escape (A 1) (by omega) (by omega) (fun j => A (j+1)) rfl
    (fun j => step (j+1)) (fun j => avoid (j+1))

end OMA.R_oeis_a365367_R2
