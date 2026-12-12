import OMAStatements.S_mo_466230

/-!
# Twin-prime sums reduce exactly to a binary problem

Source: https://mathoverflow.net/questions/466230
Credit: @Topgrace

Let A consist of the indices j for which 6j+5 and 6j+7 are prime.
The conjecture is equivalent to A+A and its translate by 1 covering the
nonnegative integers. Equivalently, for each m = 6i+10, either m or m-6
is a sum of two lower twin primes greater than three.

Necessity follows by removing the threes and counting modulo six.
For sufficiency, 0 and 6 can be filled by at most two threes. The other
even residue classes require offsets 8,14 or 10,16, each again a sum of
two lower twin primes. One more three handles odd targets.
-/

namespace OMA.R_mo_466230_R2

/-- The initial segment of the binary covering problem. -/
def H1 : Prop := ∀ i : ℕ, i < 166666 →
    ∃ a b : ℕ, (6*a+5).Prime ∧ (6*a+7).Prime ∧ (6*b+5).Prime ∧ (6*b+7).Prime ∧
      (i = a+b ∨ i = a+b+1)

/-- The remaining tail of the binary covering problem. -/
def H2 : Prop := ∀ i : ℕ, 166666 ≤ i →
    ∃ a b : ℕ, (6*a+5).Prime ∧ (6*a+7).Prime ∧ (6*b+5).Prime ∧ (6*b+7).Prime ∧
      (i = a+b ∨ i = a+b+1)

theorem residue {p : ℕ} (hp : p.Prime) (hq : (p+2).Prime) (hne : p ≠ 3) :
    p % 6 = 5 := by
  have h := hp.two_le
  have ho := hp.eq_two_or_odd
  have ho' := hq.eq_two_or_odd
  have h₁ : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  have h₂ : ¬ 3 ∣ p+2 := fun hd => by
    rcases hq.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  rcases (show p % 6 = 1 ∨ p % 6 = 3 ∨ p % 6 = 5 by omega) with hr | hr | hr
  · exact (h₂ ⟨2*(p/6)+1, by omega⟩).elim
  · exact (h₁ ⟨2*(p/6)+1, by omega⟩).elim
  · exact hr

private theorem remove_threes (xs : List ℕ)
    (hx : ∀ p ∈ xs, Nat.Prime p ∧ Nat.Prime (p+2)) :
    ∃ (t : ℕ) (ys : List ℕ), xs.length = t + ys.length ∧ xs.sum = 3*t + ys.sum ∧
      (ys.sum + ys.length) % 6 = 0 ∧
      ∀ p ∈ ys, Nat.Prime p ∧ Nat.Prime (p+2) ∧ p % 6 = 5 := by
  induction xs with
  | nil => exact ⟨0, [], by simp⟩
  | cons p xs ih =>
    obtain ⟨t, ys, hl, hs, hm, hy⟩ := ih (fun q hq => hx q (List.mem_cons_of_mem _ hq))
    obtain ⟨hp, hq⟩ := hx p (by simp)
    by_cases h : p = 3
    · refine ⟨t+1, ys, ?_, ?_, hm, hy⟩ <;> simp only [List.length_cons, List.sum_cons] <;> omega
    · have hr := residue hp hq h
      refine ⟨t, p :: ys, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.sum_cons]; omega
      · simp only [List.sum_cons, List.length_cons]; omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hp, hq, hr⟩
        · exact hy z hz

/-- The binary condition is necessary even if arbitrary repetitions are allowed. -/
theorem necessary (h : type_of% @OMA.S_mo_466230.main) (i : ℕ) :
    ∃ a b : ℕ, (6*a+5).Prime ∧ (6*a+7).Prime ∧ (6*b+5).Prime ∧ (6*b+7).Prime ∧
      (i = a+b ∨ i = a+b+1) := by
  obtain ⟨xs, hlen, hsum, hx⟩ := h (6*i+10) (by omega)
  obtain ⟨t, ys, hl, hs, hm, hy⟩ := remove_threes xs hx
  have hl' : ys.length = 2 := by omega
  have ht : t = 0 ∨ t = 2 := by omega
  match ys with
  | [p, q] =>
    obtain ⟨hp, hp', rp⟩ := hy p (by simp)
    obtain ⟨hq, hq', rq⟩ := hy q (by simp)
    have ep : 6*(p/6)+5 = p := by omega
    have eq : 6*(q/6)+5 = q := by omega
    refine ⟨p/6, q/6, ep.symm ▸ hp, ?_, eq.symm ▸ hq, ?_, ?_⟩
    · rwa [show 6*(p/6)+7 = p+2 by omega]
    · rwa [show 6*(q/6)+7 = q+2 by omega]
    · simp only [List.sum_cons, List.sum_nil] at hs
      omega
  | [] | [_] | _ :: _ :: _ :: _ => simp at hl'

private theorem padding (d : ℕ) (hd : d = 0 ∨ d = 6 ∨ d = 8 ∨ d = 14 ∨ d = 10 ∨ d = 16) :
    ∃ xs : List ℕ, xs.length ≤ 2 ∧ xs.sum = d ∧ ∀ p ∈ xs, Nat.Prime p ∧ Nat.Prime (p+2) := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], by simp⟩
  · exact ⟨[3,3], by decide⟩
  · exact ⟨[3,5], by decide⟩
  · exact ⟨[3,11], by decide⟩
  · exact ⟨[5,5], by decide⟩
  · exact ⟨[5,11], by decide⟩

private theorem even_target (n : ℕ) (hn : 8 ≤ n) (he : n % 2 = 0)
    (cover : ∀ i : ℕ, 6*i+10 ≤ n →
      ∃ a b : ℕ, (6*a+5).Prime ∧ (6*a+7).Prime ∧ (6*b+5).Prime ∧ (6*b+7).Prime ∧
        (i = a+b ∨ i = a+b+1)) :
    ∃ xs : List ℕ, xs.length ≤ 4 ∧ xs.sum = n ∧ ∀ p ∈ xs, Nat.Prime p ∧ Nat.Prime (p+2) := by
  by_cases small : n < 18
  · rcases (show n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨[3,5], by decide⟩
    · exact ⟨[5,5], by decide⟩
    · exact ⟨[3,3,3,3], by decide⟩
    · exact ⟨[3,11], by decide⟩
    · exact ⟨[5,11], by decide⟩
  obtain ⟨i, hi⟩ : ∃ i : ℕ, n = 6*i+10 ∨ n = 6*i+18 ∨ n = 6*i+20 := by
    rcases (show n % 6 = 4 ∨ n % 6 = 0 ∨ n % 6 = 2 by omega) with h | h | h
    · exact ⟨(n-10)/6, by omega⟩
    · exact ⟨(n-18)/6, by omega⟩
    · exact ⟨(n-20)/6, by omega⟩
  obtain ⟨a,b,ha,ha',hb,hb',h⟩ := cover i (by omega)
  let d := n - (6*a+5) - (6*b+5)
  obtain ⟨xs, hl, hs, hx⟩ := padding d (by dsimp [d]; omega)
  refine ⟨(6*a+5) :: (6*b+5) :: xs, ?_, ?_, ?_⟩
  · simp only [List.length_cons]; omega
  · simp only [List.sum_cons, hs]; dsimp [d]; omega
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact ⟨ha, ha'⟩
    · exact ⟨hb, hb'⟩
    · exact hx p hp

/-- Only binary targets up to n are used in representing n. -/
theorem from_cover (n : ℕ) (hn : 7 < n)
    (cover : ∀ i : ℕ, 6*i+10 ≤ n →
      ∃ a b : ℕ, (6*a+5).Prime ∧ (6*a+7).Prime ∧ (6*b+5).Prime ∧ (6*b+7).Prime ∧
        (i = a+b ∨ i = a+b+1)) :
    ∃ xs : List ℕ, xs.length ≤ 5 ∧ xs.sum = n ∧ ∀ p ∈ xs, Nat.Prime p ∧ Nat.Prime (p+2) := by
  by_cases he : n % 2 = 0
  · obtain ⟨xs, hl, hs, hx⟩ := even_target n hn he cover
    exact ⟨xs, by omega, hs, hx⟩
  by_cases h : n = 9
  · subst n; exact ⟨[3,3,3], by decide⟩
  obtain ⟨xs, hl, hs, hx⟩ := even_target (n-3) (by omega) (by omega)
    (fun i hi => cover i (by omega))
  refine ⟨3 :: xs, ?_, ?_, ?_⟩
  · simp only [List.length_cons]; omega
  · simp only [List.sum_cons]; omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · decide
    · exact hx p hp

theorem main : H1 → H2 → type_of% @OMA.S_mo_466230.main := by
  intro h₁ h₂ n hn
  exact from_cover n hn (fun i _ => (lt_or_ge i 166666).elim (h₁ i) (h₂ i))

end OMA.R_mo_466230_R2
