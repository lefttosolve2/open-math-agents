import OMAStatements.S_oeis_a297831

-- Problem: A297831: Solution of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 2*n - 1
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a297831.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A297831

theorem rank (a b : ℕ → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (ha0 : a 0 = 1) (ha1 : a 1 = 2) (hb0 : b 0 = 3) (m : ℕ) :
    ∃ j, 2 ≤ j ∧ b m = m+j+1 ∧ a (j-1) < b m ∧ b m < a j := by
  classical
  have hapos (i : ℕ) : 0 < a i := by
    have := ha.monotone (Nat.zero_le i)
    omega
  have hbpos (i : ℕ) : 3 ≤ b i := by
    have := hb.monotone (Nat.zero_le i)
    omega
  have hab (u v : ℕ) : a u ≠ b v := by
    intro h
    exact ((hc (a u) (hapos u)).1 ⟨u, rfl⟩) ⟨v, h.symm⟩
  have grow (k : ℕ) : k ≤ a k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hstep : a k < a (k+1) := ha (Nat.lt_succ_self k)
      omega
  have ex : ∃ k, b m < a k := ⟨b m+1, by have := grow (b m+1); omega⟩
  let j := Nat.find ex
  have hj : b m < a j := Nat.find_spec ex
  have hcut (u : ℕ) : u < j ↔ a u < b m := by
    constructor
    · intro h
      have hnot : ¬ b m < a u := Nat.find_min ex h
      have := hab u m
      omega
    · intro h
      by_contra hn
      have := ha.monotone (le_of_not_gt hn)
      omega
  have hj2 : 2 ≤ j := (hcut 1).2 (by have := hbpos m; omega)
  let U := (Finset.range j).image a
  let V := (Finset.range (m+1)).image b
  have hdis : Disjoint U V := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hy
    exact hab u v (hu.trans hv.symm)
  have huv : U ∪ V = Finset.Icc 1 (b m) := by
    ext x
    simp only [U, V, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨hapos i, ((hcut i).1 hi).le⟩
      · exact ⟨by have := hbpos i; omega, hb.monotone (by omega)⟩
    · rintro ⟨hx, hxm⟩
      by_cases hxA : x ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hxA
        exact Or.inl ⟨i, (hcut i).2 (lt_of_le_of_ne hxm (hab i m)), rfl⟩
      · have hxB : x ∈ Set.range b := by
          by_contra hB
          exact hxA ((hc x hx).2 hB)
        obtain ⟨i, rfl⟩ := hxB
        have him : i ≤ m := hb.le_iff_le.mp hxm
        exact Or.inr ⟨i, by omega, rfl⟩
  have hU : U.card = j := by
    simp [U, Finset.card_image_of_injective _ ha.injective]
  have hV : V.card = m+1 := by
    simp [V, Finset.card_image_of_injective _ hb.injective]
  have hcount := congrArg Finset.card huv
  rw [Finset.card_union_of_disjoint hdis, hU, hV, Nat.card_Icc] at hcount
  exact ⟨j, hj2, by omega, (hcut (j-1)).1 (by omega), hj⟩

theorem gap (a b : ℕ → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (ha1 : a 1 = 2) (hb0 : b 0 = 3) (hb1 : b 1 = 4)
    (rec : ∀ k, a (k+2) + b k + 1 = 2*b (k+1) + 2*(k+2)) :
    ∀ p, b (p+1) ≤ b p + 2 := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    cases p with
    | zero => simpa only [Nat.zero_add, hb1, hb0] using (show 4 ≤ 3+2 by decide)
    | succ s =>
      by_contra! hbig
      change b (s+2) > b (s+1)+2 at hbig
      have fill (x : ℕ) (hx : b (s+1) < x) (hy : x < b (s+2)) : x ∈ Set.range a := by
        apply (hc x (by omega)).2
        rintro ⟨t, rfl⟩
        have h₁ := hb.lt_iff_lt.mp hx
        have h₂ := hb.lt_iff_lt.mp hy
        omega
      obtain ⟨k, hk⟩ := fill (b (s+1)+1) (by omega) (by omega)
      obtain ⟨l, hl⟩ := fill (b (s+1)+2) (by omega) (by omega)
      have hkl : k < l := ha.lt_iff_lt.mp (by omega)
      have hnext := ha.monotone (show k+1 ≤ l by omega)
      have hinit := hb.monotone (Nat.zero_le (s+1))
      have hk2 : 2 ≤ k := by
        by_contra! hn
        have hle := ha.monotone (show k ≤ 1 by omega)
        omega
      have hlate := rec s
      have hbs : b s < b (s+1) := hb (Nat.lt_succ_self s)
      have hks : k < s+2 := ha.lt_iff_lt.mp (by omega)
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk2
      simp only [Nat.add_comm 2 t] at *
      have hprev := ih t (by omega)
      have hrec := rec t
      have hrec' := rec (t+1)
      change a (t+3) + b (t+1) + 1 = 2*b (t+2) + 2*(t+3) at hrec'
      change a (t+3) ≤ a l at hnext
      have hinc : b (t+1) < b (t+2) := hb (Nat.lt_succ_self (t+1))
      omega

theorem estimates (a b : ℕ → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (hb0 : b 0 = 3) (hb1 : b 1 = 4)
    (rec : ∀ k, a (k+2) + b k + 1 = 2*b (k+1) + 2*(k+2))
    (gaps : ∀ k, b (k+1) ≤ b k + 2)
    (ranks : ∀ m, ∃ j, 2 ≤ j ∧ b m = m+j+1 ∧ a (j-1) < b m ∧ b m < a j) :
    ∀ n, 2 ≤ n → -1 < (a n : ℝ) - (2+Real.sqrt 2)*n ∧
      (a n : ℝ) - (2+Real.sqrt 2)*n < 5/2 := by
  let r : ℝ := Real.sqrt 2
  have hr : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ r := Real.sqrt_nonneg _
  have hrl : 7/5 < r := by nlinarith
  have hru : r < 3/2 := by nlinarith
  have hp : 0 < r-1 := by linarith
  have hinv : (r-1)*(1+r) = 1 := by nlinarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    change -1 < (a n : ℝ) - (2+r)*n ∧ (a n : ℝ) - (2+r)*n < 5/2
    by_cases he : n = 2
    · subst n
      have h2 : a 2 = 8 := by
        have h := rec 0
        norm_num [hb0, hb1] at h
        omega
      rw [h2]
      push_cast
      constructor <;> linarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 k] at *
    have hkp : 1 ≤ k := by omega
    obtain ⟨j, hj, hcount, hleft, hright⟩ := ranks (k+1)
    have hidx : j ≤ k+1 := by
      have hrec := rec (k-1)
      have hfix : k-1+1 = k := by omega
      have hfix' : k-1+2 = k+1 := by omega
      rw [hfix', hfix] at hrec
      have hg := gaps k
      have hd := hb (show k-1 < k by omega)
      by_contra! h
      have hle := ha.monotone (show k+1 ≤ j-1 by omega)
      omega
    have countR : (b (k+1) : ℝ) = (k:ℝ)+1+j+1 := by exact_mod_cast hcount
    have hjUpper := (ih j (by omega) hj).2
    change (a j : ℝ) - (2+r)*j < 5/2 at hjUpper
    have hrightR : (b (k+1) : ℝ)+1 ≤ a j := by exact_mod_cast hright
    have hM : (k:ℝ)+1 < (1+r)*j + 1/2 := by linarith
    have hscaled := mul_lt_mul_of_pos_left hM hp
    rw [mul_add (r-1) ((1+r)*(j:ℝ)), ← mul_assoc, hinv, one_mul] at hscaled
    have lower : 1-(r-1)/2 < (b (k+1) : ℝ)-r*((k:ℝ)+1) := by linarith
    have upper : (b (k+1) : ℝ)-r*((k:ℝ)+1) < 2*r := by
      by_cases small : j = 2
      · subst j
        norm_num at countR
        have hkR : (1:ℝ) ≤ k := by exact_mod_cast hkp
        nlinarith [mul_nonneg (sub_nonneg.mpr hkR) hp.le]
      · have hj' : 2 ≤ j-1 := by omega
        have hjLower := (ih (j-1) (by omega) hj').1
        have hcast : ((j-1 : ℕ):ℝ) = (j:ℝ)-1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ j)]
          norm_num
        change -1 < (a (j-1) : ℝ) - (2+r)*((j-1 : ℕ):ℝ) at hjLower
        rw [hcast] at hjLower
        have hleftR : (a (j-1) : ℝ)+1 ≤ b (k+1) := by exact_mod_cast hleft
        have hM' : (1+r)*j - (3+r) < (k:ℝ)+1 := by linarith
        have hscaled' := mul_lt_mul_of_pos_left hM' hp
        rw [mul_sub, ← mul_assoc, hinv, one_mul] at hscaled'
        nlinarith
    have hrecR : (a (k+2) : ℝ) + b k + 1 = 2*(b (k+1) : ℝ) + 2*((k:ℝ)+2) := by
      exact_mod_cast rec k
    have hgR : (b (k+1) : ℝ) ≤ b k + (2:ℝ) := by exact_mod_cast gaps k
    have hdR : (b k : ℝ)+1 ≤ b (k+1) := by exact_mod_cast hb (Nat.lt_succ_self k)
    push_cast
    constructor <;> linarith

end A297831

theorem OMA.solution : type_of% @OMA.S_oeis_a297831.main := by
  intro a b ha hb hc ha0 ha1 hb0 hb1 hrec n hn
  have recurrence : ∀ k : ℕ, a (k+2) + b k + 1 = 2*b (k+1) + 2*(k+2) := by
    intro k
    have h := hrec (k+2) (by omega)
    rw [ha0, ha1, show k+2-1 = k+1 by omega, show k+2-2 = k by omega] at h
    push_cast at h
    exact_mod_cast (show (a (k+2) : ℤ) + b k + 1 = 2*(b (k+1):ℤ) + 2*((k:ℤ)+2) by linarith)
  by_cases h : n = 1
  · subst n
    rw [ha1]
    push_cast
    linarith [Real.sqrt_nonneg (2:ℝ)]
  exact (A297831.estimates a b ha hb hb0 hb1 recurrence
    (A297831.gap a b ha hb hc ha1 hb0 hb1 recurrence)
    (A297831.rank a b ha hb hc ha0 ha1 hb0) n (by omega)).2

