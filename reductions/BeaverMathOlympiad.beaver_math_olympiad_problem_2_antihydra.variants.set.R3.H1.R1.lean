import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R3

-- Credit: @billylubanski
-- A modular certificate for the finite Antihydra horizon. Each bit word
-- is forced by one congruence. Only sparse counts and a final bound on the
-- number of ones are needed, with no enumeration of the last 50318676 steps.
namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R3_H1_R1

open Finset

-- Twenty-three intermediate count certificates, through 2^26.
def H1 : Prop :=
  ∀ j : ℕ, 14 ≤ j → j ≤ 24 →
    ∀ k ∈ ({2 * 2^j, 3 * 2^j, 4 * 2^j} : Finset ℕ),
      ∃ f : ℕ → ℕ, (∀ i < k, f i ≤ 1) ∧
        (∑ i ∈ range k, 2^i * f i * 3^(k-1-i)) ≡ 8 * 3^k [MOD 2^k] ∧
        3 * k ≤ 7 * ((range k).filter fun i => f i = 0).card

-- A terminal weight certificate. This one checkpoint replaces every
-- test strictly after 100663296.
def H2 : Prop :=
  let k : ℕ := 100663296
  ∃ f : ℕ → ℕ, (∀ i < k, f i ≤ 1) ∧
    (∑ i ∈ range k, 2^i * f i * 3^(k-1-i)) ≡ 8 * 3^k [MOD 2^k] ∧
    50327324 ≤ ((range k).filter fun i => f i = 0).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R3.lean#L22-L48 (via LTS Wiki, @simsicon)
private lemma odd_add_even (a : ℕ → ℕ) (n : ℕ) :
    ((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card +
      ((Finset.Ico 0 n).filter fun x ↦ Even (a x)).card = n := by
  have hiff : ∀ x, Odd (a x) ↔ ¬ Even (a x) := fun x ↦ Nat.not_even_iff_odd.symm
  simp_rw [hiff]
  rw [add_comm, Finset.card_filter_add_card_filter_not, Nat.card_Ico, Nat.sub_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R3.lean#L22-L48 (via LTS Wiki, @simsicon)
private lemma even_admissible (a : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ((Finset.Ico 0 s).filter fun x ↦ Even (a x)).card ≤
      ((Finset.Ico 0 t).filter fun x ↦ Even (a x)).card ∧
    ((Finset.Ico 0 t).filter fun x ↦ Even (a x)).card + s ≤
      ((Finset.Ico 0 s).filter fun x ↦ Even (a x)).card + t := by
  constructor
  · exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hst))
  · have hunion : Finset.Ico 0 s ∪ Finset.Ico s t = Finset.Ico 0 t :=
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le s) hst
    have hcard : ((Finset.Ico 0 t).filter fun x ↦ Even (a x)).card ≤
        ((Finset.Ico 0 s).filter fun x ↦ Even (a x)).card +
          ((Finset.Ico s t).filter fun x ↦ Even (a x)).card := by
      rw [← hunion, Finset.filter_union]
      exact Finset.card_union_le _ _
    have hseg : ((Finset.Ico s t).filter fun x ↦ Even (a x)).card ≤ t - s := by
      calc ((Finset.Ico s t).filter fun x ↦ Even (a x)).card
          ≤ (Finset.Ico s t).card := Finset.card_filter_le _ _
        _ = t - s := Nat.card_Ico s t
    omega



lemma weightSucc (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range (k+1), 2^i * f i * 3^(k+1-1-i)) =
      3 * (∑ i ∈ range k, 2^i * f i * 3^(k-1-i)) + 2^k * f k := by
  rw [sum_range_succ, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show k+1-1-i = k-1-i+1 by omega, pow_succ]
    ring
  · simp

-- Cancel the base-three multiplier modulo each lower power of two,
-- then use the top bit to determine the next parity.
lemma decode (a f : ℕ → ℕ) (h0 : a 0 = 8) (ha : ∀ i, a (i+1) = 3 * a i / 2) :
    ∀ k : ℕ, (∀ i < k, f i ≤ 1) →
    (∑ i ∈ range k, 2^i * f i * 3^(k-1-i)) ≡ 8 * 3^k [MOD 2^k] →
    (∑ i ∈ range k, 2^i * f i * 3^(k-1-i)) + 2^k * a k = 8 * 3^k ∧
    ∀ i < k, f i = a i % 2 := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    intro hb hm
    let W := ∑ i ∈ range k, 2^i * f i * 3^(k-1-i)
    rw [weightSucc, pow_succ 3, pow_succ 2, show 8 * (3^k * 3) = 3 * (8 * 3^k) by ring] at hm ⊢
    have hmod : 3 * W + 2^k * f k ≡ 3 * (8 * 3^k) [MOD 2^k] :=
      Nat.ModEq.of_dvd (dvd_mul_right _ _) hm
    have hcut : 3 * W + 2^k * f k ≡ 3 * W [MOD 2^k] := by
      simpa only [add_zero] using
        (Nat.ModEq.refl (3*W)).add (dvd_mul_right (2^k) (f k)).modEq_zero_nat
    have hc : Nat.Coprime (2^k) 3 := (by decide : Nat.Coprime 2 3).pow_left k
    obtain ⟨hEq, hbits⟩ := ih (fun i hi => hb i (by omega))
      (Nat.ModEq.cancel_left_of_coprime hc (hcut.symm.trans hmod))
    change W + 2^k * a k = 8 * 3^k at hEq
    have hexp : 3 * (8 * 3^k) = 3 * W + 2^k * (3 * a k) := by rw [← hEq]; ring
    rw [hexp] at hm
    have hbit : f k ≡ 3 * a k [MOD 2] :=
      Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^k ≠ 0) (Nat.ModEq.add_left_cancel' (3*W) hm)
    have hk : f k = a k % 2 := by
      unfold Nat.ModEq at hbit
      have := hb k (by omega)
      omega
    constructor
    · rw [hexp, ha, hk]
      have he : 3 * a k = a k % 2 + 2 * (3 * a k / 2) := by omega
      change 3 * W + 2^k * (a k % 2) + 2^k * 2 * (3 * a k / 2) = _
      conv_rhs => rw [he]
      ring
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
      · exact hk
      · exact hbits i h

lemma countCert (a : ℕ → ℕ) (h0 : a 0 = 8) (ha : ∀ i, a (i+1) = 3 * a i / 2)
    (k : ℕ) (f : ℕ → ℕ) (hb : ∀ i < k, f i ≤ 1)
    (hm : (∑ i ∈ range k, 2^i * f i * 3^(k-1-i)) ≡ 8 * 3^k [MOD 2^k]) :
    ((range k).filter fun i => f i = 0).card =
      ((Ico 0 k).filter fun i => Even (a i)).card := by
  have h := (decode a f h0 ha k hb hm).2
  rw [Nat.Ico_zero_eq_range]
  exact congrArg Finset.card (filter_congr fun i hi => by rw [h i (mem_range.mp hi), Nat.even_iff])

-- Binary recursion for the checked initial range, adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.R1.H2.R1.H2.R1.lean#L72-L140 (via LTS Wiki)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma initial (a : ℕ → ℕ) (h0 : a 0 = 8) (ha : ∀ i, a (i+1) = 3 * a i / 2) :
    ∀ n ≤ 32768, n ≤ 3 * ((Ico 0 n).filter fun i => Even (a i)).card := by
  let E (k : ℕ) := ((Ico 0 k).filter fun i => Even (a i)).card
  have inc (k : ℕ) : E (k+1) = E k + (if a k % 2 = 0 then 1 else 0) := by
    simp only [E, Nat.Ico_zero_eq_range, range_add_one, filter_insert, Nat.even_iff]
    split <;> simp
  let step (s : ℕ × ℕ) : Option (ℕ × ℕ) :=
    if s.1 % 2 = 0 then some (3*s.1/2,s.2+2)
    else if s.2 = 0 then none else some (3*s.1/2,s.2-1)
  let run := Nat.rec (motive := fun _ => ℕ × ℕ → Option (ℕ × ℕ)) step (fun _ f s => (f s).bind f)
  have sound : ∀ (j k c : ℕ) (s : ℕ × ℕ),
      c + k = 3 * E k → run j (a k,c) = some s →
      (∀ i ≤ 2^j, k+i ≤ 3 * E (k+i)) ∧
      s.1 = a (k+2^j) ∧ s.2 + (k+2^j) = 3 * E (k+2^j) := by
    intro j
    induction j with
    | zero =>
      intro k c s hc hr
      change step (a k,c) = some s at hr
      have last : s.1 = a (k+1) ∧ s.2 + (k+1) = 3 * E (k+1) := by
        rw [inc, ha]
        by_cases h : a k % 2 = 0
        · simp [step,h] at hr
          rw [← hr, if_pos h]
          exact ⟨rfl, by change c+2+(k+1) = _; omega⟩
        · by_cases hz : c = 0
          · simp [step,h,hz] at hr
          · simp [step,h,hz] at hr
            rw [← hr, if_neg h]
            exact ⟨rfl, by change c-1+(k+1) = _; omega⟩
      refine ⟨?_, last⟩
      intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · simpa only [Nat.add_zero] using (show k ≤ 3 * E k by omega)
      · omega
    | succ j ih =>
      intro k c s hc hr
      change (run j (a k,c)).bind (run j) = some s at hr
      cases he : run j (a k,c) with
      | none => simp [he] at hr
      | some mid =>
        obtain ⟨hfirst,hstate,hc2⟩ := ih k c mid hc he
        have hr2 : run j (a (k+2^j),mid.2) = some s := by simpa [he, ← hstate] using hr
        obtain ⟨hsecond,hend,hc3⟩ := ih (k+2^j) mid.2 s hc2 hr2
        have hjoin : k+2^j+2^j = k+2^(j+1) := by rw [pow_succ]; omega
        refine ⟨?_, hjoin ▸ hend, hjoin ▸ hc3⟩
        intro i hi
        by_cases hle : i ≤ 2^j
        · exact hfirst i hle
        · have hlim : i-2^j ≤ 2^j := by rw [pow_succ] at hi; omega
          have heq : k+2^j+(i-2^j) = k+i := by omega
          rw [← heq]
          exact hsecond (i-2^j) hlim
  have check : (run 15 (8,0)).isSome = true := by decide +kernel
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp check
  intro n hn
  simpa only [Nat.zero_add] using (sound 15 0 0 s (by simp [E]) (by simpa [h0] using hs)).1 n hn

-- Counts at endpoints of ratio at most 3/2 suffice for every interior
-- point: either the left count already works or the right count cannot
-- be reached with the remaining slots.
lemma extend (a : ℕ → ℕ) {s t : ℕ} (hr : 2*t ≤ 3*s)
    (hs : 3*s ≤ 7*((Ico 0 s).filter fun i => Even (a i)).card)
    (ht : 3*t ≤ 7*((Ico 0 t).filter fun i => Even (a i)).card)
    (prev : ∀ n ≤ s, n ≤ 3*((Ico 0 n).filter fun i => Even (a i)).card) :
    ∀ n ≤ t, n ≤ 3*((Ico 0 n).filter fun i => Even (a i)).card := by
  intro n hn
  by_cases h : n ≤ s
  · exact prev n h
  have hlo := (even_admissible a (show s ≤ n by omega)).1
  have hhi := (even_admissible a hn).2
  omega

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R3.H1 := by
  intro sparse terminal a h0 ha
  let E (n : ℕ) := ((Ico 0 n).filter fun i => Even (a i)).card
  have checkpoints : ∀ j : ℕ, 14 ≤ j → j ≤ 24 →
      ∀ k ∈ ({2 * 2^j, 3 * 2^j, 4 * 2^j} : Finset ℕ), 3*k ≤ 7 * E k := by
    intro j hmin hmax k hk
    obtain ⟨f,hb,hm,hc⟩ := sparse j hmin hmax k hk
    rw [countCert a h0 ha k f hb hm] at hc
    exact hc
  have first : ∀ j : ℕ, 14 ≤ j → j ≤ 25 → ∀ n ≤ 2 * 2^j, n ≤ 3 * E n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact initial a h0 ha
    | succ j hj ih =>
      intro hj25
      have ck := checkpoints j hj (by omega)
      have hs := ck (2*2^j) (by simp)
      have hm := ck (3*2^j) (by simp)
      have ht := ck (4*2^j) (by simp)
      have mid := extend a (s := 2*2^j) (t := 3*2^j) (by omega) hs hm (ih (by omega))
      rw [show 2 * 2^(j+1) = 4 * 2^j by rw [pow_succ]; omega]
      exact extend a (by omega) hm ht mid
  obtain ⟨f,hb,hm,hc⟩ := terminal
  rw [countCert a h0 ha 100663296 f hb hm] at hc
  change 50327324 ≤ E 100663296 at hc
  have hs : 3 * 67108864 ≤ 7 * E 67108864 :=
    checkpoints 24 (by decide) (by decide) 67108864 (by decide)
  have ht : 3 * 100663296 ≤ 7 * E 100663296 := by omega
  have through : ∀ n ≤ 100663296, n ≤ 3 * E n :=
    extend a (s := 67108864) (by decide) hs ht (first 25 (by decide) (by decide))
  constructor
  · intro n hn
    have safe : n ≤ 3 * E n := by
      rcases le_total n 100663296 with h | h
      · exact through n h
      · have hmono : E 100663296 ≤ E n := (even_admissible a h).1
        omega
    unfold E at safe
    have := odd_add_even a n
    omega
  · change 2 * 100663296 ≤ 5 * E 100663296
    omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R3_H1_R1
