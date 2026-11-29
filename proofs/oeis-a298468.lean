import OMAStatements.S_oeis_a298468
import Mathlib

/-!
# Proof of OEIS A298468

We prove Sloane's closed-form conjecture for the sequence `aa(n)` defined by the
complementary recurrence `step` in `OMA.S_oeis_a298468`.

Let `p(t) = 1` if `padicValNat 2 t` is odd and `0` otherwise, and `f(k) = 5 * k + 2 - p(k)`.
By induction on `t`, we maintain the state after stage `2 * t + 1`:
* `cc (2 * t + 1) = 5 * t + 5`,
* `S (2 * t + 1) = Icc 1 (5 * t + 5) ∪ (Icc (t + 1) (2 * t + 1)).image f`.

Advancing two stages from `2 * t + 1` to `2 * (t + 1) + 1` yields both
`aa (2 * (t + 1)) = 5 * (t + 1) + 1 + p (t + 1)` and `aa (2 * (t + 1) + 1) = 5 * (t + 1) + 4`,
while preserving the invariant.
-/

namespace OMA.A298468Proof

open OMA.S_oeis_a298468

private def p (t : ℕ) : ℕ :=
  if padicValNat 2 t % 2 = 1 then 1 else 0

private def f (k : ℕ) : ℕ :=
  5 * k + 2 - p k

private lemma p_le_one (t : ℕ) : p t ≤ 1 := by
  unfold p
  split_ifs <;> omega

private lemma p_two_mul {t : ℕ} (ht : 1 ≤ t) : p (2 * t) = 1 - p t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 (2 * t) = padicValNat 2 t + 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
    omega
  unfold p
  rw [hval]
  split_ifs <;> omega

private lemma p_two_mul_add_one (t : ℕ) : p (2 * t + 1) = 0 := by
  have hndvd : ¬ (2 ∣ 2 * t + 1) := by omega
  have hval : padicValNat 2 (2 * t + 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd hndvd
  unfold p
  rw [hval]
  norm_num

private lemma leastNew_eq_of_spec {S : Finset ℕ} {m : ℕ}
    (hm_pos : 0 < m) (hm_not : m ∉ S) (h_lt : ∀ x, 0 < x → x < m → x ∈ S) :
    leastNew S = m := by
  unfold leastNew
  rw [Nat.find_eq_iff]
  refine ⟨⟨hm_pos, hm_not⟩, fun n hn ⟨hn_pos, hn_not⟩ => hn_not (h_lt n hn_pos hn)⟩

private lemma leastNew_Icc_union {a b c : ℕ}
    (h_below : ∀ k ∈ Finset.Icc b c, a + 1 < f k) :
    leastNew (Finset.Icc 1 a ∪ (Finset.Icc b c).image f) = a + 1 := by
  apply leastNew_eq_of_spec (by omega)
  · simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, not_or]
    refine ⟨by omega, ?_⟩
    rintro ⟨k, hk, hfk⟩
    have := h_below k (Finset.mem_Icc.mpr hk)
    omega
  · intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_Icc]
    left
    omega

private lemma insert_Icc_succ (a : ℕ) :
    insert (a + 1) (Finset.Icc 1 a) = Finset.Icc 1 (a + 1) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma step_succ_eq {n a b c : ℕ} {S' : Finset ℕ}
    (ha : leastNew (step n).2 = a)
    (hb : a + (step n).1.2.2 = b)
    (hS' : insert b (insert a (step n).2) = S')
    (hc : leastNew S' = c) :
    step (n + 1) = ((a, b, c), insert c S') := by
  simp only [step, ha, hb, hS', hc]

private lemma step_one :
    aa 1 = 4 ∧
    (step 1).1.2.2 = 5 ∧
    (step 1).2 = Finset.Icc 1 5 ∪ (Finset.Icc 1 1).image f := by
  have hS0 : (step 0).2 = ({1, 2, 3} : Finset ℕ) := rfl
  have hc0 : (step 0).1.2.2 = 3 := rfl
  have ha1 : leastNew (step 0).2 = 4 := by
    rw [hS0]
    apply leastNew_eq_of_spec (by omega)
    · decide
    · intro x hx1 hx2
      have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases this with rfl | rfl | rfl <;> decide
  have hc1 : leastNew (insert 7 (insert 4 (step 0).2)) = 5 := by
    rw [hS0]
    apply leastNew_eq_of_spec (by omega)
    · decide
    · intro x hx1 hx2
      have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
  have hf1 : f 1 = 7 := by
    unfold f
    have hp1 : p 1 = 0 := p_two_mul_add_one 0
    omega
  have hstep1 : step 1 = ((4, 7, 5), insert 5 (insert 7 (insert 4 ({1, 2, 3} : Finset ℕ)))) := by
    have := step_succ_eq ha1 (by rw [hc0]) rfl hc1
    rwa [hS0] at this
  refine ⟨?_, ?_, ?_⟩
  · simp [aa, hstep1]
  · simp [hstep1]
  · rw [hstep1]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · left; omega
      · right; exact ⟨1, by omega, hf1⟩
      · left; omega
      · left; omega
      · left; omega
      · left; omega
    · rintro (⟨h1, h2⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · omega
      · have hk : k = 1 := by omega
        subst hk
        rw [hf1]
        omega

private lemma step_two_advance (t : ℕ)
    (hc : (step (2 * t + 1)).1.2.2 = 5 * t + 5)
    (hS : (step (2 * t + 1)).2 =
      Finset.Icc 1 (5 * t + 5) ∪ (Finset.Icc (t + 1) (2 * t + 1)).image f) :
    aa (2 * (t + 1)) = 5 * (t + 1) + 1 + p (t + 1) ∧
    aa (2 * (t + 1) + 1) = 5 * (t + 1) + 4 ∧
    (step (2 * (t + 1) + 1)).1.2.2 = 5 * (t + 1) + 5 ∧
    (step (2 * (t + 1) + 1)).2 =
      Finset.Icc 1 (5 * (t + 1) + 5) ∪
        (Finset.Icc (t + 2) (2 * (t + 1) + 1)).image f := by
  have hp_le : p (t + 1) ≤ 1 := p_le_one (t + 1)
  have hf_ge : ∀ k, 5 * k + 1 ≤ f k := fun k => by
    have := p_le_one k
    unfold f
    omega
  -- Stage 2*(t+1) = (2*t+1) + 1
  have ha_even : leastNew (step (2 * t + 1)).2 = 5 * (t + 1) + 1 + p (t + 1) := by
    rw [hS]
    apply leastNew_eq_of_spec (by omega)
    · simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, not_or]
      refine ⟨by omega, ?_⟩
      rintro ⟨k, hk, hfk⟩
      by_cases hkt : k = t + 1
      · subst hkt
        unfold f at hfk
        omega
      · have hfk_ge := hf_ge k
        omega
    · intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
      by_cases hx : x ≤ 5 * t + 5
      · left; omega
      · right
        refine ⟨t + 1, by omega, ?_⟩
        unfold f
        omega
  have hb_even : 5 * (t + 1) + 1 + p (t + 1) + (5 * t + 5) = f (2 * (t + 1)) := by
    have hp2 := p_two_mul (t := t + 1) (by omega)
    unfold f
    omega
  have hS'_even :
      insert (f (2 * (t + 1))) (insert (5 * (t + 1) + 1 + p (t + 1)) (step (2 * t + 1)).2) =
        Finset.Icc 1 (5 * (t + 1) + 2) ∪
          (Finset.Icc (t + 2) (2 * (t + 1))).image f := by
    rw [hS]
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | ⟨h1, h2⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · right; exact ⟨2 * (t + 1), by omega, rfl⟩
      · left; omega
      · left; omega
      · by_cases hkt : k = t + 1
        · subst hkt
          left
          unfold f
          omega
        · right
          exact ⟨k, by omega, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · by_cases hx : x ≤ 5 * t + 5
        · right; right; left; omega
        · by_cases hxe : x = 5 * (t + 1) + 1 + p (t + 1)
          · right; left; exact hxe
          · right; right; right
            refine ⟨t + 1, by omega, ?_⟩
            unfold f
            omega
      · by_cases hke : k = 2 * (t + 1)
        · left; rw [hke]
        · right; right; right
          exact ⟨k, by omega, rfl⟩
  have hc_even :
      leastNew (Finset.Icc 1 (5 * (t + 1) + 2) ∪
        (Finset.Icc (t + 2) (2 * (t + 1))).image f) =
        5 * (t + 1) + 3 := by
    apply leastNew_Icc_union
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have := hf_ge k
    omega
  have hstep_even :
      step (2 * (t + 1)) =
        ((5 * (t + 1) + 1 + p (t + 1), f (2 * (t + 1)), 5 * (t + 1) + 3),
          Finset.Icc 1 (5 * (t + 1) + 3) ∪
            (Finset.Icc (t + 2) (2 * (t + 1))).image f) := by
    have hstep := step_succ_eq ha_even (by rw [hc]; exact hb_even) hS'_even hc_even
    rw [show (2 * t + 1) + 1 = 2 * (t + 1) by omega] at hstep
    rw [hstep, ← Finset.insert_union, insert_Icc_succ]
  -- Stage 2*(t+1) + 1
  have ha_odd : leastNew (step (2 * (t + 1))).2 = 5 * (t + 1) + 4 := by
    rw [hstep_even]
    apply leastNew_Icc_union
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have := hf_ge k
    omega
  have hb_odd : 5 * (t + 1) + 4 + (5 * (t + 1) + 3) = f (2 * (t + 1) + 1) := by
    have hp_odd := p_two_mul_add_one (t + 1)
    unfold f
    omega
  have hS'_odd :
      insert (f (2 * (t + 1) + 1)) (insert (5 * (t + 1) + 4) (step (2 * (t + 1))).2) =
        Finset.Icc 1 (5 * (t + 1) + 4) ∪
          (Finset.Icc (t + 2) (2 * (t + 1) + 1)).image f := by
    rw [hstep_even]
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | ⟨h1, h2⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · right; exact ⟨2 * (t + 1) + 1, by omega, rfl⟩
      · left; omega
      · left; omega
      · right; exact ⟨k, by omega, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · by_cases hx : x = 5 * (t + 1) + 4
        · right; left; exact hx
        · right; right; left; omega
      · by_cases hk : k = 2 * (t + 1) + 1
        · left; rw [hk]
        · right; right; right; exact ⟨k, by omega, rfl⟩
  have hc_odd :
      leastNew (Finset.Icc 1 (5 * (t + 1) + 4) ∪
        (Finset.Icc (t + 2) (2 * (t + 1) + 1)).image f) =
        5 * (t + 1) + 5 := by
    apply leastNew_Icc_union
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have := hf_ge k
    omega
  have hstep_odd :
      step (2 * (t + 1) + 1) =
        ((5 * (t + 1) + 4, f (2 * (t + 1) + 1), 5 * (t + 1) + 5),
          Finset.Icc 1 (5 * (t + 1) + 5) ∪
            (Finset.Icc (t + 2) (2 * (t + 1) + 1)).image f) := by
    have hstep := step_succ_eq ha_odd (by rw [hstep_even]; exact hb_odd) hS'_odd hc_odd
    rw [hstep, ← Finset.insert_union, insert_Icc_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [aa, hstep_even]
  · simp [aa, hstep_odd]
  · simp [hstep_odd]
  · simp [hstep_odd]

private lemma inv (t : ℕ) :
    (step (2 * t + 1)).1.2.2 = 5 * t + 5 ∧
    (step (2 * t + 1)).2 =
      Finset.Icc 1 (5 * t + 5) ∪ (Finset.Icc (t + 1) (2 * t + 1)).image f := by
  induction t with
  | zero =>
    exact ⟨step_one.2.1, step_one.2.2⟩
  | succ t ih =>
    have h := step_two_advance t ih.1 ih.2
    exact ⟨h.2.2.1, h.2.2.2⟩

end OMA.A298468Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a298468.main := by
  constructor
  · intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hinv := OMA.A298468Proof.inv m
    have hadv := OMA.A298468Proof.step_two_advance m hinv.1 hinv.2
    exact hadv.1
  · intro t
    cases t with
    | zero => exact OMA.A298468Proof.step_one.1
    | succ m =>
      have hinv := OMA.A298468Proof.inv m
      have hadv := OMA.A298468Proof.step_two_advance m hinv.1 hinv.2
      exact hadv.2.1
