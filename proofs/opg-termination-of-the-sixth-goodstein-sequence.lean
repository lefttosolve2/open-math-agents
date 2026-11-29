import OMAStatements.S_opg_termination_of_the_sixth_goodstein_sequence

-- Problem: opg-termination-of-the-sixth-goodstein-sequence
-- Upstream: formal-conjectures :0 (declaration OMA.S_opg_termination_of_the_sixth_goodstein_sequence.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace GOODSTEIN6

open OMA.S_opg_termination_of_the_sixth_goodstein_sequence

theorem bump_digits {b n : ℕ} (hb : 1 < b) (ds : List ℕ)
    (he : Nat.digits b n = ds) :
    hereditaryBump b n =
      ∑ i : Fin ds.length, ds[i.val] * (b + 1) ^ hereditaryBump b i.val := by
  subst ds
  rw [hereditaryBump, dif_pos hb]

theorem bump_zero {b : ℕ} (hb : 1 < b) : hereditaryBump b 0 = 0 := by
  rw [bump_digits hb [] (Nat.digits_zero b)]
  simp

theorem bump_small {b i : ℕ} (hb : 1 < b) (hi : i < b) :
    hereditaryBump b i = i := by
  by_cases hz : i = 0
  · subst i
    exact bump_zero hb
  rw [bump_digits hb [i] (Nat.digits_of_lt b i hz hi)]
  simp [bump_zero hb]

theorem sum_word (b : ℕ) (ds : List ℕ) :
    ∑ i : Fin ds.length, ds[i.val] * b ^ i.val = Nat.ofDigits b ds := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, Nat.ofDigits_cons, ← ih, Finset.mul_sum]
    simp [pow_succ, Nat.mul_comm, Nat.mul_assoc]

theorem bump_word {b : ℕ} (hb : 1 < b) (ds : List ℕ)
    (hlen : ds.length ≤ b) (hd : ∀ a ∈ ds, a < b) :
    hereditaryBump b (Nat.ofDigits b ds) = Nat.ofDigits (b + 1) ds := by
  have hshort := Nat.ofDigits_lt_base_pow_length hb hd
  have hsize := (Nat.digits_length_le_iff hb (Nat.ofDigits b ds)).mpr hshort
  have hpad : Nat.digitsAppend b ds.length (Nat.ofDigits b ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hb ds.length).1 ⟨rfl, hd⟩
  rw [bump_digits hb _ rfl]
  calc
    _ = ∑ i : Fin (Nat.digits b (Nat.ofDigits b ds)).length,
        (Nat.digits b (Nat.ofDigits b ds))[i.val] * (b + 1) ^ i.val := by
          apply Finset.sum_congr rfl
          intro i _
          rw [bump_small hb (i.isLt.trans_le (hsize.trans hlen))]
    _ = _ := by
      rw [sum_word]
      exact (Nat.ofDigits_append_replicate_zero _).symm.trans (congrArg (Nat.ofDigits (b+1)) hpad)

theorem bump_self {b : ℕ} (hb : 1 < b) : hereditaryBump b b = b+1 := by
  have h : Nat.digits b b = [0, 1] := by
    simpa [Nat.digits_of_lt b 1 one_ne_zero hb] using Nat.digits_base_mul (m := 1) hb zero_lt_one
  rw [bump_digits hb [0,1] h]
  simp [Fin.sum_univ_succ, bump_small hb hb]

theorem first_values :
    goodstein 6 1 = 29 ∧ goodstein 6 2 = 257 ∧
      goodstein 6 3 = 3125 ∧ goodstein 6 4 = 46655 := by
  have h₂ : hereditaryBump 2 6 = 30 := by
    rw [bump_digits (by decide) [0,1,1] (by decide)]
    simp only [List.length_cons, List.length_nil, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.val_succ, bump_small (b := 2) (by decide) (i := 1) (by decide),
      bump_self (b := 2) (by decide)]
  have h₃ : hereditaryBump 3 29 = 258 := by
    rw [bump_digits (by decide) [2,0,0,1] (by decide)]
    simp only [List.length_cons, List.length_nil, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.val_succ, bump_zero (b := 3) (by decide), bump_self (b := 3) (by decide)]
  have h₄ : hereditaryBump 4 257 = 3126 := by
    rw [bump_digits (by decide) [1,0,0,0,1] (by decide)]
    simp only [List.length_cons, List.length_nil, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.val_succ, bump_zero (b := 4) (by decide), bump_self (b := 4) (by decide)]
  have h₅ : hereditaryBump 5 3125 = 46656 := by
    rw [bump_digits (by decide) [0,0,0,0,0,1] (by decide)]
    simp only [List.length_cons, List.length_nil, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.val_succ, bump_self (b := 5) (by decide)]
  norm_num [goodstein, h₂, h₃, h₄, h₅]

theorem initial_four : goodstein 6 4 = 46655 := first_values.2.2.2

theorem early_pos {j : ℕ} (hj : j < 4) : goodstein 6 j ≠ 0 := by
  have h₀ : goodstein 6 0 = 6 := rfl
  interval_cases j <;> norm_num [first_values.1, first_values.2.1, first_values.2.2.1, h₀]

theorem iter_gain (f : ℕ → ℕ) (grow : ∀ x, 0 < x → x < f x)
    (n x : ℕ) (hx : 0 < x) : x + n ≤ f^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := grow (f^[n] x) (by omega)
    omega

theorem fg_grow (k x : ℕ) (hx : 0 < x) : x < fastGrow k x := by
  induction k generalizing x with
  | zero => exact Nat.lt_succ_self _
  | succ k ih =>
    change x < (fastGrow k)^[x] x
    have := iter_gain _ ih x x hx
    omega

/-- Evaluate the digits from low to high, iterating one level of the hierarchy per place. -/
def rank (i : ℕ) (ds : List ℕ) (x : ℕ) : ℕ :=
  match ds with
  | [] => x
  | d :: t => rank (i+1) t ((fastGrow i)^[d] x)

def live (ds : List ℕ) : Prop := ∃ d ∈ ds, 0 < d

theorem live_cons (a : ℕ) (t : List ℕ) : live (a :: t) ↔ 0 < a ∨ live t := by
  simp [live, List.mem_cons]

theorem rank_lower (ds : List ℕ) (i x : ℕ) (hx : 0 < x) : x ≤ rank i ds x := by
  induction ds generalizing i x with
  | nil => rfl
  | cons d t ih =>
    have h := iter_gain _ (fg_grow i) d x hx
    exact (by omega : x ≤ (fastGrow i)^[d] x) |>.trans
      (ih (i+1) _ (by omega))

theorem rank_strict (ds : List ℕ) (i x : ℕ) (hx : 0 < x) (hl : live ds) :
    x < rank i ds x := by
  induction ds generalizing i x with
  | nil => simp [live] at hl
  | cons d t ih =>
    rcases (live_cons d t).mp hl with hd | ht
    · have h := iter_gain _ (fg_grow i) d x hx
      exact (by omega : x < (fastGrow i)^[d] x) |>.trans_le
        (rank_lower t (i+1) _ (by omega))
    · have h := iter_gain _ (fg_grow i) d x hx
      exact (by omega : x ≤ (fastGrow i)^[d] x) |>.trans_lt
        (ih (i+1) _ (by omega) ht)

theorem rank_dead (ds : List ℕ) (i x : ℕ) (hl : ¬ live ds) : rank i ds x = x := by
  induction ds generalizing i x with
  | nil => rfl
  | cons d t ih =>
    rw [live_cons, not_or] at hl
    obtain ⟨hz, ht⟩ := hl
    have : d = 0 := by omega
    subst d
    simpa [rank] using ih (i+1) x ht

/-- Subtract one in base `b + 1`. A zero digit becomes `b` and passes the borrow on. -/
def borrow (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | 0 :: t => b :: borrow b t
  | (a+1) :: t => a :: t

theorem borrow_length (b : ℕ) (ds : List ℕ) : (borrow b ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons a t ih => cases a <;> simp [borrow, ih]

theorem borrow_bound (b : ℕ) (ds : List ℕ) (hd : ∀ a ∈ ds, a < b) :
    ∀ a ∈ borrow b ds, a < b+1 := by
  induction ds with
  | nil => simp [borrow]
  | cons d t ih =>
    have ht : ∀ a ∈ t, a < b := fun a ha => hd a (by simp [ha])
    have hh := hd d (by simp)
    cases d with
    | zero => simpa [borrow] using ih ht
    | succ d =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · exact (ht _ ha).trans (Nat.lt_succ_self _)

theorem borrow_value (b : ℕ) (ds : List ℕ) (hl : live ds) :
    Nat.ofDigits (b+1) (borrow b ds) + 1 = Nat.ofDigits (b+1) ds := by
  induction ds with
  | nil => simp [live] at hl
  | cons d t ih =>
    cases d with
    | zero =>
      have ht : live t := by simpa [live_cons] using hl
      have eq := congrArg (fun z : ℕ => (b+1)*z) (ih ht)
      simp only [borrow, Nat.ofDigits_cons] at *
      nlinarith
    | succ d => simp [borrow, Nat.ofDigits_cons, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

theorem value_dead (b : ℕ) (ds : List ℕ) (hl : ¬ live ds) : Nat.ofDigits b ds = 0 := by
  induction ds with
  | nil => rfl
  | cons a t ih =>
    rw [live_cons, not_or] at hl
    obtain ⟨ha,ht⟩ := hl
    have : a = 0 := by omega
    simp [Nat.ofDigits_cons, this, ih ht]

theorem value_live (b : ℕ) (hb : 0 < b) (ds : List ℕ) (hl : live ds) :
    0 < Nat.ofDigits b ds := by
  induction ds with
  | nil => simp [live] at hl
  | cons a t ih =>
    rw [Nat.ofDigits_cons]
    rcases (live_cons a t).mp hl with ha | ht
    · omega
    · have h := Nat.mul_pos hb (ih ht)
      omega

theorem fg_carry (i b : ℕ) :
    (fastGrow i)^[b] (fastGrow i (b+1)) = fastGrow (i+1) (b+1) := by
  change _ = (fastGrow i)^[b+1] (b+1)
  rw [Function.iterate_succ_apply]

/-- A borrow preserves the evaluation when its starting argument advances by one level-i step. -/
theorem rank_borrow (ds : List ℕ) (i b : ℕ) (hl : live ds) :
    rank i (borrow b ds) (fastGrow i (b+1)) = rank i ds (b+1) := by
  induction ds generalizing i with
  | nil => simp [live] at hl
  | cons d t ih =>
    cases d with
    | zero =>
      have ht : live t := by simpa [live_cons] using hl
      simpa only [borrow, rank, fg_carry, Function.iterate_zero_apply] using ih (i+1) ht
    | succ d =>
      simp only [borrow, rank, Function.iterate_succ_apply]

theorem rank_filled (n i b : ℕ) :
    rank i (List.replicate n b) (fastGrow i (b+1)) = fastGrow (i+n) (b+1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, rank, fg_carry, ih, show (i+1)+n = i+(n+1) by omega]

/-- After the fourth transition the value has six digits, padded with zeros as needed.
Their evaluation at the current base plus one stays constant up to the claimed endpoint. -/
theorem walk (n : ℕ) (hn : 7+n ≤ fastGrow 6 6) :
    ∃ ds : List ℕ, ds.length = 6 ∧ (∀ a ∈ ds, a < 6+n) ∧
      goodstein 6 (4+n) = Nat.ofDigits (6+n) ds ∧ rank 0 ds (7+n) = fastGrow 6 6 := by
  induction n with
  | zero =>
    refine ⟨List.replicate 6 5, by simp, ?_, ?_, ?_⟩
    · intro a ha
      simp [List.replicate_succ] at ha
      omega
    · exact initial_four.trans (by decide)
    · exact rank_filled 6 0 5
  | succ n ih =>
    obtain ⟨ds, hlen, hd, hv, hr⟩ := ih (by omega)
    have hl : live ds := by
      by_contra hz
      have := rank_dead ds 0 (7+n) hz
      omega
    refine ⟨borrow (6+n) ds, (borrow_length _ _).trans hlen, ?_, ?_, ?_⟩
    · exact borrow_bound _ _ hd
    · change hereditaryBump (4+n+2) (goodstein 6 (4+n)) - 1 = _
      rw [hv, show 4+n+2 = 6+n by omega, bump_word (by omega) ds (by omega) hd]
      rw [← borrow_value (6+n) ds hl, Nat.add_sub_cancel, Nat.add_assoc]
    · have he := rank_borrow ds 0 (6+n) hl
      change rank 0 (borrow (6+n) ds) ((6+n+1)+1) = rank 0 ds (6+n+1) at he
      rw [show 6+n+1 = 7+n by omega] at he
      exact he.trans hr

theorem outcome : ClaimedOutcome := by
  have hF := fg_grow 6 6 (by decide)
  change FirstZeroAt 6 (fastGrow 6 6 - 3)
  constructor
  · obtain ⟨ds, _, _, hv, hr⟩ := walk (fastGrow 6 6 - 7) (by omega)
    rw [← show 4+(fastGrow 6 6 - 7) = fastGrow 6 6 - 3 by omega, hv]
    apply value_dead
    intro hl
    have := rank_strict ds 0 (7+(fastGrow 6 6 - 7)) (by omega) hl
    omega
  · intro j hj
    by_cases small : j < 4
    · exact early_pos small
    obtain ⟨ds, _, _, hv, hr⟩ := walk (j-4) (by omega)
    rw [← show 4+(j-4) = j by omega, hv]
    apply Nat.ne_of_gt
    apply value_live _ (by omega)
    by_contra hz
    have := rank_dead ds 0 (7+(j-4)) hz
    omega

end GOODSTEIN6

theorem OMA.solution : type_of% @OMA.S_opg_termination_of_the_sixth_goodstein_sequence.main :=
  GOODSTEIN6.outcome
