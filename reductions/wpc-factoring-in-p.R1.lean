import OMAStatements.S_wpc_factoring_in_p

-- Reduction wpc-factoring-in-p.R1 of Can integers be factored in polynomial time on a classical computer?
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wpc_factoring_in_p_R1

open OMA.S_wpc_factoring_in_p (enc IsFactorizationOutput)

/-- Find a single proper divisor on composite inputs below 2^w, with failure
probability at most 1 / (3 * 2^w). The seed budget is shared across queries. -/
def H1 : Prop :=
  ∃ (split : ℕ × ℕ × List Bool → ℕ) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool => enc x.1 ++ enc x.2.1 ++ x.2.2) enc split) ∧
    ∀ w n : ℕ, 2 ≤ n → n < 2 ^ w → ¬ n.Prime →
      3 * 2 ^ w * (Finset.univ.filter (fun r : Fin (q.eval w) → Bool =>
        let d := split (n, w, List.ofFn r)
        ¬ (2 ≤ d ∧ d < n ∧ d ∣ n))).card ≤ 2 ^ (q.eval w)

/-- Compile a verified-divisor recursion to a polynomial-time TM2. The
standard algorithm splits both branches after checking the candidate
divisor. See Menezes, van Oorschot and Vanstone, Handbook of Applied
Cryptography (1996), §3.2, for recursive integer factorization. -/
def H2 : Prop :=
  ∀ split : ℕ × ℕ × List Bool → ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool => enc x.1 ++ enc x.2.1 ++ x.2.2) enc split) →
    ∃ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ (n : ℕ) (seed : List Bool), f (enc n ++ seed) =
        let w := (enc n).length
        ((Nat.rec (motive := fun _ => ℕ → List ℕ) (fun x => [x])
          (fun _ visit x =>
            let d := split (x, w, seed)
            if 2 ≤ d ∧ d < x ∧ d ∣ x then visit d ++ visit (x / d) else [x]) w) n).flatMap enc

theorem lt_two_pow_enc_length (n : ℕ) : n < 2 ^ (enc n).length := by
  apply Nat.size_le.mp
  rw [← Nat.size_eq_bits_len, enc, List.length_append]
  have h (bs : List Bool) :
      (bs.flatMap (fun b => [true, b])).length = bs.length + bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  rw [h]
  omega

/-- The depth bound follows because both children are at most half the parent. -/
theorem factor_tree_correct (split : ℕ → ℕ) (w fuel n : ℕ)
    (hsplit : ∀ x : ℕ, 2 ≤ x → x < 2 ^ w → ¬ x.Prime →
      2 ≤ split x ∧ split x < x ∧ split x ∣ x)
    (hfw : fuel ≤ w) (hn : 2 ≤ n) (hsize : n < 2 ^ fuel) :
    let L := (Nat.rec (motive := fun _ => ℕ → List ℕ) (fun x => [x])
      (fun _ visit x =>
        let d := split x
        if 2 ≤ d ∧ d < x ∧ d ∣ x then visit d ++ visit (x / d) else [x]) fuel) n
    (∀ p ∈ L, Nat.Prime p) ∧ L.prod = n := by
  induction fuel generalizing n with
  | zero =>
    simp only [pow_zero] at hsize
    omega
  | succ fuel ih =>
    dsimp only
    split
    next hd =>
      obtain ⟨hd₂, hdn, hdvd⟩ := hd
      have hmul := Nat.div_mul_cancel hdvd
      have hq₂ : 2 ≤ n / split n := by
        by_contra! h
        have hle := Nat.mul_le_mul_right (split n) (show n / split n ≤ 1 by omega)
        rw [hmul, one_mul] at hle
        omega
      rw [pow_succ] at hsize
      have hdsize : split n < 2 ^ fuel := by
        have hle := Nat.mul_le_mul_right (split n) hq₂
        rw [hmul] at hle
        omega
      have hqsize : n / split n < 2 ^ fuel := by
        have hle := Nat.mul_le_mul_left (n / split n) hd₂
        rw [hmul] at hle
        omega
      obtain ⟨hLp, hLprod⟩ := ih (split n) (by omega) hd₂ hdsize
      obtain ⟨hRp, hRprod⟩ := ih (n / split n) (by omega) hq₂ hqsize
      constructor
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hLp p hp
        · exact hRp p hp
      · rw [List.prod_append, hLprod, hRprod, Nat.mul_comm, hmul]
    next hd =>
      have hp : n.Prime := by
        by_contra hnp
        exact hd (hsplit n hn (hsize.trans_le (Nat.pow_le_pow_right (by omega) hfw)) hnp)
      simpa using hp

open scoped Classical

/-- A finite union bound, scaled by three to avoid rounding the seed count. -/
theorem union_card_bound {α : Type} [DecidableEq α] (w total : ℕ) (bad : Fin (2 ^ w) → Finset α)
    (h : ∀ x, 3 * 2 ^ w * (bad x).card ≤ total) :
    3 * (Finset.univ.biUnion bad).card ≤ total := by
  let limit := total / (3 * 2 ^ w)
  have hlimit (x : Fin (2 ^ w)) : (bad x).card ≤ limit := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    simpa only [Nat.mul_comm (bad x).card] using h x
  have hcard : (Finset.univ.biUnion bad).card ≤ 2 ^ w * limit := by
    simpa only [Finset.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ bad limit (fun x _ => hlimit x)
  calc
    3 * (Finset.univ.biUnion bad).card ≤ 3 * (2 ^ w * limit) :=
      Nat.mul_le_mul_left 3 hcard
    _ = limit * (3 * 2 ^ w) := by ac_rfl
    _ ≤ total := Nat.div_mul_le_self _ _

/-- Subtract the union of all failing seeds from the full seed space. -/
theorem seed_success_bound (w m : ℕ) (bad : Fin (2 ^ w) → Finset (Fin m → Bool))
    (good : (Fin m → Bool) → Prop)
    (hbad : ∀ x, 3 * 2 ^ w * (bad x).card ≤ 2 ^ m)
    (hgood : ∀ r, (∀ x, r ∉ bad x) → good r) :
    (2 / 3 : ℚ) * 2 ^ m ≤ ((Finset.univ.filter good).card : ℚ) := by
  let failures := Finset.univ.biUnion bad
  have hfail : 3 * failures.card ≤ 2 ^ m := union_card_bound w (2 ^ m) bad hbad
  have hcount : (Finset.univ \ failures).card ≤ (Finset.univ.filter good).card := by
    apply Finset.card_le_card
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgood r (fun x hx => ?_)⟩
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hx⟩)
  have htotal : (Finset.univ \ failures).card + failures.card = 2 ^ m := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hsuccess : 2 * 2 ^ m ≤ 3 * (Finset.univ.filter good).card := by omega
  have hsuccessQ : (2 : ℚ) * 2 ^ m ≤ 3 * ((Finset.univ.filter good).card : ℚ) := by
    exact_mod_cast hsuccess
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_wpc_factoring_in_p.main := by
  intro h₁ h₂
  obtain ⟨split, q, htime, hsplit⟩ := h₁
  obtain ⟨f, hftime, hf⟩ := h₂ split htime
  refine ⟨f, q, hftime, ?_⟩
  intro N hN
  let w := (enc N).length
  let m := q.eval w
  let bad (x : Fin (2 ^ w)) : Finset (Fin m → Bool) :=
    if 2 ≤ x.val ∧ ¬ x.val.Prime then
      Finset.univ.filter (fun r =>
        let d := split (x.val, w, List.ofFn r)
        ¬ (2 ≤ d ∧ d < x.val ∧ d ∣ x.val))
    else ∅
  refine seed_success_bound w m bad (fun r => IsFactorizationOutput N (f (enc N ++ List.ofFn r))) ?_ ?_
  · intro x
    by_cases hx : 2 ≤ x.val ∧ ¬ x.val.Prime
    · simpa only [bad, if_pos hx] using hsplit w x.val hx.1 x.isLt hx.2
    · simp [bad, hx]
  · intro r hr
    let d (x : ℕ) := split (x, w, List.ofFn r)
    have hd (x : ℕ) (hx : 2 ≤ x) (hxw : x < 2 ^ w) (hp : ¬ x.Prime) :
        2 ≤ d x ∧ d x < x ∧ d x ∣ x := by
      by_contra hinvalid
      apply hr ⟨x, hxw⟩
      simp only [bad, if_pos (show 2 ≤ x ∧ ¬ x.Prime from ⟨hx, hp⟩)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinvalid⟩
    obtain ⟨hprime, hprod⟩ := factor_tree_correct d w w N hd le_rfl hN (lt_two_pow_enc_length N)
    exact ⟨_, hprime, hprod, hf N (List.ofFn r)⟩

end OMA.R_wpc_factoring_in_p_R1
