import OMAReductions.R_oeis_a393032_R1

/-!
# Six representations from square and cube translates

Credit: @bjquinn
Source: https://oeis.org/A393032

We certify six representations for the small block and one prefix per
integer in the first window by kernel reduction. A larger fourth-power
window would propagate this through 10²⁴. Beyond that point a putative
counterexample forces a large set of missing prefixes.
-/

namespace OMA.R_oeis_a393032_R1_H2_R2
open OMA.S_oeis_a393032

/-- One prefix per integer in the fourth-power window. -/
def H1 : Prop :=
  ∀ r : ℕ, 115000000 ≤ r → r ≤ 2000000000 →
    ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2

/-- A quantitative exceptional-set estimate for the same prefix problem.
No restriction is placed on the locations of the missing integers. -/
def H2 : Prop :=
  ∀ t : ℕ, 1250 ≤ t → (∃ k : ℕ, t = 2^k) →
    Set.ncard {r : ℕ | r ≤ (8*t)^6 ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} ≤ 13 * t^4

/-- Attaching a new term preserves the normalization when the first base
is one. The singleton case must be excluded before appending. -/
lemma extend {n b k : ℕ} {L : List (ℕ × ℕ)} (h : Rep n L) (hn : 1 < n)
    (hb : 0 < b) (hk : 1 < k) (ho : ∀ a ∈ L, a.1 < b ∧ k < a.2) :
    Rep (n + b^k) (L ++ [(b,k)]) := by
  obtain ⟨hne, hp, hpos, hs, _, hnorm⟩ := h
  refine ⟨by simp, List.pairwise_append.mpr ⟨hp, by simp, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ho a ha
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hpos a ha
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨hb, hk⟩
  · simp [hs]
  · intro x hx
    have he := congrArg List.length hx
    simp at he
    contradiction
  · intro x c M he
    cases L with
    | nil => contradiction
    | cons a L =>
      cases L with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        rw [he.1] at hs
        simp at hs
        omega
      | cons d L =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact hnorm x c L (by rw [he.1, he.2.1])

lemma six {n : ℕ} (f : Fin 6 → List (ℕ × ℕ)) (hf : Function.Injective f)
    (hr : ∀ i, Rep n (f i)) : ways n ≠ 5 := by
  intro h
  unfold ways at h
  have ht : {L | Rep n L}.Finite := Set.finite_of_ncard_pos (by omega)
  have hs : Set.range f ⊆ {L | Rep n L} := by
    rintro _ ⟨i, rfl⟩
    exact hr i
  have hi := Set.ncard_le_ncard hs ht
  rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin] at hi
  omega

/-- A largest feasible translate, with no real-root estimates. -/
lemma floor_pow (n k : ℕ) (hk : 0 < k) :
    ∃ b : ℕ, b^k ≤ n ∧ n < (b+1)^k := by
  let P := fun b : ℕ => b^k ≤ n
  let b := Nat.findGreatest P n
  have hb : P b := Nat.findGreatest_spec (m := 0) (Nat.zero_le n)
    (by simp [P, Nat.zero_pow hk])
  refine ⟨b, hb, ?_⟩
  by_contra! h
  have hle := le_trans (Nat.le_pow hk) h
  exact Nat.findGreatest_is_greatest (P := P) (k := b+1) (by exact Nat.lt_succ_self b) hle h

lemma end_eq {α : Type} {L M : List α} {x y : α}
    (he : L ++ [x] = M ++ [y]) : x = y := by
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  have ha := List.append_inj_right he (by omega)
  exact (List.cons.inj ha).1

/-- Bit zero represents an empty sum. Bit one represents a leading one,
whose exponent is chosen only when the first larger base is attached. -/
lemma start_bit {n : ℕ} (h : Nat.testBit 3 n = true) : n ≤ 1 := by
  have hh := Nat.testBit_two_pow_sub_one 2 n
  change Nat.testBit 3 n = decide (n < 2) at hh
  rw [h, eq_comm, decide_eq_true_eq] at hh
  omega

lemma bit_window {a l w n : ℕ} (h : a >>> l = (1 <<< w) - 1)
    (hl : l ≤ n) (hu : n < l+w) : a.testBit n = true := by
  have he := congrArg (fun x : ℕ => x.testBit (n-l)) h
  change (a >>> l).testBit (n-l) = Nat.testBit ((1 <<< w)-1) (n-l) at he
  rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hl, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, decide_eq_true (show n-l < w by omega)] at he
  exact he

/-- One transition, including both cases involving the empty prefix. -/
lemma place {r b e : ℕ} (hb : 2 ≤ b) (he : 2 ≤ e)
    (h : r ≤ 1 ∨ ∃ L, Rep r L ∧ ∀ a ∈ L, a.1 < b ∧ e < a.2) :
    ∃ L, Rep (r + b^e) (L ++ [(b,e)]) ∧
      ∀ a ∈ L ++ [(b,e)], a.1 ≤ b ∧ e ≤ a.2 := by
  by_cases hr : r ≤ 1
  · interval_cases r
    · refine ⟨[], ?_, ?_⟩
      · simp [OMA.S_oeis_a393032.Rep, show 0 < b by omega, show 1 < e by omega, show b ≠ 1 by omega]
      · simp
    · refine ⟨[(1,e+1)], ?_, ?_⟩
      · simp [OMA.S_oeis_a393032.Rep, show 0 < b by omega, show 1 < b by omega, show 1 < e by omega,
          show 1 < e+1 by omega]
        intro x a z M hx _ hz _
        omega
      · simp [show 1 ≤ b by omega]
  obtain ⟨L,hL,hB⟩ := h.resolve_left hr
  refine ⟨L, extend hL (by omega) (by omega) he hB, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact ⟨(hB a ha).1.le, (hB a ha).2.le⟩
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨le_rfl,le_rfl⟩

/- Rows use bases through i+1 and exponents at least 20-j.
Either skip the base, skip the exponent, or take their common corner.
Only soundness of set bits is needed. -/
set_option maxHeartbeats 1400000 in
lemma prefix_bits (F : ℕ → ℕ → ℕ)
    (h0 : ∀ j, F 0 j = 3) (h1 : ∀ i, F (i+1) 0 = 3)
    (step : ∀ i j, F (i+1) (j+1) =
      let v := (i+2)^(19-j)
      if v ≤ 12500000 then F i (j+1) ||| F (i+1) j |||
        (((F i j) <<< v) &&& ((1 <<< 12500001)-1)) else F i (j+1)) :
    ∀ i j : ℕ, j ≤ 17 → ∀ n : ℕ, (F i j).testBit n = true →
      n ≤ 1 ∨ ∃ L, Rep n L ∧ ∀ a ∈ L, a.1 ≤ i+1 ∧ 20-j ≤ a.2 := by
  intro i
  induction i with
  | zero =>
    intro j _ n hn
    rw [h0] at hn
    exact Or.inl (start_bit hn)
  | succ i ih =>
    intro j
    induction j with
    | zero =>
      intro _ n hn
      rw [h1] at hn
      exact Or.inl (start_bit hn)
    | succ j jh =>
      intro hj n hn
      have skip (hh : (F i (j+1)).testBit n = true) :
          n ≤ 1 ∨ ∃ L, Rep n L ∧ ∀ a ∈ L, a.1 ≤ i+1+1 ∧ 20-(j+1) ≤ a.2 := by
        rcases ih _ hj n hh with h | ⟨L, hL, hB⟩
        · exact Or.inl h
        exact Or.inr ⟨L,hL,fun a ha => ⟨Nat.le_succ_of_le (hB a ha).1,(hB a ha).2⟩⟩
      rw [step] at hn
      dsimp only at hn
      split at hn
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
          Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
          decide_eq_true_eq] at hn
        rcases hn with (h|h) | ⟨⟨hle, h⟩,_⟩
        · exact skip h
        · rcases jh (by omega) n h with h' | ⟨L,hL,hB⟩
          · exact Or.inl h'
          exact Or.inr ⟨L,hL,fun a ha => ⟨(hB a ha).1, by have := (hB a ha).2; omega⟩⟩
        · have old := ih j (by omega) _ h
          have input : n - (i+2)^(19-j) ≤ 1 ∨
              ∃ L, Rep (n - (i+2)^(19-j)) L ∧ ∀ a ∈ L, a.1 < i+2 ∧ 19-j < a.2 := by
            rcases old with h' | ⟨L,hL,hB⟩
            · exact Or.inl h'
            exact Or.inr ⟨L,hL,fun a ha => by have := hB a ha; omega⟩
          obtain ⟨L,hL,hB⟩ := place (by omega) (by omega) input
          rw [Nat.sub_add_cancel hle] at hL
          exact Or.inr ⟨_,hL,fun a ha => by have := hB a ha; omega⟩
      · exact skip hn

/-- T i h is a lower certificate for h+1 different final squares of
bases through i+1. Inserting the new base cannot create a duplicate. -/
lemma square_bits (F T : ℕ → ℕ → ℕ)
    (sound : ∀ i n : ℕ, (F i 17).testBit n = true →
      n ≤ 1 ∨ ∃ L, Rep n L ∧ ∀ a ∈ L, a.1 ≤ i+1 ∧ 3 ≤ a.2)
    (start : ∀ h, T 0 h = 0)
    (step : ∀ i h, T (i+1) h =
      let S := ((F (min i 64) 17 &&& ((1 <<< 257156)-1)) <<< ((i+2)^2)) &&& ((1 <<< 257156)-1)
      T i h ||| (if h = 0 then S else S &&& T i (h-1))) :
    ∀ i h n : ℕ, (T i h).testBit n = true →
      ∃ s : Finset ℕ, s.card = h+1 ∧
        ∀ b ∈ s, b ≤ i+1 ∧ ∃ L, Rep n (L ++ [(b,2)]) := by
  intro i
  induction i with
  | zero =>
    intro h n hn
    simp [start] at hn
  | succ i ih =>
    intro h n hn
    rw [step] at hn
    dsimp only at hn
    rw [Nat.testBit_or, Bool.or_eq_true] at hn
    rcases hn with ht|ht
    · obtain ⟨s,hs,hb⟩ := ih h n ht
      exact ⟨s, hs, fun b hmem => ⟨Nat.le_succ_of_le (hb b hmem).1, (hb b hmem).2⟩⟩
    have placed (hn' : (((F (min i 64) 17 &&& ((1 <<< 257156)-1)) <<< ((i+2)^2)) &&& ((1 <<< 257156)-1)).testBit n = true) :
        ∃ L, Rep n (L ++ [(i+2,2)]) := by
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at hn'
      have hbit := hn'.1.2
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      have hold := sound (min i 64) _ hbit.1
      have input : n - (i+2)^2 ≤ 1 ∨ ∃ L, Rep (n - (i+2)^2) L ∧
          ∀ a ∈ L, a.1 < i+2 ∧ 2 < a.2 := by
        rcases hold with h' | ⟨L,hL,hB⟩
        · exact Or.inl h'
        exact Or.inr ⟨L,hL,fun a ha => by have := hB a ha; omega⟩
      obtain ⟨L,hL,_⟩ := place (by omega) (by omega) input
      rw [Nat.sub_add_cancel hn'.1.1] at hL
      exact ⟨L,hL⟩
    cases h with
    | zero =>
      rw [if_pos rfl] at ht
      refine ⟨{i+2}, by simp, ?_⟩
      intro b hb
      obtain rfl := Finset.mem_singleton.mp hb
      exact ⟨le_rfl, placed ht⟩
    | succ h =>
      rw [if_neg (Nat.succ_ne_zero h), Nat.testBit_and, Bool.and_eq_true] at ht
      obtain ⟨s,hs,hb⟩ := ih h n ht.2
      have fresh : i+2 ∉ s := fun hmem => by have := (hb _ hmem).1; omega
      refine ⟨insert (i+2) s, by rw [Finset.card_insert_of_notMem fresh,hs], ?_⟩
      intro b hmem
      rcases Finset.mem_insert.mp hmem with rfl|h'
      · exact ⟨le_rfl, placed ht.1⟩
      exact ⟨Nat.le_succ_of_le (hb b h').1,(hb b h').2⟩

lemma six_of_finset {n : ℕ} (s : Finset ℕ) (hs : s.card = 6)
    (h : ∀ b ∈ s, ∃ L, Rep n (L ++ [(b,2)])) :
    ∃ f : Fin 6 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i) := by
  let g : Fin 6 ≃ ↥s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  have hex (i : Fin 6) := h (g i).val (g i).property
  choose F hF using hex
  refine ⟨fun i => F i ++ [((g i).val, 2)], ?_, hF⟩
  intro i j he
  exact g.injective (Subtype.ext (congrArg Prod.fst (end_eq he)))

/-- Finite form of the normalization test. -/
lemma list_cert (n : ℕ) (A : Fin 6 → List (ℕ × ℕ))
    (h : ∀ i j, A i = A j → i = j)
    (hv : ∀ i, let L := A i
      L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧
      (∀ a ∈ L, 0 < a.1 ∧ 1 < a.2) ∧
      (L.map (fun a => a.1 ^ a.2)).sum = n ∧
      (match L with
      | [] => false
      | [a] => decide (a.1 ≠ 1)
      | a :: b :: _ => decide (a.1 ≠ 1 ∨ a.2 = b.2+1)) = true) :
    ∃ f : Fin 6 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i) := by
  refine ⟨A, fun {i j} => h i j, ?_⟩
  intro i
  obtain ⟨hp,ho,hs,hn⟩ := hv i
  refine ⟨?_, hp, ho, hs, ?_, ?_⟩
  · intro he
    rw [he] at hn
    contradiction
  · intro x he
    rw [he] at hn
    contradiction
  · intro x b M he
    rw [he] at hn
    simp at hn
    exact hn

lemma special (n : ℕ) (h : n = 3135 ∨ n = 3199) :
    ∃ f : Fin 6 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i) := by
  rcases h with rfl|rfl
  · exact list_cert _ (fun i => [
      [(2,7),(3,4),(13,3),(27,2)], [(2,7),(3,5),(10,3),(42,2)],
      [(2,8),(3,6),(5,3),(45,2)], [(2,10),(3,5),(5,4),(7,3),(30,2)],
      [(1,11),(2,10),(4,5),(5,3),(31,2)], [(3,6),(4,4),(5,3),(45,2)]
      ].get i) (by decide +kernel) (by decide +kernel)
  · exact list_cert _ (fun i => [
      [(2,8),(3,3),(54,2)], [(2,8),(3,5),(4,4),(10,3),(38,2)],
      [(2,8),(3,5),(11,3),(37,2)], [(2,9),(3,5),(10,3),(38,2)],
      [(2,10),(3,5),(4,4),(10,3),(26,2)], [(3,5),(4,4),(11,3),(37,2)]
      ].get i) (by decide +kernel) (by decide +kernel)

/- The two small finite tests are kernel computations. Bits for 3135
and 3199 are handled by explicit lists because only five distinct final
squares occur there. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
lemma certified : (
    ∀ n : ℕ, 2880 ≤ n → n < 257156 →
    ∃ f : Fin 6 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i)) ∧
    (∀ r : ℕ, 234656 ≤ r → r ≤ 12500000 →
    ∃ L, Rep r L ∧ ∀ a ∈ L, a.1 ≤ 65 ∧ 3 ≤ a.2) := by
  let F := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 3)
    (fun i prev => Nat.rec (motive := fun _ => ℕ) 3
      (fun j top =>
        let v := (i+2)^(19-j)
        if v ≤ 12500000 then
          prev (j+1) ||| top ||| (((prev j) <<< v) &&& ((1 <<< 12500001)-1))
        else prev (j+1)))
  let T := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun i prev h =>
      let S := ((F (min i 64) 17 &&& ((1 <<< 257156)-1)) <<< ((i+2)^2)) &&& ((1 <<< 257156)-1)
      prev h ||| (if h = 0 then S else S &&& prev (h-1)))
  have verified : ((F 64 17) >>> 234656 = (1 <<< 12265345) - 1) ∧
      ((T 506 5 ||| (1 <<< 3135) ||| (1 <<< 3199)) >>> 2880 = (1 <<< 254276) - 1) := by
    unfold T F
    decide +kernel
  have hF := prefix_bits F (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  constructor
  · intro n hl hu
    have ht := bit_window verified.2 (n := n) hl (by omega)
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
      Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow (n := 3135), Nat.testBit_two_pow (n := 3199),
      decide_eq_true_eq, decide_eq_true_eq] at ht
    rcases ht with (ht|ht)|ht
    · obtain ⟨s,hs,hb⟩ := square_bits F T (fun i => hF i 17 le_rfl) (fun _ => rfl)
        (fun _ _ => rfl) 506 5 n ht
      exact six_of_finset s hs (fun a ha => (hb a ha).2)
    · exact special n (Or.inl ht.symm)
    · exact special n (Or.inr ht.symm)
  · intro n hl hu
    have ht := bit_window verified.1 (n := n) hl (by omega)
    exact (hF 64 17 le_rfl n ht).resolve_left (by omega)

/-- For a prefix window [lo,hi], use the six adjacent squares ending
at floor(sqrt(n-lo)). Their final bases distinguish the six lists. -/
lemma square_window (lo hi B M n : ℕ) (hlo : 1 < lo)
    (hgap : lo + 12 * M + 1 ≤ hi)
    (hw : ∀ r : ℕ, lo ≤ r → r ≤ hi →
      ∃ L, Rep r L ∧ ∀ a ∈ L, a.1 ≤ B ∧ 3 ≤ a.2)
    (hl : lo + (B + 6)^2 ≤ n) (hu : n ≤ M^2) :
    ways n ≠ 5 := by
  obtain ⟨b, hb, hnext⟩ := floor_pow (n - lo) 2 (by decide)
  have hbl : B + 6 ≤ b := by
    by_contra! hh
    have : (b+1)^2 ≤ (B+6)^2 := Nat.pow_le_pow_left hh 2
    omega
  have hbu : b ≤ M := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith [Nat.sub_le n lo]
  have h : ∀ i : Fin 6, ∃ L, Rep n (L ++ [(b - i.val, 2)]) := by
    intro i
    let s := b - i.val
    have hs : B < s := by dsimp [s]; omega
    have hsq := Nat.pow_le_pow_left (show s ≤ b by dsimp [s]; omega) 2
    have hlow : lo ≤ n - s^2 := by omega
    have hhigh : n - s^2 ≤ hi := by
      have hdist : (b+1)^2 ≤ s^2 + 12*b + 1 := by
        have hj : b ≤ s + 5 := by dsimp [s]; omega
        have hsb : s ≤ b := by dsimp [s]; omega
        nlinarith [Nat.mul_le_mul_right (b+s) hj]
      omega
    obtain ⟨L, hL, hbound⟩ := hw _ hlow hhigh
    have he := extend (b := s) (k := 2) hL (by omega) (by omega) (by decide)
      (fun a ha => ⟨lt_of_le_of_lt (hbound a ha).1 hs, (hbound a ha).2⟩)
    rw [Nat.sub_add_cancel (by omega : s^2 ≤ n)] at he
    exact ⟨L, he⟩
  choose F hF using h
  refine six (fun i => F i ++ [(b - i.val, 2)]) ?_ hF
  intro i j h
  have := congrArg Prod.fst (end_eq h)
  simp only at this
  exact Fin.ext (by omega)

/-- A base bound follows from the fourth-power condition alone. -/
lemma power_bound {r B : ℕ} {L : List (ℕ × ℕ)}
    (h : Rep r L) (hp : ∀ a ∈ L, 4 ≤ a.2) (hr : r < B^4) :
    ∀ a ∈ L, a.1 < B := by
  intro a ha
  have hm : a.1 ^ a.2 ∈ L.map (fun x => x.1 ^ x.2) := List.mem_map.mpr ⟨a,ha,rfl⟩
  have hl := List.le_sum_of_mem hm
  rw [h.2.2.2.1] at hl
  exact (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    (lt_of_le_of_lt ((Nat.pow_le_pow_right (h.2.2.1 a ha).1 (hp a ha)).trans hl) hr)

/-- The cubes vanish modulo (4t)³. On the chosen progression the
square difference is 8 times the index difference times an odd factor.
Since t is a power of two, that last factor cancels. -/
lemma separate {t i j x y : ℕ} (ht : ∃ k : ℕ, t = 2^k)
    (hij : i < j) (hj : j < 7*t^3)
    (hs : (4*t*x)^3 + (4*(t^3+i)+1)^2 =
      (4*t*y)^3 + (4*(t^3+j)+1)^2) : False := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij.le
  let q := (2*t^3 + 2*i + d)*2 + 1
  have he : (4*t)^3 * x^3 = (4*t)^3 * y^3 + 8*(d*q) := by
    rw [hd] at hs
    dsimp [q]
    linarith only [hs]
  have hdvd : 8*t^3 ∣ d*q := by
    have hv : (4*t)^3 ∣ 8*(d*q) := (Nat.dvd_add_iff_right (dvd_mul_right _ (y^3))).mpr
      (he ▸ dvd_mul_right _ (x^3))
    rw [show (4*t)^3 = 8*(8*t^3) by ring] at hv
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) hv
  have co : Nat.Coprime (8*t^3) q := by
    have ht2 : Nat.Coprime 2 q := by
      dsimp only [q]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_mul_right_add_right]
      decide
    obtain ⟨k,hk⟩ := ht
    rw [hk, show 8 * (2^k)^3 = 2^(3+k*3) by rw [pow_add, pow_mul]; rfl]
    exact ht2.pow_left _
  have := Nat.le_of_dvd (show 0 < d by omega) (co.dvd_of_dvd_mul_right hdvd)
  omega

lemma scale (n : ℕ) (hn : 10^24 < n) :
    ∃ t : ℕ, 1250 ≤ t ∧ (∃ k : ℕ, t = 2^k) ∧ (4*t)^6 ≤ n ∧ n ≤ (8*t)^6 := by
  obtain ⟨m, h, h'⟩ := floor_pow (n / 4096) 6 (by decide)
  have hm : 2500 ≤ m := by
    by_contra! hlt
    have := Nat.pow_le_pow_left (show m+1 ≤ 2500 by omega) 6
    omega
  let t := 2^m.log2
  have ht : t ≤ m := Nat.log2_self_le (by omega)
  have hi : m < t * 2 := by
    have a := Nat.lt_log2_self (n := m)
    rw [pow_succ] at a
    exact a
  refine ⟨t, by omega, ⟨_,rfl⟩, ?_, ?_⟩
  · have := Nat.pow_le_pow_left ht 6
    rw [mul_pow]
    omega
  · have h₁ : 4*(m+1) ≤ 8*t := by omega
    refine le_trans ?_ (Nat.pow_le_pow_left h₁ 6)
    rw [mul_pow]
    omega

/-- Cubes turn the fourth-power test into a long consecutive window.
The largest single-step cost is bounded by 3 c² + 3 c + 1. -/
lemma cube_window (h : H1) (m : ℕ) (hl : 125000000 ≤ m)
    (hu : m ≤ 13000000000000) :
    ∃ L, Rep m L ∧ ∀ a ∈ L, a.1 ≤ 24000 ∧ 3 ≤ a.2 := by
  obtain ⟨c, hc, hn⟩ := floor_pow (m - 115000000) 3 (by decide)
  have hcl : 211 < c := by
    by_contra! h'
    have := Nat.pow_le_pow_left (show c+1 ≤ 212 by omega) 3
    omega
  have hcu : c ≤ 24000 := by
    by_contra! h'
    have := Nat.pow_le_pow_left (show 24001 ≤ c by omega) 3
    omega
  have hg : (c+1)^3 ≤ c^3 + 1885000000 := by
    nlinarith [Nat.pow_le_pow_left hcu 2]
  obtain ⟨L, hr, hb⟩ := h (m - c^3) (by omega) (by omega)
  have hbase := power_bound hr hb (B := 212) (by omega)
  have hs := extend (b := c) (k := 3) hr (by omega) (by omega) (by decide)
    (fun a ha => ⟨by have := hbase a ha; omega, hb a ha⟩)
  rw [Nat.sub_add_cancel (by omega : c^3 ≤ m)] at hs
  refine ⟨_, hs, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · have := hb a ha
    have := hbase a ha
    omega
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨hcu, le_rfl⟩

/-- Unconditional exclusion from 2880 through one trillion. -/
theorem initial (n : ℕ) (hl : 2880 ≤ n) (hu : n ≤ 1000000000000) : ways n ≠ 5 := by
  obtain ⟨h₁,h₂⟩ := certified
  by_cases ha : n < 257156
  · obtain ⟨f,hf,hr⟩ := h₁ n hl ha
    exact six f hf hr
  exact square_window 234656 12500000 65 1000000 n
    (by decide) (by decide) h₂ (by omega) hu

/-- Only the higher prefix test remains through 10²⁴. -/
theorem finite_bridge (h₃ : H1) (n : ℕ)
    (hl : 2880 ≤ n) (hu : n ≤ 10^24) : ways n ≠ 5 := by
  by_cases hb : n ≤ 1000000000000
  · exact initial n hl hb
  exact square_window 125000000 13000000000000 24000 1000000000000 n
    (by decide) (by decide) (cube_window h₃) (by omega) hu

/-- A fourth-power prefix at a good remainder supplies a representation
whose last two terms can be removed to recover that very remainder. -/
lemma attach_two {r c b : ℕ} {L : List (ℕ × ℕ)} (h : Rep r L)
    (hr : 1 < r) (hc : 0 < c) (hcb : c < b)
    (ho : ∀ a ∈ L, a.1 < c ∧ 4 ≤ a.2) :
    Rep (r + c^3 + b^2) ((L ++ [(c,3)]) ++ [(b,2)]) := by
  have h' := extend (k := 3) h hr hc (by decide) ho
  refine extend h' (by omega) (by omega) (by decide) ?_
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · have := ho a ha
    omega
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨hcb, show 2 < 3 by decide⟩

/- A counterexample in a dyadic block forces at least 14 t⁴ - 5
missing prefixes. No bound on the bases in the prefix is assumed. -/
set_option maxHeartbeats 1800000 in
theorem forced_holes (t n : ℕ) (ht : 1250 ≤ t) (htp : ∃ k : ℕ, t = 2^k)
    (hn : (4*t)^6 ≤ n) (hu : n ≤ (8*t)^6) (bad : ways n = 5) :
    14 * t^4 ≤ Set.ncard {r : ℕ | r ≤ (8*t)^6 ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} + 5 := by
  let E := {r : ℕ | r ≤ (8*t)^6 ∧ ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2}
  let A := {L | Rep n L}
  let f := fun L : List (ℕ × ℕ) => (L.dropLast.dropLast.map (fun a => a.1 ^ a.2)).sum
  have hE : E.Finite := by
    have hs : E ⊆ (↑(Finset.range ((8*t)^6 + 1)) : Set ℕ) :=
      fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le h.1)
    exact (Finset.finite_toSet _).subset hs
  have hA : A.ncard = 5 := bad
  have hf : A.Finite := Set.finite_of_ncard_pos (by omega)
  let I := Fin (7*t^3) × Fin (2*t)
  let b := fun i : I => 4*(t^3+i.1.val)+1
  let c := fun i : I => 4*t*(t+i.2.val)
  let r := fun i : I => n - (c i ^ 3 + b i ^ 2)
  have bounds (i : I) :
      4*t^3 < b i ∧ b i ≤ 32*t^3 ∧ 4*t^2 ≤ c i ∧ c i < 12*t^2 := by
    have hi := i.1.isLt
    have hj : i.2.val < 2*t := i.2.isLt
    dsimp only [b,c]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · nlinarith
    · nlinarith [Nat.mul_lt_mul_of_pos_left hj (by omega : 0 < t)]
  have room (i : I) : c i ^ 3 + b i ^ 2 + 2 ≤ n := by
    obtain ⟨_,h1,_,h2⟩ := bounds i
    have ht6 : t ≤ t^6 := Nat.le_pow (by decide)
    nlinarith [Nat.pow_le_pow_left h1 2, Nat.pow_le_pow_left h2.le 3]
  have inj : Function.Injective r := by
    intro i j hij
    have hi := room i
    have hj := room j
    dsimp only [r] at hij
    have he : c i ^ 3 + b i ^ 2 = c j ^ 3 + b j ^ 2 := by omega
    have hij' : i.1.val = j.1.val := by
      rcases lt_trichotomy i.1.val j.1.val with h|h|h
      · exact False.elim (separate htp h j.1.isLt he)
      · exact h
      · exact False.elim (separate htp h i.1.isLt he.symm)
    have hb : b i = b j := by dsimp only [b]; rw [hij']
    rw [hb] at he
    have hc : c i = c j :=
      (Nat.pow_left_injective (by decide : 3 ≠ 0)) (Nat.add_right_cancel he)
    dsimp only [c] at hc
    have hj' := Nat.mul_left_cancel (by omega : 0 < 4*t) hc
    exact Prod.ext (Fin.ext hij') (Fin.ext (Nat.add_left_cancel hj'))
  have sub : Set.range r ⊆ E ∪ (f '' A) := by
    rintro _ ⟨i,rfl⟩
    have hi := room i
    have hri : r i + c i ^ 3 + b i ^ 2 = n := by dsimp [r]; omega
    by_cases h : ∃ L, Rep (r i) L ∧ ∀ a ∈ L, 4 ≤ a.2
    · obtain ⟨L,hL,ho⟩ := h
      obtain ⟨hb,_,hc,_⟩ := bounds i
      have hbig : n < c i ^ 4 := by
        have hpow : 1024 < t^2 := by nlinarith
        have hmul : 1024*t^6 < t^2*t^6 :=
          Nat.mul_lt_mul_of_pos_right hpow (by positivity)
        have hsmall : (8*t)^6 < (4*t^2)^4 := by
          linarith only [hmul]
        exact lt_of_le_of_lt hu (lt_of_lt_of_le hsmall (Nat.pow_le_pow_left hc 4))
      have hB := power_bound hL ho (show r i < c i ^ 4 by omega)
      have hcb : c i < b i := by
        have := (bounds i).2.2.2
        nlinarith [Nat.mul_le_mul_right (t^2) ht]
      have hh := attach_two (c := c i) (b := b i) hL (by omega) (by omega)
        hcb (fun a ha => ⟨hB a ha, ho a ha⟩)
      rw [hri] at hh
      right
      refine ⟨_, hh, ?_⟩
      dsimp only [f]
      rw [List.dropLast_concat, List.dropLast_concat]
      exact hL.2.2.2.1
    · exact Or.inl ⟨by omega, h⟩
  have hcnt := Set.ncard_le_ncard sub (hE.union (hf.image f))
  have hcard : (Set.range r).ncard = 14 * t^4 := by
    rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
    dsimp only [I]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  rw [hcard] at hcnt
  exact hcnt.trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left ((Set.ncard_image_le hf).trans hA.le) _))

theorem main : H1 → H2 → OMA.R_oeis_a393032_R1.H2 := by
  intro h₁ h₂ n bad
  by_contra! hn
  by_cases hs : n ≤ 10^24
  · exact finite_bridge h₁ n hn hs bad
  obtain ⟨t, ht, hp, hlow, hu⟩ := scale n (by omega)
  have hcnt := forced_holes t n ht hp hlow hu bad
  have hsmall := h₂ t ht hp
  have : t ≤ t^4 := Nat.le_pow (by decide)
  omega

end OMA.R_oeis_a393032_R1_H2_R2
