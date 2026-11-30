import OMAReductions.R_oeis_a119486_R1

-- Proof of oeis-a119486.R1.H1: the first four removals are governed by r_j = (k - 1) % (n - j);
-- the labels removed are expressed through back maps of positions, and every removal order of
-- {3, 4, n - 3, n - 2} contradicts r_0 = r_3 (mod 3) or the parity relation between the r_j.

namespace OMA.A119486H1

open OMA.S_oeis_a119486

/-- One removal step: the circle after removing index `i`. -/
def rot (L : List ℕ) (i : ℕ) : List ℕ := L.drop (i + 1) ++ L.take i

/-- Back map of positions: position `p` of `rot L i` is position `b N i p` of `L`. -/
def b (N i p : ℕ) : ℕ := if p + i + 1 < N then p + i + 1 else p + i + 1 - N

theorem length_rot (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    (rot L i).length = L.length - 1 := by
  simp only [rot, List.length_append, List.length_drop, List.length_take]
  omega

theorem getD_rot (L : List ℕ) (i p : ℕ) (hi : i < L.length) (hp : p < L.length - 1) :
    (rot L i).getD p 0 = L.getD (b L.length i p) 0 := by
  unfold rot b
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : p < L.length - (i + 1)
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop]
    rw [if_pos (by omega)]
    congr 2
    omega
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_take, if_pos (by simp; omega)]
    rw [if_neg (by omega)]
    congr 2
    simp only [List.length_drop]
    omega

theorem getD_range (n q : ℕ) (hq : q < n) : (List.range' 1 n).getD q 0 = q + 1 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_range']
  omega

theorem b_lt (N i p : ℕ) (hi : i < N) (hp : p < N - 1) : b N i p < N := by
  unfold b
  split_ifs <;> omega

theorem elim_succ (k f : ℕ) (L : List ℕ) (h : L ≠ []) :
    elimOrder k (f + 1) L =
      L.getD ((k - 1) % L.length) 0 :: elimOrder k f (rot L ((k - 1) % L.length)) := by
  rw [elimOrder, if_neg h]
  rfl

/-- The congruences forced by `r_j = (k - 1) % (n - j)`. -/
def Good (n r0 r1 r2 r3 : ℕ) : Prop :=
  n % 3 = 0 ∧ r0 % 3 = r3 % 3 ∧ (n % 2 = 0 → r0 % 2 = r2 % 2) ∧ (n % 2 = 1 → r1 % 2 = r3 % 2)

set_option maxHeartbeats 0 in
theorem arith (n r0 r1 r2 r3 : ℕ) (hG : Good n r0 r1 r2 r3) (h9 : 9 ≤ n)
    (h0 : r0 < n) (h1 : r1 < n - 1) (h2 : r2 < n - 2) (h3 : r3 < n - 3)
    (ha0 : r0 + 1 ∈ ({3, 4, n - 3, n - 2} : Finset ℕ))
    (ha1 : b n r0 r1 + 1 ∈ ({3, 4, n - 3, n - 2} : Finset ℕ))
    (ha2 : b n r0 (b (n - 1) r1 r2) + 1 ∈ ({3, 4, n - 3, n - 2} : Finset ℕ))
    (ha3 : b n r0 (b (n - 1) r1 (b (n - 2) r2 r3)) + 1 ∈ ({3, 4, n - 3, n - 2} : Finset ℕ)) :
    False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha0
  rcases ha0 with ha0 | ha0 | ha0 | ha0 <;>
  · generalize hx1 : b n r0 r1 = x1 at ha1 ha2 ha3
    unfold b at hx1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
    split_ifs at hx1 <;> rcases ha1 with ha1 | ha1 | ha1 | ha1 <;> try omega
    all_goals
      generalize hy2 : b (n - 1) r1 r2 = y2 at ha2 ha3
      unfold b at hy2
      generalize hx2 : b n r0 y2 = x2 at ha2
      unfold b at hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha2
      split_ifs at hy2 <;> split_ifs at hx2 <;> rcases ha2 with ha2 | ha2 | ha2 | ha2 <;> try omega
    all_goals
      generalize hz3 : b (n - 2) r2 r3 = z3 at ha3
      unfold b at hz3
      generalize hy3 : b (n - 1) r1 z3 = y3 at ha3
      unfold b at hy3
      generalize hx3 : b n r0 y3 = x3 at ha3
      unfold b at hx3
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha3
      split_ifs at hz3 <;> split_ifs at hy3 <;> split_ifs at hx3 <;>
        rcases ha3 with ha3 | ha3 | ha3 | ha3 <;> (unfold Good at hG; omega)

theorem card_S (n : ℕ) (h9 : 9 ≤ n) : ({3, 4, n - 3, n - 2} : Finset ℕ).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_pair (by omega)]

theorem main_H1 (n : ℕ) (h3 : 3 ∣ n) (h9 : 9 ≤ n) :
    ¬ Generated n {3, 4, n - 3, n - 2} := by
  rintro ⟨k, -, hk⟩
  rw [card_S n h9] at hk
  obtain ⟨L0, hL0⟩ : ∃ L, L = List.range' 1 n := ⟨_, rfl⟩
  rw [← hL0] at hk
  have l0 : L0.length = n := by simp [hL0]
  have r0lt : (k - 1) % n < n := Nat.mod_lt _ (by omega)
  obtain ⟨L1, hL1⟩ : ∃ L, L = rot L0 ((k - 1) % n) := ⟨_, rfl⟩
  have l1 : L1.length = n - 1 := by rw [hL1, length_rot _ _ (by omega), l0]
  have r1lt : (k - 1) % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
  obtain ⟨L2, hL2⟩ : ∃ L, L = rot L1 ((k - 1) % (n - 1)) := ⟨_, rfl⟩
  have l2 : L2.length = n - 2 := by rw [hL2, length_rot _ _ (by omega), l1]; omega
  have r2lt : (k - 1) % (n - 2) < n - 2 := Nat.mod_lt _ (by omega)
  obtain ⟨L3, hL3⟩ : ∃ L, L = rot L2 ((k - 1) % (n - 2)) := ⟨_, rfl⟩
  have l3 : L3.length = n - 3 := by rw [hL3, length_rot _ _ (by omega), l2]; omega
  have r3lt : (k - 1) % (n - 3) < n - 3 := Nat.mod_lt _ (by omega)
  have ne0 : L0 ≠ [] := by intro h; rw [h] at l0; simp at l0; omega
  have ne1 : L1 ≠ [] := by intro h; rw [h] at l1; simp at l1; omega
  have ne2 : L2 ≠ [] := by intro h; rw [h] at l2; simp at l2; omega
  have ne3 : L3 ≠ [] := by intro h; rw [h] at l3; simp at l3; omega
  have g0 : ∀ p, p < n → L0.getD p 0 = p + 1 := fun p hp => by rw [hL0, getD_range n p hp]
  have g1 : ∀ p, p < n - 1 → L1.getD p 0 = b n ((k - 1) % n) p + 1 := by
    intro p hp
    rw [hL1, getD_rot _ _ _ (by omega) (by omega), l0, g0 _ (b_lt _ _ _ r0lt hp)]
  have g2 : ∀ p, p < n - 2 →
      L2.getD p 0 = b n ((k - 1) % n) (b (n - 1) ((k - 1) % (n - 1)) p) + 1 := by
    intro p hp
    rw [hL2, getD_rot _ _ _ (by omega) (by omega), l1, g1 _ (b_lt _ _ _ r1lt (by omega))]
  have g3 : ∀ p, p < n - 3 →
      L3.getD p 0 = b n ((k - 1) % n) (b (n - 1) ((k - 1) % (n - 1))
        (b (n - 2) ((k - 1) % (n - 2)) p)) + 1 := by
    intro p hp
    rw [hL3, getD_rot _ _ _ (by omega) (by omega), l2, g2 _ (b_lt _ _ _ r2lt (by omega))]
  obtain ⟨f, hf⟩ : ∃ f, n = f + 4 := ⟨n - 4, by omega⟩
  have e : elimOrder k n L0 =
      L0.getD ((k - 1) % n) 0 :: L1.getD ((k - 1) % (n - 1)) 0 ::
        L2.getD ((k - 1) % (n - 2)) 0 :: L3.getD ((k - 1) % (n - 3)) 0 ::
          elimOrder k f (rot L3 ((k - 1) % (n - 3))) := by
    conv_lhs => rw [hf]
    rw [elim_succ k (f + 3) L0 ne0, l0, ← hL1, elim_succ k (f + 2) L1 ne1, l1, ← hL2,
      elim_succ k (f + 1) L2 ne2, l2, ← hL3, elim_succ k f L3 ne3, l3]
  rw [e, g0 _ r0lt, g1 _ r1lt, g2 _ r2lt, g3 _ r3lt] at hk
  simp only [List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil] at hk
  refine arith n ((k - 1) % n) ((k - 1) % (n - 1)) ((k - 1) % (n - 2)) ((k - 1) % (n - 3))
    ?_ h9 r0lt r1lt r2lt r3lt ?_ ?_ ?_ ?_
  · refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ h3, Nat.mod_mod_of_dvd _ (by omega : 3 ∣ n - 3)]
    · intro he
      rw [Nat.mod_mod_of_dvd _ (by omega : 2 ∣ n), Nat.mod_mod_of_dvd _ (by omega : 2 ∣ n - 2)]
    · intro he
      rw [Nat.mod_mod_of_dvd _ (by omega : 2 ∣ n - 1), Nat.mod_mod_of_dvd _ (by omega : 2 ∣ n - 3)]
  all_goals rw [← hk]; simp

end OMA.A119486H1

theorem OMA.solution : OMA.R_oeis_a119486_R1.H1 := fun n h3 h9 => OMA.A119486H1.main_H1 n h3 h9
