import OMAReductions.R_OeisA217703_conjecture_1_R2_H2_R1

-- Reduction OeisA217703.conjecture_1.R2.H2.R1.H2.R1 of step OeisA217703.conjecture_1.R2.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_OeisA217703_conjecture_1_R2_H2_R1_H2_R1

-- The recurrence over ZMod follows @elisemory's proof of the sibling Lucas congruence.

private noncomputable def evalAt (p : ℕ) (x : ZMod p) (n : ℕ) : ZMod p :=
  ((OeisA217703.polyS n).map (Int.castRingHom (ZMod p))).eval x

private theorem evalAt_rec (p : ℕ) (x : ZMod p) (k : ℕ) :
    evalAt p x (k + 2) = (x + 2 * ((k : ZMod p) + 1) * ((k : ZMod p) + 2)) *
      evalAt p x (k + 1) - ((k : ZMod p) + 1) ^ 4 * evalAt p x k := by
  unfold evalAt
  rw [OeisA217703.polyS]
  simp
  ring

/-- The last two recurrence values and the nonvanishing of the earlier positive indices. -/
private def walk (p : ℕ) (x : ZMod p) : ℕ → ZMod p × ZMod p × Bool
  | 0 => (1, x, true)
  | k + 1 =>
    let (a, b, previous) := walk p x k
    (b, (x + 2 * ((k : ZMod p) + 1) * ((k : ZMod p) + 2)) * b -
      ((k : ZMod p) + 1) ^ 4 * a, previous && decide (b ≠ 0))

private theorem walk_values (p : ℕ) (x : ZMod p) (k : ℕ) :
    (walk p x k).1 = evalAt p x k ∧ (walk p x k).2.1 = evalAt p x (k + 1) := by
  induction k with
  | zero => simp [walk, evalAt, OeisA217703.polyS]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change (x + 2 * ((k : ZMod p) + 1) * ((k : ZMod p) + 2)) * (walk p x k).2.1 -
      ((k : ZMod p) + 1) ^ 4 * (walk p x k).1 = evalAt p x (k + 2)
    rw [ih.1, ih.2, evalAt_rec]

private theorem walk_previous {p : ℕ} {x : ZMod p} (k : ℕ) :
    (walk p x k).2.2 = true → ∀ i : ℕ, 0 < i → i ≤ k → evalAt p x i ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro h i hi hki
    change ((walk p x k).2.2 && decide ((walk p x k).2.1 ≠ 0)) = true at h
    obtain ⟨hprev, hlast⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : i = k + 1
    · rw [he, ← (walk_values p x k).2]
      exact of_decide_eq_true hlast
    · exact ih hprev i hi (by omega)

private def safe (p r : ℕ) : Bool :=
  let state := walk p (r : ZMod p) (p - 1)
  state.2.2 && decide (state.2.1 ≠ 0)

private def ValidPrime (x : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ evalAt p (x : ZMod p) p ≠ 0 ∧
    ∀ i : ℕ, i < p → evalAt p (x : ZMod p) i ≠ 0

private theorem safe_sound {p r : ℕ} (hp : p.Prime) (h : safe p r = true) :
    evalAt p (r : ZMod p) p ≠ 0 ∧ ∀ i : ℕ, i < p → evalAt p (r : ZMod p) i ≠ 0 := by
  unfold safe at h
  obtain ⟨hprev, hlast⟩ := Bool.and_eq_true_iff.mp h
  have hindex : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hterminal := (walk_values p (r : ZMod p) (p - 1)).2
  rw [hindex] at hterminal
  refine ⟨?_, ?_⟩
  · rw [← hterminal]
    exact of_decide_eq_true hlast
  intro i hi
  cases i with
  | zero =>
    haveI : Fact p.Prime := ⟨hp⟩
    simp [evalAt, OeisA217703.polyS]
  | succ i => exact walk_previous (p - 1) hprev (i + 1) (by omega) (by omega)

private def RowOK (row : ℕ × ℕ) : Prop :=
  row.1.Prime ∧ ∀ r : Fin row.1, row.2.testBit r.val = true → safe row.1 r.val = true

private instance (row : ℕ × ℕ) : Decidable (RowOK row) := by
  unfold RowOK
  infer_instance

/-- Prime moduli and the masks marking residues with no zero in the first p values. -/
private def rows : List (ℕ × ℕ) := [
  (7, 48),
  (13, 6660),
  (17, 38148),
  (19, 395344),
  (23, 98308),
  (29, 113770496),
  (31, 1077952544),
  (37, 411074576),
  (41, 1683660734736),
  (43, 309255537920),
  (47, 70403121217536),
  (53, 38654709925888),
  (59, 333274147467428368),
  (61, 579385453434635104),
  (67, 360470524117387264),
  (71, 351913161982496),
  (73, 3542639589015437725984),
  (79, 188969385311429077320192),
  (83, 2874154912467812047917076),
  (89, 409281012422363978370386944),
  (97, 104325465117214674768283041796),
  (101, 638973515552341427699740360704),
  (103, 5071552695729268843229857091584),
  (107, 56806758146302982377487014559748),
  (109, 162338512887672253916789109441536),
  (113, 837442151849515492582507031827488),
  (127, 11964675188657856484258398700721816320),
  (131, 1039540059373628178886810115460676224032),
  (137, 2938446710524503653412200167029325433680),
  (139, 8507890428586773152114717807688237989952),
  (149, 11156157410538471429683937043195565158039552),
  (151, 29444294424022454351941604373246786039644160),
  (157, 23025780775784901079587797602532275040466505732),
  (163, 1467301247087868947312383959235395596622582252548),
  (167, 93536205229665445080402465782827208220468069270528),
  (173, 9914827826856078878828577089749555329398844151906304),
  (179, 95840173549737456243857899771548031861828504623514688),
  (193, 55266520741757886962400099232824218237668061990449858560),
  (211, 823383225681073088571209741962260461583017905862908274812158496),
  (223, 7689442823825860516043778620979638202983499696146543898296066310164)
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem checkedRows (row : ℕ × ℕ) (h : row ∈ rows) : RowOK row := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def masked (x : ℤ) (row : ℕ × ℕ) : Bool :=
  row.2.testBit (x % (row.1 : ℤ)).toNat

private theorem fromMask {x : ℤ} (h : rows.any (masked x) = true) : ∃ p, ValidPrime x p := by
  obtain ⟨row, hrow, hmask⟩ := List.any_eq_true.mp h
  obtain ⟨hp, hsafe⟩ := checkedRows row hrow
  let p := row.1
  let r := (x % (p : ℤ)).toNat
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hr0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hpz)
  have hval : (r : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg hr0
  have hrl : (r : ℤ) < (p : ℤ) := hval ▸ Int.emod_lt_of_pos x hpz
  have hr : r < p := by exact_mod_cast hrl
  have heq : (r : ZMod p) = (x : ZMod p) := by
    rw [← Int.cast_natCast]
    exact (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (by rw [hval, Int.emod_emod])
  have hs := safe_sound hp (hsafe ⟨r, hr⟩ hmask)
  rw [heq] at hs
  exact ⟨p, hp, hs⟩

private def coveredBlock (j : ℕ) : Prop :=
  ∀ i : Fin 250, let x := -(4 * (250 * j + i.val + 1) : ℤ)
    x % 3 ≠ 2 → rows.any (masked x) = true

private instance (j : ℕ) : Decidable (coveredBlock j) := by
  unfold coveredBlock
  infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem coveredBlocks : ∀ j : Fin 100, coveredBlock j.val := by
  decide +kernel

private theorem prefixMask {x : ℤ} (hnegative : x < 0) (hsmall : -100000 ≤ x)
    (h4 : 4 ∣ x) (h3 : x % 3 ≠ 2) : rows.any (masked x) = true := by
  obtain ⟨t, ht⟩ := h4
  let index : ℕ := (-t - 1).toNat
  have hidx : (index : ℤ) = -t - 1 := Int.toNat_of_nonneg (by omega)
  have hlim : index < 25000 := by omega
  let j : Fin 100 := ⟨index / 250, by omega⟩
  let i : Fin 250 := ⟨index % 250, by omega⟩
  have hji : 250 * j.val + i.val = index := by dsimp [j, i]; omega
  have heq : -(4 * (250 * (j.val : ℤ) + (i.val : ℤ) + 1)) = x := by
    have hji' : 250 * (j.val : ℤ) + (i.val : ℤ) = (index : ℤ) := by exact_mod_cast hji
    omega
  have h := coveredBlocks j i
  rw [heq] at h
  exact h h3

/-- Uncovered large negative inputs congruent to zero modulo three. -/
def H1 : Prop := ∀ x : ℤ, x < -100000 → 4 ∣ x → x % 3 = 0 →
  rows.any (masked x) = false → ∃ p, ValidPrime x p

/-- Uncovered large negative inputs congruent to one modulo three. -/
def H2 : Prop := ∀ x : ℤ, x < -100000 → 4 ∣ x → x % 3 = 1 →
  rows.any (masked x) = false → ∃ p, ValidPrime x p

theorem main : H1 → H2 → OMA.R_OeisA217703_conjecture_1_R2_H2_R1.H2 := by
  intro h₁ h₂ x hneg h4 h3
  change ∃ p, ValidPrime x p
  by_cases hsmall : -100000 ≤ x
  · exact fromMask (prefixMask hneg hsmall h4 h3)
  cases hm : rows.any (masked x) with
  | true => exact fromMask hm
  | false =>
    by_cases hzero : x % 3 = 0
    · exact h₁ x (by omega) h4 hzero hm
    · exact h₂ x (by omega) h4 (by omega) hm

end OMA.R_OeisA217703_conjecture_1_R2_H2_R1_H2_R1
