import OMAStatements.S_oeis_a355118

namespace OMA.A355118Proof
open OMA.S_oeis_a355118

private theorem join_eq (a b c d : ℕ) :
    joinCode a b = joinCode c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [joinCode, Nat.add_right_cancel_iff, Nat.pair_eq_pair]
  rcases le_total a b with h | h <;> rcases le_total c d with k | k <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, k] <;> omega

private theorem code_iso (u v : Tree) : shapeCode u = shapeCode v ↔ Iso u v := by
  constructor
  · induction u generalizing v with
    | leaf =>
      cases v with
      | leaf => exact fun _ => .leaf
      | node c d => simp [shapeCode, joinCode]
    | node a b ia ib =>
      cases v with
      | leaf => simp [shapeCode, joinCode]
      | node c d =>
        intro h
        rcases (join_eq ..).mp h with ⟨h₁, h₂⟩ | ⟨h₁,h₂⟩
        · exact .aligned (ia c h₁) (ib d h₂)
        · exact .crossed (ia d h₁) (ib c h₂)
  · intro h
    induction h with
    | leaf => rfl
    | aligned _ _ ia ib => exact (join_eq ..).mpr (Or.inl ⟨ia, ib⟩)
    | crossed _ _ ia ib => exact (join_eq ..).mpr (Or.inr ⟨ia, ib⟩)

private theorem mem_pairs {A B : Finset ℕ} {x : ℕ} :
    x ∈ pairs A B ↔ ∃ a ∈ A, ∃ b ∈ B, joinCode a b = x := by
  simp [pairs, Finset.mem_image, Prod.exists]
  aesop

private theorem cut_codes (t : Tree) (x : ℕ) :
    x ∈ restrictions t ↔ ∃ u, Cut t u ∧ shapeCode u = x := by
  induction t generalizing x with
  | leaf =>
    constructor
    · intro h
      exact ⟨.leaf, .stop _, by simpa [restrictions, shapeCode, eq_comm] using h⟩
    · rintro ⟨u, h, rfl⟩
      cases h
      simp [restrictions, shapeCode]
  | node a b ia ib =>
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨.leaf, .stop _, rfl⟩
      · obtain ⟨c, hc, d, hd, rfl⟩ := mem_pairs.mp h
        obtain ⟨u, hu, rfl⟩ := (ia c).mp hc
        obtain ⟨v, hv, rfl⟩ := (ib d).mp hd
        exact ⟨.node u v, .branches hu hv, rfl⟩
    · rintro ⟨u, h, rfl⟩
      cases h with
      | stop => exact Finset.mem_insert_self _ _
      | branches hu hv =>
        exact Finset.mem_insert_of_mem (mem_pairs.mpr
          ⟨_, (ia _).mpr ⟨_, hu, rfl⟩, _, (ib _).mpr ⟨_, hv, rfl⟩, rfl⟩)

private theorem leaf_pos (t : Tree) : 0 < leaves t := by
  induction t <;> simp_all [leaves]

private theorem mem_zero (t : Tree) : 0 ∈ restrictions t :=
  (cut_codes t 0).mpr ⟨.leaf, .stop _, rfl⟩

private theorem mem_join {a b : Tree} {i j : ℕ}
    (hi : i ∈ restrictions a) (hj : j ∈ restrictions b) :
    joinCode i j ∈ restrictions (.node a b) :=
  Finset.mem_insert_of_mem (mem_pairs.mpr ⟨i, hi, j, hj, rfl⟩)

private theorem mem_one (t : Tree) (h : 2 ≤ leaves t) : 1 ∈ restrictions t := by
  cases t with
  | leaf => simp [leaves] at h
  | node a b => exact mem_join (mem_zero a) (mem_zero b)

private theorem mem_two (t : Tree) (h : 3 ≤ leaves t) : 2 ∈ restrictions t := by
  cases t with
  | leaf => simp [leaves] at h
  | node a b =>
    change 3 ≤ leaves a + leaves b at h
    by_cases ha : 2 ≤ leaves a
    · exact mem_join (mem_one a ha) (mem_zero b)
    · exact mem_join (mem_zero a) (mem_one b (by omega))

private theorem card_restrictions (t : Tree) :
    (restrictions t).card = configurations t + 1 :=
  (Finset.card_erase_add_one (mem_zero t)).symm

private theorem config_node (a b : Tree) :
    configurations (.node a b) = (pairs (restrictions a) (restrictions b)).card := by
  have h : 0 ∉ pairs (restrictions a) (restrictions b) := by
    simp [mem_pairs, joinCode]
  simp [configurations, restrictions, h]

-- Drop a descending pair exactly when its swapped pair is available.
private def descending (A B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter (fun p => p.2 < p.1 ∧ p.2 ∈ A ∧ p.1 ∈ B)

private theorem card_pairs (A B : Finset ℕ) :
    (pairs A B).card = A.card * B.card - (descending A B).card := by
  classical
  let f := fun p : ℕ × ℕ => joinCode p.1 p.2
  have hm (a b : ℕ) : (a,b) ∈ (A ×ˢ B) \ descending A B ↔
      a ∈ A ∧ b ∈ B ∧ ¬ (b < a ∧ b ∈ A ∧ a ∈ B) := by
    simp [descending, and_assoc]
    aesop
  have he : pairs A B = ((A ×ˢ B) \ descending A B).image f := by
    ext x
    simp only [mem_pairs, Finset.mem_image, Prod.exists, hm, f]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      by_cases h : b < a ∧ b ∈ A ∧ a ∈ B
      · exact ⟨b, a, ⟨h.2.1,h.2.2, fun hh => by omega⟩,
          (join_eq ..).mpr (Or.inr ⟨rfl,rfl⟩)⟩
      · exact ⟨a,b,⟨ha,hb,h⟩,rfl⟩
    · rintro ⟨a,b,⟨ha,hb,_⟩,h⟩
      exact ⟨a,ha,b,hb,h⟩
  rw [he, Finset.card_image_iff.mpr ?_, Finset.card_sdiff_of_subset (show descending A B ⊆ A ×ˢ B from Finset.filter_subset ..),
    Finset.card_product]
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hb h
  rw [Finset.mem_coe, hm] at ha hb
  rcases (join_eq ..).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · have : a = b := by
      have h₁ : ¬ b < a := fun h => ha.2.2 ⟨h,hb.1,hb.2.1⟩
      have h₂ : ¬ a < b := fun h => hb.2.2 ⟨h,ha.1,ha.2.1⟩
      omega
    simp [this]

private theorem loss_bound (a b : Tree) :
    overlapLoss (leaves a) (leaves b) ≤ (descending (restrictions a) (restrictions b)).card := by
  unfold overlapLoss
  split
  · rename_i h
    let S : Finset (ℕ × ℕ) := {(1,0),(2,0),(2,1)}
    have hs : S ⊆ descending (restrictions a) (restrictions b) := by
      intro p hp
      have ha := mem_one a (by omega : 2 ≤ leaves a)
      have hb := mem_one b (by omega : 2 ≤ leaves b)
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp [descending, mem_zero, ha, hb, mem_two a h.1, mem_two b h.2]
    exact (show S.card = 3 by decide) ▸ Finset.card_le_card hs
  · split
    · rename_i h
      apply Finset.card_pos.mpr
      exact ⟨(1,0), by simp [descending, mem_zero, mem_one a h.1, mem_one b h.2]⟩
    · exact Nat.zero_le _

private theorem node_bound (a b : Tree) :
    configurations (.node a b) ≤
      (configurations a + 1) * (configurations b + 1) - overlapLoss (leaves a) (leaves b) := by
  rw [config_node, card_pairs, card_restrictions, card_restrictions]
  exact Nat.sub_le_sub_left (loss_bound a b) _

private theorem seq_step (n : ℕ) (h : 9 ≤ n) : maxSeq (n + 3) = 3 * maxSeq n := by
  simp only [maxSeq, if_neg (show ¬ n < 9 by omega), if_neg (show ¬ n + 3 < 9 by omega),
    show (n + 3) % 3 = n % 3 by omega,
    show (n + 3) / 3 - 3 = n / 3 - 3 + 1 by omega, pow_succ]
  ring

private theorem loss_small (i j : ℕ) : overlapLoss i j ≤ maxSeq j + 1 := by
  by_cases h : 3 ≤ j
  · have hj : 2 ≤ maxSeq j := by
      by_cases hj : j < 9
      · interval_cases j <;> decide
      · have hp : 0 < (3 : ℕ) ^ (j / 3 - 3) := by positivity
        rw [maxSeq, if_neg hj]
        calc
          2 ≤ 23 * 1 := by decide
          _ ≤ _ := Nat.mul_le_mul (by omega) hp
    unfold overlapLoss
    split <;> (try split) <;> omega
  · unfold overlapLoss
    split <;> (try split) <;> omega

private theorem loss_comm (i j : ℕ) : overlapLoss i j = overlapLoss j i := by
  simp [overlapLoss, and_comm]

private theorem seq_split (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (maxSeq i + 1) * (maxSeq j + 1) - overlapLoss i j ≤ maxSeq (i + j) := by
  have small : ∀ a b : Fin 12, 0 < (a : ℕ) → 0 < (b : ℕ) →
      (maxSeq a + 1) * (maxSeq b + 1) - overlapLoss a b ≤ maxSeq ((a : ℕ) + b) := by
    decide
  -- Increasing one large branch by three scales its maximum by three.
  -- The two saved copies of the other factor cover the scaled overlap loss.
  have lift (a b : ℕ) (ha : 9 ≤ a)
      (h : (maxSeq a + 1) * (maxSeq b + 1) - overlapLoss a b ≤ maxSeq (a + b)) :
      (maxSeq (a + 3) + 1) * (maxSeq b + 1) - overlapLoss (a + 3) b ≤
        maxSeq (a + 3 + b) := by
    have hl : overlapLoss (a + 3) b = overlapLoss a b := by
      simp [overlapLoss, show 3 ≤ a + 3 by omega, show 2 ≤ a + 3 by omega,
        show 3 ≤ a by omega, show 2 ≤ a by omega]
    rw [show a + 3 + b = a + b + 3 by omega, seq_step (a + b) (by omega), seq_step a ha, hl]
    have hb := loss_small a b
    have he : (3 * maxSeq a + 1) * (maxSeq b + 1) + 2 * (maxSeq b + 1) =
        3 * ((maxSeq a + 1) * (maxSeq b + 1)) := by ring
    omega
  induction n : i + j using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    subst n
    by_cases h₁ : i < 12
    · by_cases h₂ : j < 12
      · exact small ⟨i,h₁⟩ ⟨j,h₂⟩ hi hj
      · have H := ih (i + (j - 3)) (by omega) i (j - 3) hi (by omega) rfl
        rw [mul_comm, loss_comm i, Nat.add_comm i] at H ⊢
        have e := lift (j - 3) i (by omega) H
        simpa only [show j - 3 + 3 = j by omega] using e
    · have H := ih (i - 3 + j) (by omega) (i - 3) j (by omega) hj rfl
      have e := lift (i - 3) j (by omega) H
      simpa only [show i - 3 + 3 = i by omega] using e

private theorem config_bound (t : Tree) : configurations t ≤ maxSeq (leaves t) := by
  induction t with
  | leaf => decide
  | node a b ha hb =>
    exact (node_bound a b).trans
      ((Nat.sub_le_sub_right (Nat.mul_le_mul (by omega) (by omega)) _).trans
        (seq_split _ _ (leaf_pos a) (leaf_pos b)))

private def two : Tree := .node .leaf .leaf
private def three : Tree := .node .leaf two

private theorem three_restrictions : restrictions three = {0,1,2} := by decide

private theorem extend (t : Tree) (h : 3 ≤ leaves t) :
    configurations (.node three t) = 3 * configurations t := by
  have hd : descending (restrictions three) (restrictions t) = {(1,0),(2,0),(2,1)} := by
    ext ⟨a,b⟩
    simp only [descending, Finset.mem_filter, Finset.mem_product, three_restrictions,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · omega
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
        simp [mem_zero, mem_one t (by omega : 2 ≤ leaves t), mem_two t h]
  rw [config_node, card_pairs, hd, card_restrictions t,
    show (restrictions three).card = 3 by decide,
    show ({(1,0),(2,0),(2,1)} : Finset (ℕ × ℕ)).card = 3 by decide]
  omega

private def w4 : Tree := .node .leaf three
private def w5 : Tree := .node two three
private def w6 : Tree := .node two w4
private def w7 : Tree := .node two w5
private def w8 : Tree := .node three w5
private def w9 : Tree := .node two w7
private def w10 : Tree := .node three w7
private def w11 : Tree := .node two w9

private theorem exists_max (n : ℕ) (hn : 0 < n) :
    ∃ t, leaves t = n ∧ configurations t = maxSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 12
    · interval_cases n
      · exact ⟨.leaf, by decide, by decide⟩
      · exact ⟨two, by decide, by decide⟩
      · exact ⟨three, by decide, by decide⟩
      · exact ⟨w4, by decide, by decide⟩
      · exact ⟨w5, by decide, by decide⟩
      · exact ⟨w6, by decide, by decide⟩
      · exact ⟨w7, by decide, by decide⟩
      · exact ⟨w8, by decide, by decide⟩
      · exact ⟨w9, by decide, by decide⟩
      · exact ⟨w10, by decide, by decide⟩
      · exact ⟨w11, by decide, by decide⟩
    · obtain ⟨t, ht, hc⟩ := ih (n - 3) (by omega) (by omega)
      refine ⟨.node three t, ?_, ?_⟩
      · change 3 + leaves t = n
        omega
      · rw [extend t (by omega), hc, ← seq_step _ (by omega), show n - 3 + 3 = n by omega]

private theorem closed_form (n : ℕ) (h : 2 ≤ n) :
    maxSeq n = (2*(n%3)^2+8*(n%3)+23)*3^(n/3)/27 := by
  by_cases hn : n < 9
  · interval_cases n <;> decide
  · rw [maxSeq, if_neg hn, show n / 3 = n / 3 - 3 + 3 by omega, pow_add]
    simp only [show (3 : ℕ) ^ 3 = 27 by decide, ← mul_assoc]
    rw [Nat.mul_div_cancel _ (by decide : 0 < 27)]
    congr 1
    ring

private theorem growth (n : ℕ) (h : 9 ≤ n) :
    3^n ≤ 2*(maxSeq n)^3 ∧ (maxSeq n)^3 ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 12
    · interval_cases n <;> decide
    · obtain ⟨h₁,h₂⟩ := ih (n - 3) (by omega) (by omega)
      have hn' : n - 3 + 3 = n := by omega
      rw [← hn', seq_step _ (by omega), pow_add, mul_pow]
      norm_num
      constructor <;> linarith

end OMA.A355118Proof

open OMA.A355118Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a355118.main :=
  ⟨code_iso, cut_codes, fun n hn =>
    ⟨exists_max n hn, by
      rintro k ⟨t, ht, rfl⟩
      simpa only [ht] using config_bound t⟩, closed_form, growth⟩
