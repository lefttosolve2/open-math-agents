import OMAStatements.S_oeis_a179832

open OMA.S_oeis_a179832

namespace OMA.X_oeis_a179832

open SExp

abbrev F := a082358
abbrev P := a057548

def H (t : SExp) : SExp := F (P (F t))

def leaf : SExp := cons nil nil

def row (a b : SExp) : SExp := P (cons a b)

def shape (x y : SExp) : SExp :=
  cons leaf (P (cons (cons x y) (P (cons nil leaf))))

def invariant (t : SExp) : Prop :=
  ∃ x y : SExp, y ≠ nil ∧ t = shape x y

lemma image_ne_nil {t : SExp} (ht : t ≠ nil) : F t ≠ nil := by
  rcases t with _ | ⟨a,b⟩
  · exact (ht rfl).elim
  · rcases a with _ | ⟨c,d⟩
    · simp [F, a082358]
    · cases c <;> simp [F, a082358]

lemma F_size (t : SExp) : (F t).size = t.size := by
  change (a082358 t).size = t.size
  fun_induction a082358 t <;> simp_all only [SExp.size] <;> omega

lemma H_size (t : SExp) : (H t).size = t.size + 1 := by
  simp [H, a057548, F_size, SExp.size]

lemma row_step {a : SExp} (ha : a ≠ nil) (b : SExp) :
    a122237 (row a b) = row (F (P b)) (F a) := by
  cases a
  · exact (ha rfl).elim
  · simp only [a122237, row, a057548, F, a082358]

lemma row_four {a : SExp} (ha : a ≠ nil) (b : SExp) :
    (a122237^[4]) (row a b) = row (H (H a)) (F (F (P (F (F (P b)))))) := by
  have hp (t : SExp) : P t ≠ nil := by simp [a057548]
  rw [show (4 : ℕ) = 1 + (1 + (1 + 1)) by decide]
  simp only [Function.iterate_add_apply, Function.iterate_one]
  rw [row_step ha, row_step (image_ne_nil (hp _)),
    row_step (image_ne_nil (hp _)), row_step (image_ne_nil (hp _))]
  rfl

lemma plant_ne_nil (t : SExp) : P t ≠ nil := by
  simp [a057548]

lemma image_plant_right {t : SExp} (ht : t ≠ nil) :
    ∃ a b : SExp, b ≠ nil ∧ F (P t) = cons a b := by
  cases t with
  | nil => exact (ht rfl).elim
  | cons a b =>
    cases a with
    | nil =>
      exact ⟨nil, F (P b), image_ne_nil (plant_ne_nil b), by simp [F, a057548, a082358]⟩
    | cons c d =>
      exact ⟨F (P b), F (cons c d), image_ne_nil (by simp),
        by simp [F, a057548, a082358]⟩

lemma shape_step {t : SExp} (h : invariant t) : invariant (H (H t)) := by
  obtain ⟨x,y,hy,rfl⟩ := h
  cases y with
  | nil => exact (hy rfl).elim
  | cons y z =>
    let w := F (P (F (F (cons x (cons y z)))))
    have hw : w ≠ nil := image_ne_nil (plant_ne_nil _)
    obtain ⟨u,v,hv,he⟩ := image_plant_right hw
    refine ⟨u,v,hv,?_⟩
    simp only [H, shape, leaf, a057548, F, a082358]
    change cons leaf (P (cons (F (P w)) (P (cons nil leaf)))) = shape u v
    rw [he]
    rfl

def firstBranch (m : ℕ) : SExp := (H^[2 * m]) leaf

lemma branch_succ (m : ℕ) : firstBranch (m + 1) = H (H (firstBranch m)) := by
  unfold firstBranch
  rw [show 2 * (m + 1) = 1 + (1 + 2 * m) by omega]
  simp only [Function.iterate_add_apply, Function.iterate_one]

lemma branch_size (m : ℕ) : (firstBranch m).size = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [branch_succ, H_size, H_size, ih]; omega

lemma branch_ne_nil (m : ℕ) : firstBranch m ≠ nil := by
  intro h
  have hs := branch_size m
  rw [h, SExp.size] at hs
  omega

lemma tree_after (n d : ℕ) (hn : 1 ≤ n) :
    a179756Tree (n + d) = (a122237^[d]) (a179756Tree n) := by
  unfold a179756Tree
  rw [show n + d - 1 = d + (n - 1) by omega, Function.iterate_add_apply]

lemma row_shape (m : ℕ) : ∃ b, a179756Tree (4 * m + 1) = row (firstBranch m) b := by
  induction m with
  | zero => exact ⟨nil, rfl⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨F (F (P (F (F (P b))))), ?_⟩
    rw [show 4 * (m + 1) + 1 = (4 * m + 1) + 4 by omega,
      tree_after _ _ (by omega), hb, row_four (branch_ne_nil m), branch_succ]

lemma bits_length (t : SExp) : t.bits.length = 2 * t.size := by
  induction t with
  | nil => rfl
  | cons a b ha hb =>
    simp only [SExp.bits, List.length_append, List.length_singleton, SExp.size, ha, hb]
    omega

lemma bit_lt_two (t : SExp) : ∀ d ∈ t.bits, d < 2 := by
  induction t with
  | nil => simp [SExp.bits]
  | cons a b ha hb =>
    simp only [SExp.bits, List.mem_append, List.mem_singleton]
    intro d h
    rcases h with ((h | h) | h) | h
    · omega
    · exact ha d h
    · omega
    · exact hb d h

lemma digits_toNat (t : SExp) : (Nat.digits 2 t.toNat).reverse = t.bits := by
  unfold SExp.toNat
  have hd := Nat.digits_ofDigits 2 (by decide) t.bits.reverse
    (fun d hd => bit_lt_two t d (List.mem_reverse.mp hd)) (by
      cases t with
      | nil => simp [SExp.bits]
      | cons a b =>
        intro hn
        simp [SExp.bits])
  rw [hd, List.reverse_reverse]

lemma step_size (t : SExp) : (a122237 t).size = t.size + 1 := by
  simp [a122237, a057548, F_size, SExp.size]

lemma tree_size (n : ℕ) : (a179756Tree (n+1)).size = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tree_after (n+1) 1 (by omega), Function.iterate_one, step_size, ih]

abbrev rowBits (n : ℕ) : List ℕ := (a179756Tree n).bits

lemma rows_prefix_length (r : ℕ) :
    ((List.range' 1 r).flatMap rowBits).length = r * (r + 5) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range'_1_concat, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih, Nat.add_comm 1 r, bits_length, tree_size]
    ring

lemma central_bit (r : ℕ) :
    a179830 (r + 1) = (rowBits (r + 1)).getD r 0 := by
  have hk : (r + 1 + 2) ^ 2 - 8 = (r + 1) + r * (r + 5) := by
    have h : (r + 1 + 2) ^ 2 = ((r + 1) + r * (r + 5)) + 8 := by ring
    omega
  have hsplit :
      List.range' 1 ((r + 1) + r * (r + 5)) =
        List.range' 1 r ++ (r + 1) :: List.range' (r + 2) (r * (r + 5)) := by
    rw [← List.range'_append_1 (s := 1) (m := r + 1), List.range'_1_concat]
    simp [List.append_assoc, Nat.add_comm, Nat.add_left_comm]
  unfold a179830 a179763
  rw [hk, hsplit, List.flatMap_append, List.flatMap_cons]
  simp only [a179757, digits_toNat]
  rw [List.getD_append_right _ _ _ _ (by
    change ((List.range' 1 r).flatMap rowBits).length ≤ (r + 1 + r * (r + 5)) - 1
    rw [rows_prefix_length]
    omega)]
  change ((rowBits (r + 1)) ++ (List.range' (r + 2) (r * (r + 5))).flatMap rowBits).getD
      ((r + 1 + r * (r + 5)) - 1 - ((List.range' 1 r).flatMap rowBits).length) 0 = _
  rw [rows_prefix_length, show (r + 1 + r * (r + 5)) - 1 - r * (r + 5) = r by omega]
  exact List.getD_append _ _ _ _ (by rw [bits_length, tree_size]; omega)

lemma shape_suffix {a : SExp} (h : invariant a) :
    ∃ p : List ℕ, a.bits = p ++ [1, 0, 0, 0] := by
  obtain ⟨x,y,_,rfl⟩ := h
  refine ⟨[1, 1, 0, 0, 1, 1] ++ (cons x y).bits ++ [0, 1, 1, 0], ?_⟩
  simp only [shape, leaf, a057548, SExp.bits, List.append_assoc, List.nil_append]
  rfl

lemma branch_bit {m : ℕ} (h : invariant (firstBranch m)) (b : SExp) :
    (row (firstBranch m) b).bits.getD (4 * m) 0 = 1 := by
  obtain ⟨p,hp⟩ := shape_suffix h
  have hlen : ([1, 1] ++ p).length = 4 * m := by
    have hb := bits_length (firstBranch m)
    rw [branch_size, hp] at hb
    simp only [List.length_append, List.length_cons, List.length_nil] at hb ⊢
    omega
  have hbits : (row (firstBranch m) b).bits =
      ([1, 1] ++ p) ++ ([1, 0, 0, 0, 0] ++ b.bits ++ [0]) := by
    simp only [row, a057548, SExp.bits, List.append_nil, hp, List.append_assoc]
    rfl
  rw [hbits, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
  rfl


-- The fuelled version exposes structural recursion to the kernel for the initial orbit.
def fastF : ℕ → SExp → SExp
  | 0, _ => nil
  | _ + 1, nil => nil
  | k + 1, cons (cons (cons x y) b) c => cons (fastF k (cons b c)) (fastF k (cons x y))
  | k + 1, cons (cons nil b) c => cons nil (fastF k (cons b c))
  | k + 1, cons nil b => cons (fastF k b) nil

lemma fastF_eq (k : ℕ) (t : SExp) (h : t.size ≤ k) : fastF k t = F t := by
  induction k generalizing t with
  | zero =>
    cases t with
    | nil => exact (a082358.eq_1).symm
    | cons a b => simp [SExp.size] at h
  | succ k ih =>
    cases t with
    | nil => simp [fastF, F, a082358]
    | cons a b =>
      cases a with
      | nil =>
        simp only [fastF, F, a082358]
        congr 1
        exact ih b (by simp [SExp.size] at h; omega)
      | cons c d =>
        cases c with
        | nil =>
          simp only [fastF, F, a082358]
          congr 1
          exact ih (cons d b) (by simp only [SExp.size] at h ⊢; omega)
        | cons x y =>
          simp only [fastF, F, a082358]
          congr 1
          · exact ih (cons d b) (by simp only [SExp.size] at h ⊢; omega)
          · exact ih (cons x y) (by simp only [SExp.size] at h ⊢; omega)

def fastBranch : ℕ → SExp
  | 0 => leaf
  | k + 1 => fastF 512 (P (fastF 512 (fastBranch k)))

lemma iterH_size (k : ℕ) : ((H^[k]) leaf).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', H_size, ih]

lemma fastBranch_eq (k : ℕ) (hk : k ≤ 330) : fastBranch k = (H^[k]) leaf := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fastBranch, ih (by omega), fastF_eq, fastF_eq, Function.iterate_succ_apply', H]
    · rw [iterH_size]
      omega
    · rw [fastF_eq 512 _ (by rw [iterH_size]; omega)]
      simp only [a057548, SExp.size, F_size, iterH_size]
      omega

def checkShape : SExp → Bool
  | cons (cons nil nil) (cons (cons (cons _ (cons _ _)) (cons (cons nil (cons nil nil)) nil)) nil) =>
    true
  | _ => false

lemma checkShape_sound {t : SExp} (ht : checkShape t = true) : invariant t := by
  fun_cases checkShape t <;> simp only [checkShape, Bool.false_eq_true] at ht
  exact ⟨_, _, by simp, rfl⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma check_base : checkShape (fastBranch 330) = true := by
  rfl

lemma invariant_base : invariant (firstBranch 165) := by
  have hc := check_base
  rw [fastBranch_eq _ (by decide : 330 ≤ 330)] at hc
  exact checkShape_sound hc

lemma invariant_from (m : ℕ) (hm : 165 ≤ m) : invariant (firstBranch m) := by
  induction m, hm using Nat.le_induction with
  | base => exact invariant_base
  | succ m _ ih => exact branch_succ m ▸ shape_step ih

end OMA.X_oeis_a179832

open OMA.X_oeis_a179832

theorem OMA.solution : type_of% @OMA.S_oeis_a179832.main := by
  intro m hm
  refine ⟨by omega, ?_⟩
  unfold a179831
  rw [central_bit]
  obtain ⟨b,hb⟩ := row_shape m
  change (a179756Tree (4 * m + 1)).bits.getD (4 * m) 0 = 1
  rw [hb]
  exact branch_bit (invariant_from m hm) b
