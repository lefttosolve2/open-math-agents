import OMAStatements.S_oeis_a179832

/-!
Proof of the A179832 conjecture: every m at least 165 is a position of a one in A179831.

Write F for A082358 and T n for the tree of A179756(n). Then T (n + 1) = cons (F (T n)) nil.
1. Frame: T (4 j + 4) = cons (cons (cons nil (Y j)) (cons (F (Y j)) nil)) nil, where
   Y 0 = (()) and Y (j + 1) = cons (()) (F (F (F (F (Y j))))). Four steps of the map keep this shape.
2. The tree V i = F (F (F (F (F (Y i))))) satisfies V (i + 1) = F (F (F (cons (F (cons (V i) nil)) nil))),
   and once its left branch is the three-node tree L = (() . ((() . ()) . ())), it stays so.
   A kernel computation shows that V 163 has left branch L.
3. Then the word of T (4 j + 5) for j at least 164 has the block 0 1 1 0 1 0 0 0 right after its first
   4 j digits, so its digit number 4 j + 5 is 1, which is A179831(j + 1) = 1.
-/

namespace OMA.P_oeis_a179832

open OMA.S_oeis_a179832
open OMA.S_oeis_a179832.SExp

theorem F_nil : a082358 nil = nil := by
  rw [a082358]

theorem F_one (x y b c : SExp) :
    a082358 (cons (cons (cons x y) b) c) = cons (a082358 (cons b c)) (a082358 (cons x y)) := by
  rw [a082358]

theorem F_two (b c : SExp) : a082358 (cons (cons nil b) c) = cons nil (a082358 (cons b c)) := by
  rw [a082358, F_nil]

theorem F_three (b : SExp) : a082358 (cons nil b) = cons (a082358 b) nil := by
  rw [a082358, F_nil]

theorem size_F_le : ∀ n : ℕ, ∀ s : SExp, s.size ≤ n → (a082358 s).size = s.size := by
  intro n
  induction n with
  | zero =>
    intro s hs
    cases s with
    | nil => rw [F_nil]
    | cons a b => simp [SExp.size] at hs
  | succ n ih =>
    intro s hs
    match s with
    | nil => rw [F_nil]
    | cons nil b =>
      rw [F_three]
      simp only [SExp.size] at hs ⊢
      rw [ih b (by omega)]
      all_goals omega
    | cons (cons nil b) c =>
      rw [F_two]
      simp only [SExp.size] at hs ⊢
      rw [ih (cons b c) (by simp only [SExp.size]; omega)]
      simp only [SExp.size]
      all_goals omega
    | cons (cons (cons x y) b) c =>
      rw [F_one]
      simp only [SExp.size] at hs ⊢
      rw [ih (cons b c) (by simp only [SExp.size]; omega),
        ih (cons x y) (by simp only [SExp.size]; omega)]
      simp only [SExp.size]
      all_goals omega

theorem size_F (s : SExp) : (a082358 s).size = s.size := size_F_le _ s le_rfl

theorem F_ne {s : SExp} (h : s ≠ nil) : a082358 s ≠ nil := by
  intro h'
  have h1 := size_F s
  rw [h'] at h1
  cases s with
  | nil => exact h rfl
  | cons a b => simp [SExp.size] at h1

theorem F_cons (a c : SExp) : ∃ u v, a082358 (cons a c) = cons u v := by
  match h : a082358 (cons a c) with
  | nil => exact absurd h (F_ne (by intro h2; cases h2))
  | cons u v => exact ⟨u, v, rfl⟩

theorem G_one {s : SExp} (h : s ≠ nil) :
    a082358 (cons (cons s nil) nil) = cons (cons nil nil) (a082358 s) := by
  cases s with
  | nil => exact absurd rfl h
  | cons x y => rw [F_one, F_three, F_nil]

/-- The shape of the tree of A179756(4 j + 4). -/
def frame (Z : SExp) : SExp :=
  cons (cons (cons nil Z) (cons (a082358 Z) nil)) nil

def Y : ℕ → SExp
  | 0 => cons nil nil
  | j + 1 => cons (cons nil nil) (a082358 (a082358 (a082358 (a082358 (Y j)))))

theorem Y_ne (j : ℕ) : Y j ≠ nil := by
  cases j with
  | zero => intro h; cases h
  | succ j => intro h; cases h

theorem size_Y (j : ℕ) : (Y j).size = 2 * j + 1 := by
  induction j with
  | zero => simp [Y, SExp.size]
  | succ j ih =>
    simp only [Y, SExp.size, size_F, ih]
    omega

theorem frame_step (Z : SExp) (hZ : Z ≠ nil) :
    a122237 (a122237 (a122237 (a122237 (frame Z)))) =
      frame (cons (cons nil nil) (a082358 (a082358 (a082358 (a082358 Z))))) := by
  have h1 := F_ne hZ
  have h2 := F_ne h1
  have h3 := F_ne h2
  simp only [frame, a122237, a057548, F_one, F_two, F_three, G_one h1, G_one h3]

theorem T_succ (n : ℕ) (hn : 1 ≤ n) : a179756Tree (n + 1) = a122237 (a179756Tree n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [a179756Tree, Nat.add_sub_cancel]
  exact Function.iterate_succ_apply' _ _ _

theorem T_frame (j : ℕ) : a179756Tree (4 * j + 4) = frame (Y j) := by
  induction j with
  | zero =>
    rw [show 4 * 0 + 4 = 3 + 1 by rfl, T_succ 3 (by norm_num), T_succ 2 (by norm_num),
      T_succ 1 (by norm_num)]
    simp only [a179756Tree, Nat.sub_self, Function.iterate_zero, id, a122237, a057548, frame, Y,
      F_one, F_two, F_three, F_nil]
  | succ j ih =>
    rw [show 4 * (j + 1) + 4 = (4 * j + 7) + 1 by ring, T_succ _ (by omega),
      show 4 * j + 7 = (4 * j + 6) + 1 by ring, T_succ _ (by omega),
      show 4 * j + 6 = (4 * j + 5) + 1 by ring, T_succ _ (by omega),
      show 4 * j + 5 = (4 * j + 4) + 1 by ring, T_succ _ (by omega), ih, frame_step _ (Y_ne j)]
    rfl

theorem T_five (j : ℕ) : a179756Tree (4 * j + 5) =
    cons (cons (cons (cons nil nil) (a082358 (a082358 (Y j)))) (cons (a082358 (Y j)) nil)) nil := by
  rw [show 4 * j + 5 = (4 * j + 4) + 1 by ring, T_succ _ (by omega), T_frame]
  have h1 := F_ne (Y_ne j)
  simp only [frame, a122237, a057548, F_one, F_three, G_one h1]

/-- The tree F^5 (Y i). -/
def V (i : ℕ) : SExp :=
  a082358 (a082358 (a082358 (a082358 (a082358 (Y i)))))

theorem V_succ (i : ℕ) :
    V (i + 1) = a082358 (a082358 (a082358 (cons (a082358 (cons (V i) nil)) nil))) := by
  simp only [V, Y, F_two, F_three]

theorem L_step (R : SExp) :
    ∃ R', a082358 (a082358 (a082358 (cons (a082358 (cons
      (cons (cons nil (cons (cons nil nil) nil)) R) nil)) nil))) =
        cons (cons nil (cons (cons nil nil) nil)) R' := by
  obtain ⟨u, v, huv⟩ := F_cons R nil
  refine ⟨a082358 (cons (a082358 (a082358 (cons u v))) nil), ?_⟩
  simp only [F_one, F_two, F_three, F_nil, huv]

/-! A fuelled copy of A082358 that the kernel can evaluate. -/

def Ff : ℕ → SExp → SExp
  | 0, s => s
  | _ + 1, nil => nil
  | n + 1, cons (cons (cons x y) b) c => cons (Ff n (cons b c)) (Ff n (cons x y))
  | n + 1, cons (cons nil b) c => cons nil (Ff n (cons b c))
  | n + 1, cons nil b => cons (Ff n b) nil

theorem Ff_eq : ∀ n : ℕ, ∀ s : SExp, s.size ≤ n → Ff n s = a082358 s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    cases s with
    | nil => rw [F_nil]; rfl
    | cons a b => simp [SExp.size] at hs
  | succ n ih =>
    intro s hs
    match s with
    | nil => rw [F_nil]; rfl
    | cons nil b =>
      rw [F_three]
      simp only [SExp.size] at hs
      simp only [Ff]
      rw [ih b (by omega)]
    | cons (cons nil b) c =>
      rw [F_two]
      simp only [SExp.size] at hs
      simp only [Ff]
      rw [ih (cons b c) (by simp only [SExp.size]; omega)]
    | cons (cons (cons x y) b) c =>
      rw [F_one]
      simp only [SExp.size] at hs
      simp only [Ff]
      rw [ih (cons b c) (by simp only [SExp.size]; omega),
        ih (cons x y) (by simp only [SExp.size]; omega)]

def Yf : ℕ → SExp
  | 0 => cons nil nil
  | j + 1 => cons (cons nil nil) (Ff 400 (Ff 400 (Ff 400 (Ff 400 (Yf j)))))

def Vf (i : ℕ) : SExp :=
  Ff 400 (Ff 400 (Ff 400 (Ff 400 (Ff 400 (Yf i)))))

theorem Ff_eq' (s : SExp) (h : s.size ≤ 400) : Ff 400 s = a082358 s := Ff_eq 400 s h

theorem Yf_eq (j : ℕ) (hj : j ≤ 199) : Yf j = Y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := ih (by omega)
    have hs := size_Y j
    simp only [Yf, Y, e]
    rw [Ff_eq' (Y j) (by rw [hs]; omega),
      Ff_eq' (a082358 (Y j)) (by rw [size_F, hs]; omega),
      Ff_eq' (a082358 (a082358 (Y j))) (by rw [size_F, size_F, hs]; omega),
      Ff_eq' (a082358 (a082358 (a082358 (Y j)))) (by rw [size_F, size_F, size_F, hs]; omega)]

theorem Vf_eq (i : ℕ) (hi : i ≤ 199) : Vf i = V i := by
  have hs := size_Y i
  simp only [Vf, V, Yf_eq i hi]
  rw [Ff_eq' (Y i) (by rw [hs]; omega),
    Ff_eq' (a082358 (Y i)) (by rw [size_F, hs]; omega),
    Ff_eq' (a082358 (a082358 (Y i))) (by rw [size_F, size_F, hs]; omega),
    Ff_eq' (a082358 (a082358 (a082358 (Y i)))) (by rw [size_F, size_F, size_F, hs]; omega),
    Ff_eq' (a082358 (a082358 (a082358 (a082358 (Y i)))))
      (by rw [size_F, size_F, size_F, size_F, hs]; omega)]

def isL : SExp → Bool
  | cons (cons nil (cons (cons nil nil) nil)) _ => true
  | _ => false

theorem isL_spec (s : SExp) (h : isL s = true) :
    ∃ R, s = cons (cons nil (cons (cons nil nil) nil)) R := by
  match s, h with
  | cons (cons nil (cons (cons nil nil) nil)) R, _ => exact ⟨R, rfl⟩

theorem base_check : isL (Vf 163) = true := by
  decide +kernel

theorem V_L (i : ℕ) (hi : 163 ≤ i) : ∃ R, V i = cons (cons nil (cons (cons nil nil) nil)) R := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [← Vf_eq 163 (by norm_num)]
    exact isL_spec _ base_check
  | succ i hi ih =>
    obtain ⟨R, hR⟩ := ih
    rw [V_succ, hR]
    exact L_step R

/-! From trees to the digits of A179763. -/

theorem bits_length (s : SExp) : s.bits.length = 2 * s.size := by
  induction s with
  | nil => simp [SExp.bits, SExp.size]
  | cons a b iha ihb =>
    simp only [SExp.bits, SExp.size, List.length_append, List.length_cons, List.length_nil, iha,
      ihb]
    all_goals ring

theorem bits_lt (s : SExp) : ∀ x ∈ s.bits, x < 2 := by
  induction s with
  | nil => simp [SExp.bits]
  | cons a b iha ihb =>
    intro x hx
    simp only [SExp.bits, List.mem_append, List.mem_singleton] at hx
    rcases hx with ((h | h) | h) | h
    · omega
    · exact iha x h
    · omega
    · exact ihb x h

theorem digits_toNat (a b : SExp) :
    (Nat.digits 2 (cons a b).toNat).reverse = (cons a b).bits := by
  unfold SExp.toNat
  have w1 : ∀ x ∈ (cons a b).bits.reverse, x < 2 :=
    fun x hx => bits_lt _ x (List.mem_reverse.mp hx)
  have w2 : ∀ (h : (cons a b).bits.reverse ≠ []), (cons a b).bits.reverse.getLast h ≠ 0 := by
    intro h
    simp [SExp.bits]
  rw [Nat.digits_ofDigits 2 (by norm_num) _ w1 w2, List.reverse_reverse]

theorem T_cons (n : ℕ) : ∃ X, a179756Tree n = cons X nil := by
  unfold a179756Tree
  generalize n - 1 = k
  cases k with
  | zero => exact ⟨_, rfl⟩
  | succ k => rw [Function.iterate_succ_apply']; exact ⟨_, rfl⟩

theorem size_T (n : ℕ) (hn : 1 ≤ n) : (a179756Tree n).size = n + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  unfold a179756Tree
  rw [Nat.add_sub_cancel]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [a122237, a057548, SExp.size, size_F, ih]

theorem row_eq (n : ℕ) : (Nat.digits 2 (a179757 n)).reverse = (a179756Tree n).bits := by
  obtain ⟨X, hX⟩ := T_cons n
  unfold a179757
  rw [hX, digits_toNat]

theorem row_len (n : ℕ) (hn : 1 ≤ n) :
    (Nat.digits 2 (a179757 n)).reverse.length = 2 * (n + 2) := by
  rw [row_eq, bits_length, size_T n hn]

theorem prefix_len (m : ℕ) :
    ((List.range' 1 m).flatMap fun n => (Nat.digits 2 (a179757 n)).reverse).length =
      m * m + 5 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      row_len _ (by omega)]
    ring

theorem central (p : ℕ) :
    a179763 ((p + 3) ^ 2 - 8) = (a179756Tree (p + 1)).bits.getD p 0 := by
  have hk : (p + 3) ^ 2 - 8 = p + ((p * p + 5 * p) + 1) := Nat.sub_eq_of_eq_add (by ring)
  have hpre := prefix_len p
  generalize p * p + 5 * p = q at hk hpre
  unfold a179763
  rw [hk, ← List.range'_append_1, List.range'_succ, List.flatMap_append, List.flatMap_cons,
    show p + (q + 1) - 1 = q + p by omega, List.getD_append_right _ _ _ _ (by omega), hpre,
    show q + p - q = p by omega,
    List.getD_append _ _ _ _ (by rw [row_len _ (by omega)]; omega), row_eq, Nat.add_comm 1 p]

theorem digit (i : ℕ) (hi : 163 ≤ i) : a179831 (i + 2) = 1 := by
  obtain ⟨R, hR⟩ := V_L i hi
  have hsV : (V i).size = 2 * i + 1 := by simp only [V, size_F, size_Y]
  rw [hR] at hsV
  simp only [SExp.size] at hsV
  have hG : (a082358 (cons R nil)).bits.length = 4 * i - 4 := by
    rw [bits_length, size_F]
    simp only [SExp.size]
    omega
  have hFF : a082358 (a082358 (Y (i + 1))) =
      cons (cons (a082358 (cons R nil)) (cons (cons nil (cons nil nil)) nil)) nil := by
    have h1 : a082358 (a082358 (Y (i + 1))) = cons (a082358 (cons (V i) nil)) nil := by
      simp only [Y, V, F_two, F_three]
    rw [h1, hR]
    simp only [F_one, F_two, F_three, F_nil]
  unfold a179831 a179830
  rw [show 4 * (i + 2) + 1 + 2 = 4 * (i + 2) + 3 by ring, central,
    show 4 * (i + 2) + 1 = 4 * (i + 1) + 5 by ring, T_five, hFF]
  generalize a082358 (cons R nil) = G at hG
  generalize a082358 (Y (i + 1)) = Q
  have hbits : (cons (cons (cons (cons nil nil)
      (cons (cons G (cons (cons nil (cons nil nil)) nil)) nil)) (cons Q nil)) nil).bits =
      [1, 1, 1, 1, 0, 0, 1, 1] ++
        (G.bits ++ ([0, 1, 1, 0, 1, 0, 0, 0, 0] ++ ((cons Q nil).bits ++ [0]))) := by
    simp only [SExp.bits, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  rw [hbits, List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega),
    List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega),
    show 4 * (i + 2) - [1, 1, 1, 1, 0, 0, 1, 1].length - G.bits.length = 4 by
      simp only [List.length_cons, List.length_nil]; omega]
  rfl

end OMA.P_oeis_a179832

theorem OMA.solution : type_of% @OMA.S_oeis_a179832.main := by
  intro m hm
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
  exact ⟨by omega, OMA.P_oeis_a179832.digit i (by omega)⟩
