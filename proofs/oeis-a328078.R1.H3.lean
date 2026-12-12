import OMAReductions.R_oeis_a328078_R1

-- Step oeis-a328078.R1.H3: hypothesis H3 of reduction oeis-a328078.R1
-- Credit: @bdolan02
-- Prior work: Jim Conant, N. J. A. Sloane, Colin Barker, M. D. McIlroy (Dartmouth TR2023-1003),
--   OEIS A328078, @billylubanski (statement), @thread3d (reduction oeis-a328078.R1).

namespace OMA.Proof_oeis_a328078_R1_H3

open PowerSeries
open scoped PowerSeries
open OMA.S_oeis_a328078

/-! ## Section 1: O(log N) Binary Lookup Tree & 51-State MSB-to-LSB Automaton -/

private inductive BTree (α : Type) where
  | L : α → BTree α
  | N : BTree α → BTree α → BTree α

open BTree in
private def BTree.get {α : Type} : BTree α → ℕ → α
  | L a, _ => a
  | N l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

open BTree in
private def BTree.all {α : Type} (p : α → Bool) : BTree α → Bool
  | L a => p a
  | N l r => l.all p && r.all p

private lemma BTree.all_get {α : Type} (p : α → Bool) (t : BTree α) (ht : t.all p = true) :
    ∀ i, p (t.get i) = true := by
  induction t with
  | L a => intro _; exact ht
  | N l r ihl ihr =>
    simp only [BTree.all, Bool.and_eq_true] at ht
    intro i; simp only [BTree.get]
    split_ifs
    · exact ihl ht.1 _
    · exact ihr ht.2 _

open BTree in
private def stepTree : BTree (ℕ × ℕ × ℕ × ℕ) :=
  N (N (N (N (N (N (L ((0,1,4,5))) (L ((32,7,32,19)))) (N (L ((18,7,2,40))) (L ((32,19,32,7))))) (N (N (L ((18,19,2,3))) (L ((26,21,14,15)))) (N (L ((15,44,24,30))) (L ((0,0,0,0)))))) (N (N (N (L ((0,11,4,20))) (L ((20,15,28,48)))) (N (L ((36,17,21,20))) (L ((0,0,0,0))))) (N (N (L ((31,3,32,7))) (L ((37,11,13,12)))) (N (L ((28,28,28,28))) (L ((0,0,0,0))))))) (N (N (N (N (L ((0,1,8,9))) (L ((15,34,49,43)))) (N (L ((18,7,18,19))) (L ((33,17,8,12))))) (N (N (L ((22,23,29,30))) (L ((10,40,18,19)))) (N (L ((45,34,46,43))) (L ((0,0,0,0)))))) (N (N (N (L ((14,15,26,21))) (L ((10,3,2,3)))) (N (L ((10,3,18,7))) (L ((0,0,0,0))))) (N (N (L ((33,17,4,20))) (L ((47,48,26,21)))) (N (L ((6,19,10,3))) (L ((0,0,0,0)))))))) (N (N (N (N (N (L ((2,3,6,7))) (L ((14,15,47,48)))) (N (L ((16,17,41,20))) (L ((28,48,34,21))))) (N (N (L ((20,21,28,28))) (L ((22,13,46,43)))) (N (L ((38,28,14,15))) (L ((0,0,0,0)))))) (N (N (N (L ((12,13,24,25))) (L ((37,1,21,5)))) (N (L ((37,11,21,20))) (L ((0,0,0,0))))) (N (N (L ((32,19,39,3))) (L ((45,34,29,25)))) (N (L ((45,44,29,30))) (L ((0,0,0,0))))))) (N (N (N (N (L ((2,3,10,3))) (L ((47,28,26,15)))) (N (L ((35,13,42,43))) (L ((0,0,0,0))))) (N (N (L ((26,21,38,28))) (L ((50,34,42,43)))) (N (L ((14,21,47,28))) (L ((0,0,0,0)))))) (N (N (N (L ((16,17,27,12))) (L ((37,1,13,9)))) (N (L ((28,28,34,15))) (L ((0,0,0,0))))) (N (N (L ((15,34,24,25))) (L ((47,28,47,28)))) (N (L ((12,23,24,30))) (L ((0,0,0,0))))))))

open BTree in
private def outTree : BTree Bool :=
  N (N (N (N (N (N (L (true)) (L (false))) (N (L (true)) (L (false)))) (N (N (L (true)) (L (true))) (N (L (false)) (L (false))))) (N (N (N (L (true)) (L (false))) (N (L (false)) (L (false)))) (N (N (L (false)) (L (false))) (N (L (false)) (L (false)))))) (N (N (N (N (L (true)) (L (false))) (N (L (true)) (L (true)))) (N (N (L (true)) (L (true))) (N (L (true)) (L (false))))) (N (N (N (L (true)) (L (true))) (N (L (true)) (L (false)))) (N (N (L (true)) (L (true))) (N (L (true)) (L (false))))))) (N (N (N (N (N (L (true)) (L (true))) (N (L (true)) (L (false)))) (N (N (L (false)) (L (true))) (N (L (true)) (L (false))))) (N (N (N (L (false)) (L (false))) (N (L (false)) (L (false)))) (N (N (L (false)) (L (true))) (N (L (true)) (L (false)))))) (N (N (N (N (L (true)) (L (true))) (N (L (true)) (L (false)))) (N (N (L (true)) (L (true))) (N (L (true)) (L (false))))) (N (N (N (L (true)) (L (false))) (N (L (false)) (L (false)))) (N (N (L (false)) (L (true))) (N (L (false)) (L (false)))))))

private def stepNat (q : ℕ) (bx by_ : Bool) : ℕ :=
  let t := stepTree.get q
  match bx, by_ with
  | false, false => t.1
  | false, true  => t.2.1
  | true,  false => t.2.2.1
  | true,  true  => t.2.2.2

private lemma step_lt : ∀ (q : Fin 51) (bx by_ : Bool), stepNat q.1 bx by_ < 51 := by decide

private def step (q : Fin 51) (bx by_ : Bool) : Fin 51 :=
  ⟨stepNat q.1 bx by_, step_lt q bx by_⟩

private def out (q : Fin 51) : Bool := outTree.get q.1

private def run (q : Fin 51) : ℕ → ℕ → ℕ → Fin 51
  | 0, _, _ => q
  | k + 1, x, y => step (run q k (x / 2) (y / 2)) (decide (x % 2 = 1)) (decide (y % 2 = 1))

private lemma run_succ (q : Fin 51) (k x y : ℕ) :
    run q (k + 1) x y = step (run q k (x / 2) (y / 2)) (decide (x % 2 = 1)) (decide (y % 2 = 1)) := rfl

private lemma step_zero_false_false : step 0 false false = 0 := by decide

private lemma run_zero_succ (k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    run 0 (k + 1) x y = run 0 k x y := by
  induction k generalizing x y with
  | zero =>
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    exact step_zero_false_false
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [run_succ 0 (k + 1) x y, ih (x / 2) (y / 2) (by omega) (by omega)]; rfl

private lemma run_zero_add (k d x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    run 0 (k + d) x y = run 0 k x y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h1 : 2 ^ k ≤ 2 ^ (k + d) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← Nat.add_assoc, run_zero_succ (k + d) x y (lt_of_lt_of_le hx h1) (lt_of_lt_of_le hy h1), ih]

private def hAuto (x y : ℕ) : Bool :=
  out (run 0 (max x y + 1) x y)

private lemma lt_two_pow_succ (n : ℕ) : n < 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    omega

private lemma hAuto_eq_run (k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    hAuto x y = out (run 0 k x y) := by
  unfold hAuto
  have hxm : x < 2 ^ (max x y + 1) := lt_of_le_of_lt (le_max_left x y) (lt_two_pow_succ (max x y))
  have hym : y < 2 ^ (max x y + 1) := lt_of_le_of_lt (le_max_right x y) (lt_two_pow_succ (max x y))
  by_cases hkm : k ≤ max x y + 1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
    rw [hd, run_zero_add k d x y hx hy]
  · have hmk : max x y + 1 ≤ k := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
    rw [hd, run_zero_add (max x y + 1) d x y hxm hym]

private lemma run_cons_msb (q : Fin 51) (k x y : ℕ) (hx : x < 2 ^ (k + 1)) (hy : y < 2 ^ (k + 1)) :
    run q (k + 1) x y =
      run (step q (decide (2 ^ k ≤ x)) (decide (2 ^ k ≤ y))) k (x % 2 ^ k) (y % 2 ^ k) := by
  induction k generalizing q x y with
  | zero =>
    have hx2 : x < 2 := by simpa using hx
    have hy2 : y < 2 := by simpa using hy
    simp only [run, pow_zero]
    have h1 : decide (x % 2 = 1) = decide (1 ≤ x) := by simp only [decide_eq_decide]; omega
    have h2 : decide (y % 2 = 1) = decide (1 ≤ y) := by simp only [decide_eq_decide]; omega
    rw [h1, h2]
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hx' : x / 2 < 2 ^ (k + 1) := by omega
    have hy' : y / 2 < 2 ^ (k + 1) := by omega
    rw [run_succ q (k + 1), ih q (x / 2) (y / 2) hx' hy', run_succ]
    have hbx : decide (2 ^ k ≤ x / 2) = decide (2 ^ (k + 1) ≤ x) := by
      simp only [decide_eq_decide]; omega
    have hby : decide (2 ^ k ≤ y / 2) = decide (2 ^ (k + 1) ≤ y) := by
      simp only [decide_eq_decide]; omega
    have hxd : (x / 2) % 2 ^ k = (x % 2 ^ (k + 1)) / 2 := by
      rw [hp, Nat.mod_mul_right_div_self]
    have hyd : (y / 2) % 2 ^ k = (y % 2 ^ (k + 1)) / 2 := by
      rw [hp, Nat.mod_mul_right_div_self]
    have hxm : (x % 2 ^ (k + 1)) % 2 = x % 2 := by
      have : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, by ring⟩
      exact Nat.mod_mod_of_dvd x this
    have hym : (y % 2 ^ (k + 1)) % 2 = y % 2 := by
      have : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, by ring⟩
      exact Nat.mod_mod_of_dvd y this
    rw [hbx, hby, hxd, hyd, hxm, hym]

/-! ## Section 2: McIlroy Functional Equations for `hAuto` -/

private lemma out_step_false (q : Fin 51) (bx : Bool) : out (step q bx false) = out q := by
  revert q bx; decide

private lemma hAuto_even_y (x r : ℕ) : hAuto x (2 * r) = hAuto (x / 2) r := by
  let k := max x (2 * r) + 1
  have h1 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hx : x < 2 ^ (k + 1) := lt_of_lt_of_le
    (lt_of_le_of_lt (le_max_left x (2 * r)) (lt_two_pow_succ _)) h1
  have hr : 2 * r < 2 ^ (k + 1) := lt_of_lt_of_le
    (lt_of_le_of_lt (le_max_right x (2 * r)) (lt_two_pow_succ _)) h1
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [hAuto_eq_run (k + 1) x (2 * r) hx hr, hAuto_eq_run k (x / 2) r (by omega) (by omega)]
  rw [run_succ]
  have hmod : decide (2 * r % 2 = 1) = false := by simp
  have hdiv : 2 * r / 2 = r := by omega
  rw [hmod, hdiv, out_step_false]

private lemma step_x0_closed : ∀ (q : Fin 51) (by_ : Bool), q.1 < 4 → (step q false by_).1 < 4 := by
  decide

private lemma out_x0 : ∀ (q : Fin 51), q.1 < 4 → out q = true := by decide

private lemma run_zero_x_lt4 (k y : ℕ) : (run 0 k 0 y).1 < 4 := by
  induction k generalizing y with
  | zero => simp [run]
  | succ k ih =>
    rw [run_succ]
    simp only [Nat.zero_div, Nat.zero_mod]
    exact step_x0_closed _ _ (ih (y / 2))

private lemma hAuto_zero_x (y : ℕ) : hAuto 0 y = true := by
  unfold hAuto
  exact out_x0 _ (run_zero_x_lt4 _ _)

private lemma hAuto_zero_y (x : ℕ) : hAuto x 0 = true := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    cases x with
    | zero => exact hAuto_zero_x 0
    | succ x =>
      have h1 := hAuto_even_y (x + 1) 0
      simpa using h1.trans (ih ((x + 1) / 2) (by omega))

/-! ### 343-Tuple Reachability Certificate for `hAuto (x + 1) (2 * r + 1)` -/

private abbrev Tup5 := ℕ × ℕ × ℕ × ℕ × Bool
private abbrev Nxt4 := ℕ × ℕ × ℕ × ℕ

open BTree in
private def tupPairTree : BTree (Tup5 × Nxt4) :=
  N (N (N (N (N (N (N (N (N (L (((0,4,0,1,false),(0,1,2,3)))) (L (((17,12,29,25,true),(121,122,97,98))))) (N (L (((24,32,17,15,false),(48,49,128,74)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((21,28,38,28,true),(108,9,109,110)))) (L (((21,18,3,45,false),(108,9,320,167))))) (N (L (((24,37,17,37,false),(48,49,192,176)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((26,38,8,9,false),(104,105,106,107)))) (L (((29,45,7,16,false),(184,49,333,51))))) (N (L (((3,34,20,18,true),(75,76,159,160)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((17,20,24,30,true),(95,96,123,124)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((19,28,34,47,true),(250,251,202,203)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((0,8,0,11,false),(0,1,56,57)))) (L (((30,28,17,47,true),(157,158,147,148))))) (N (L (((1,9,37,11,true),(265,266,58,59)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((20,34,3,32,true),(36,37,188,80)))) (L (((47,18,23,26,false),(222,114,342,101))))) (N (L (((21,28,13,9,true),(89,90,109,110)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((15,24,16,17,false),(149,150,151,152)))) (L (((12,40,40,50,true),(40,41,238,239))))) (N (L (((30,1,17,37,true),(157,158,69,70)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((3,15,21,22,true),(75,76,159,160)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((18,2,45,44,false),(172,136,173,138)))) (L (((0,4,0,1,false),(0,1,2,3))))))))) (N (N (N (N (N (L (((0,4,2,3,false),(0,1,2,3)))) (L (((21,32,1,26,false),(108,9,329,167))))) (N (L (((7,19,45,34,true),(255,256,248,249)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((23,30,36,17,true),(180,181,182,183)))) (L (((21,15,8,12,true),(108,9,188,80))))) (N (L (((50,42,42,43,false),(301,302,303,304)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((31,32,14,15,false),(126,127,128,74)))) (L (((47,45,28,32,false),(222,114,296,66))))) (N (L (((24,35,7,46,false),(48,49,281,272)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((45,46,18,19,false),(225,150,194,195)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((24,32,7,34,false),(48,49,128,74)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((14,26,12,13,false),(77,78,79,80)))) (L (((22,29,33,17,false),(311,41,179,43))))) (N (L (((25,44,7,16,true),(52,53,54,55)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((43,23,19,33,true),(200,201,202,203)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((2,22,44,6,false),(174,144,310,146)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((4,18,1,26,false),(8,9,166,167)))) (L (((18,47,15,35,false),(209,130,339,224))))) (N (L (((45,29,16,17,false),(225,150,288,152)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((48,11,23,2,true),(236,237,238,239)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((27,35,25,49,false),(99,64,222,114)))) (L (((0,4,0,1,false),(0,1,2,3)))))))))) (N (N (N (N (N (N (L (((2,6,4,5,false),(16,17,18,19)))) (L (((39,50,21,42,false),(143,144,326,213))))) (N (L (((19,34,34,18,true),(250,251,252,253)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((9,23,11,36,true),(63,64,113,114)))) (L (((18,15,34,18,false),(209,130,324,132))))) (N (L (((49,50,19,42,false),(291,199,294,171)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((36,21,10,3,false),(117,118,119,120)))) (L (((34,10,13,14,false),(189,86,335,88))))) (N (L (((28,28,47,28,true),(163,164,113,114)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((47,32,28,45,false),(222,114,100,101)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((21,23,13,36,true),(89,90,109,110)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((2,10,4,20,false),(16,17,67,68)))) (L (((39,14,21,22,false),(143,144,326,213))))) (N (L (((3,28,20,47,true),(75,76,147,148)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((25,11,7,39,true),(52,53,24,25)))) (L (((26,10,13,14,false),(85,86,325,88))))) (N (L (((8,33,11,10,false),(60,45,307,112)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((38,14,27,12,false),(161,162,61,62)))) (L (((46,33,19,31,false),(198,199,214,215))))) (N (L (((28,34,28,48,false),(113,114,65,66)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((28,17,28,29,true),(113,114,115,116)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((21,16,3,29,false),(108,9,320,167)))) (L (((0,4,0,1,false),(0,1,2,3))))))))) (N (N (N (N (N (L (((12,24,6,7,false),(40,41,42,43)))) (L (((3,23,21,33,true),(75,76,147,148))))) (N (L (((13,43,46,43,true),(44,45,260,261)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((3,3,21,20,true),(75,76,69,70)))) (L (((4,32,3,45,false),(8,9,332,167))))) (N (L (((37,21,37,1,false),(204,205,206,3)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((32,39,26,21,false),(135,136,137,138)))) (L (((7,11,15,39,true),(28,29,210,211))))) (N (L (((18,18,45,34,false),(172,136,284,237)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((37,21,2,3,false),(229,1,206,3)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((32,32,34,15,false),(129,130,236,237)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((16,27,24,25,false),(91,92,93,94)))) (L (((18,18,34,15,false),(209,130,284,237))))) (N (L (((12,19,40,41,true),(40,41,102,103)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((7,40,15,44,true),(28,29,210,211)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((33,4,10,3,false),(314,118,187,120)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((18,2,26,21,false),(172,136,173,138)))) (L (((15,13,12,49,true),(81,82,232,233))))) (N (L (((21,15,3,32,false),(108,9,188,80)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((20,17,30,10,true),(36,37,244,245)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((42,15,43,18,false),(262,263,324,132)))) (L (((0,4,0,1,false),(0,1,2,3))))))))))) (N (N (N (N (N (N (N (L (((4,0,1,2,false),(8,9,10,11)))) (L (((26,10,48,50,false),(85,86,325,88))))) (N (L (((7,19,15,34,true),(28,29,248,249)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((28,34,28,32,true),(113,114,65,66)))) (L (((32,39,34,21,false),(129,130,137,138))))) (N (L (((29,47,7,35,false),(184,49,293,272)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((38,36,9,10,false),(69,70,111,112)))) (L (((24,28,7,35,false),(48,49,334,272))))) (N (L (((3,3,14,21,true),(20,21,69,70)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((20,3,30,14,true),(36,37,38,39)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((15,49,18,19,false),(149,150,290,195)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((8,14,11,12,false),(60,45,61,62)))) (L (((38,31,9,14,false),(69,70,331,268))))) (N (L (((9,3,11,14,true),(63,64,269,270)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((34,25,32,7,true),(189,86,190,191)))) (L (((2,22,21,33,false),(174,144,310,146))))) (N (L (((27,26,25,13,false),(99,64,296,66)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((24,45,17,18,false),(48,49,50,51)))) (L (((21,37,3,0,false),(108,9,306,11))))) (N (L (((3,7,20,15,true),(75,76,22,23)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((28,28,28,28,true),(113,114,113,114)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((46,20,19,22,false),(198,199,170,171)))) (L (((0,4,0,1,false),(0,1,2,3))))))))) (N (N (N (N (N (L (((4,0,3,0,false),(8,9,10,11)))) (L (((3,7,21,5,true),(75,76,22,23))))) (N (L (((19,1,34,37,true),(250,251,141,142)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((30,7,17,15,true),(157,158,22,23)))) (L (((28,0,28,0,false),(113,114,330,235))))) (N (L (((42,28,43,47,false),(262,263,305,224)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((32,15,15,16,false),(129,130,131,132)))) (L (((19,7,26,15,true),(139,140,317,318))))) (N (L (((26,36,13,10,false),(85,86,242,243)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((46,10,19,20,false),(198,199,227,228)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((28,37,28,0,false),(113,114,234,235)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((26,31,13,14,false),(85,86,87,88)))) (L (((14,32,12,26,false),(77,78,332,167))))) (N (L (((11,12,2,40,true),(32,33,274,275)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((11,20,39,3,true),(207,208,34,35)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((22,46,6,19,false),(311,41,312,313)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((6,20,5,38,false),(24,25,170,171)))) (L (((14,47,22,23,false),(220,37,221,110))))) (N (L (((15,48,12,23,true),(81,82,232,233)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((17,20,29,30,true),(121,122,123,124)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((35,42,49,43,false),(321,181,258,259)))) (L (((0,4,0,1,false),(0,1,2,3)))))))))) (N (N (N (N (N (N (L (((6,12,5,6,false),(24,25,26,27)))) (L (((10,18,50,34,false),(280,127,73,74))))) (N (L (((12,11,25,2,true),(40,41,238,239)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((3,3,20,21,true),(75,76,69,70)))) (L (((13,33,11,10,false),(44,45,276,112))))) (N (L (((47,26,35,13,false),(295,164,296,66)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((21,2,3,4,false),(108,9,125,11)))) (L (((34,33,13,10,false),(189,86,287,243))))) (N (L (((4,18,3,45,false),(8,9,166,167)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((32,35,15,46,false),(129,130,223,224)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((8,36,11,10,false),(60,45,111,112)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((10,16,20,24,false),(71,72,73,74)))) (L (((15,21,22,13,true),(149,150,83,84))))) (N (L (((34,25,18,7,true),(226,105,190,191)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((34,43,32,19,true),(189,86,196,197)))) (L (((47,18,28,45,false),(222,114,342,101))))) (N (L (((26,14,13,12,false),(85,86,308,309)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((14,37,12,2,false),(77,78,165,11)))) (L (((8,10,11,14,false),(60,45,338,268))))) (N (L (((34,6,48,41,false),(189,86,287,243)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((15,48,22,23,true),(149,150,232,233)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((28,34,47,48,false),(163,164,65,66)))) (L (((0,4,0,1,false),(0,1,2,3))))))))) (N (N (N (N (N (L (((24,26,7,8,false),(48,49,50,51)))) (L (((28,3,28,4,true),(113,114,269,270))))) (N (L (((43,3,43,21,true),(200,201,141,142)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((17,20,31,3,true),(95,96,123,124)))) (L (((24,28,17,47,false),(48,49,334,272))))) (N (L (((21,37,1,2,false),(108,9,306,11)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((39,38,21,27,false),(143,144,145,146)))) (L (((17,12,10,40,true),(121,122,97,98))))) (N (L (((0,8,37,11,false),(285,205,56,57)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((20,28,3,28,true),(36,37,109,110)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((32,26,15,8,false),(129,130,319,132)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((27,32,25,26,false),(99,64,100,101)))) (L (((18,45,34,18,false),(209,130,286,132))))) (N (L (((19,3,41,20,true),(139,140,141,142)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((40,21,44,38,true),(214,215,54,55)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((47,47,28,28,false),(222,114,222,114)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((3,17,21,31,true),(75,76,22,23)))) (L (((43,17,43,24,true),(200,201,317,318))))) (N (L (((49,38,19,27,false),(291,199,292,27)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((12,24,33,17,false),(40,41,42,43)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((47,37,28,0,false),(222,114,254,235)))) (L (((0,4,0,1,false),(0,1,2,3)))))))))))) (N (N (N (N (N (N (N (N (L (((1,5,0,1,true),(4,5,6,7)))) (L (((47,26,47,48,false),(295,164,296,66))))) (N (L (((32,32,15,34,false),(129,130,236,237)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((28,15,28,32,false),(113,114,65,66)))) (L (((47,26,28,48,false),(222,114,296,66))))) (N (L (((45,29,32,7,false),(193,82,288,152)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((21,28,8,9,true),(108,9,109,110)))) (L (((47,0,28,0,false),(222,114,289,235))))) (N (L (((10,2,14,21,false),(280,127,175,176)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((41,31,30,14,false),(218,219,87,88)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((45,29,18,7,false),(225,150,288,152)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((1,9,0,11,true),(4,5,58,59)))) (L (((24,15,17,18,false),(48,49,273,51))))) (N (L (((13,10,11,14,false),(44,45,267,268)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((15,24,32,7,false),(81,82,151,152)))) (L (((48,19,23,26,true),(236,237,102,103))))) (N (L (((18,18,15,34,false),(209,130,284,237)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((44,30,16,17,true),(153,154,155,156)))) (L (((18,28,34,47,false),(209,130,305,224))))) (N (L (((10,18,20,15,false),(71,72,73,74)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((28,28,28,28,false),(113,114,113,114)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((7,40,45,44,true),(255,256,210,211)))) (L (((0,4,0,1,false),(0,1,2,3))))))))) (N (N (N (N (N (L (((11,20,2,3,true),(32,33,34,35)))) (L (((2,6,21,5,false),(174,144,18,19))))) (N (L (((32,37,34,37,false),(129,130,137,138)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((29,18,17,15,false),(184,49,73,74)))) (L (((21,32,3,45,false),(108,9,329,167))))) (N (L (((34,43,42,43,true),(226,105,196,197)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((3,7,14,15,true),(20,21,22,23)))) (L (((32,32,26,15,false),(135,136,236,237))))) (N (L (((25,13,7,46,true),(52,53,282,283)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((34,43,18,19,true),(226,105,196,197)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((25,19,7,34,true),(52,53,315,316)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((15,21,12,13,true),(81,82,83,84)))) (L (((24,47,17,47,false),(48,49,281,272))))) (N (L (((37,13,2,40,false),(229,1,264,57)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((37,21,39,3,false),(204,205,206,3)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((40,13,44,6,true),(214,215,282,283)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((5,19,1,26,true),(12,13,168,169)))) (L (((7,48,15,35,true),(28,29,30,31))))) (N (L (((14,47,12,23,false),(77,78,221,110)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((16,41,29,30,false),(240,241,216,217)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((12,13,25,49,true),(40,41,129,130)))) (L (((0,4,0,1,false),(0,1,2,3)))))))))) (N (N (N (N (N (N (L (((3,7,4,5,true),(20,21,22,23)))) (L (((3,34,21,42,true),(75,76,159,160))))) (N (L (((27,37,25,2,false),(99,64,254,235)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((10,2,20,21,false),(71,72,175,176)))) (L (((46,22,19,33,false),(198,199,340,27))))) (N (L (((43,34,19,42,true),(200,201,252,253)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((17,20,10,3,true),(121,122,123,124)))) (L (((29,47,17,47,false),(184,49,293,272))))) (N (L (((4,37,3,0,false),(8,9,165,11)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((28,7,28,45,true),(113,114,115,116)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((37,21,0,1,false),(229,1,206,3)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((3,3,4,20,true),(20,21,69,70)))) (L (((14,26,22,13,false),(220,37,79,80))))) (N (L (((15,24,18,7,false),(149,150,151,152)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((45,46,32,19,false),(193,82,194,195)))) (L (((8,31,11,14,false),(60,45,331,268))))) (N (L (((9,17,11,10,true),(63,64,115,116)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((28,15,27,12,true),(163,164,65,66)))) (L (((43,17,19,31,true),(200,201,317,318))))) (N (L (((28,15,28,48,true),(113,114,65,66)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((20,28,22,23,false),(36,37,109,110)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((20,17,3,29,true),(36,37,244,245)))) (L (((0,4,0,1,false),(0,1,2,3))))))))) (N (N (N (N (N (L (((13,25,6,7,true),(44,45,46,47)))) (L (((28,2,28,4,false),(113,114,330,235))))) (N (L (((42,2,43,21,false),(262,263,173,138)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((33,4,31,3,false),(185,186,187,120)))) (L (((29,45,17,18,false),(184,49,333,51))))) (N (L (((1,5,37,1,true),(265,266,6,7)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((19,3,26,21,true),(139,140,141,142)))) (L (((33,8,10,40,false),(314,118,336,337))))) (N (L (((18,0,34,37,false),(209,130,173,138)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((21,28,3,28,false),(108,9,109,110)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((19,7,34,15,true),(250,251,317,318)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((17,12,24,25,true),(95,96,97,98)))) (L (((0,4,37,1,false),(285,205,2,3))))) (N (L (((6,10,41,20,false),(277,278,227,228)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((2,14,44,38,false),(174,144,212,213)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((4,47,3,28,false),(8,9,221,110)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((2,33,21,31,false),(174,144,18,19)))) (L (((42,16,43,24,false),(262,263,284,237))))) (N (L (((15,49,32,19,false),(81,82,290,195)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((21,0,3,0,false),(108,9,125,11)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((43,34,43,18,true),(200,201,252,253)))) (L (((0,4,0,1,false),(0,1,2,3))))))))))) (N (N (N (N (N (N (N (L (((5,11,1,2,true),(12,13,14,15)))) (L (((15,40,48,50,true),(81,82,14,15))))) (N (L (((32,15,34,18,false),(129,130,131,132)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((8,22,11,36,false),(60,45,75,76)))) (L (((19,3,34,21,true),(250,251,141,142))))) (N (L (((25,48,7,35,true),(52,53,282,283)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((28,17,9,10,true),(113,114,115,116)))) (L (((28,34,35,13,false),(163,164,65,66))))) (N (L (((28,28,47,28,false),(163,164,113,114)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((14,47,38,28,false),(220,37,221,110)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((26,22,13,36,false),(85,86,106,107)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((9,15,11,12,true),(63,64,65,66)))) (L (((28,3,9,14,true),(113,114,269,270))))) (N (L (((10,28,20,47,false),(71,72,271,272)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((24,37,7,39,false),(48,49,192,176)))) (L (((18,47,34,47,false),(209,130,339,224))))) (N (L (((12,21,25,13,true),(40,41,299,300)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((30,34,17,18,true),(157,158,159,160)))) (L (((2,14,21,22,false),(174,144,212,213))))) (N (L (((18,45,15,16,false),(209,130,286,132)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((28,16,28,29,false),(113,114,231,101)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((43,15,19,22,true),(200,201,252,253)))) (L (((0,4,0,1,false),(0,1,2,3))))))))) (N (N (N (N (N (L (((20,1,3,0,true),(36,37,38,39)))) (L (((39,22,21,33,false),(143,144,145,146))))) (N (L (((35,42,46,43,false),(257,247,258,259)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((2,10,21,20,false),(174,144,67,68)))) (L (((2,12,21,33,false),(174,144,341,146))))) (N (L (((43,28,43,47,true),(200,201,202,203)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((7,44,15,16,true),(28,29,133,134)))) (L (((32,37,15,39,false),(129,130,137,138))))) (N (L (((21,17,13,10,true),(89,90,244,245)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((43,3,19,20,true),(200,201,141,142)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((28,1,28,0,true),(113,114,269,270)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((21,3,13,14,true),(89,90,38,39)))) (L (((15,19,12,26,true),(81,82,168,169))))) (N (L (((13,6,40,41,false),(44,45,276,112)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((18,2,15,44,false),(209,130,173,138)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((13,43,6,19,true),(44,45,260,261)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((7,21,5,38,true),(28,29,133,134)))) (L (((14,35,12,49,false),(77,78,221,110))))) (N (L (((47,0,23,2,false),(222,114,289,235)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((41,36,30,10,false),(218,219,242,243)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((13,43,49,43,true),(322,323,260,261)))) (L (((0,4,0,1,false),(0,1,2,3)))))))))) (N (N (N (N (N (N (L (((7,13,5,6,true),(28,29,30,31)))) (L (((40,19,50,34,true),(327,328,315,316))))) (N (L (((32,32,45,34,false),(135,136,236,237)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((22,29,36,17,false),(177,178,179,43)))) (L (((26,14,8,12,false),(104,105,308,309))))) (N (L (((48,21,35,13,true),(297,298,299,300)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((20,3,3,4,true),(36,37,38,39)))) (L (((47,47,47,28,false),(295,164,222,114))))) (N (L (((20,7,3,45,true),(36,37,244,245)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((7,13,15,46,true),(28,29,30,31)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((28,18,28,45,false),(113,114,231,101)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((3,17,20,24,true),(75,76,22,23)))) (L (((29,15,17,18,false),(184,49,279,51))))) (N (L (((24,15,7,16,false),(48,49,273,51)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((46,12,19,33,false),(198,199,26,27)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((21,15,13,12,true),(89,90,188,80)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((15,11,12,2,true),(81,82,14,15)))) (L (((10,18,14,15,false),(280,127,73,74))))) (N (L (((15,19,48,41,true),(81,82,168,169)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((28,37,23,2,false),(113,114,234,235)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((28,15,47,48,true),(163,164,65,66)))) (L (((0,4,0,1,false),(0,1,2,3))))))))) (N (N (N (N (N (L (((25,21,7,8,true),(52,53,54,55)))) (L (((29,28,17,47,false),(184,49,271,272))))) (N (L (((37,13,37,11,false),(204,205,264,57)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((4,45,3,32,false),(8,9,79,80)))) (L (((49,22,19,33,false),(291,199,292,27))))) (N (L (((26,38,13,9,false),(85,86,106,107)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((3,28,21,27,true),(75,76,147,148)))) (L (((8,10,40,50,false),(60,45,338,268))))) (N (L (((29,0,17,37,false),(184,49,175,176)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((2,20,21,22,false),(174,144,230,213)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((7,21,15,8,true),(28,29,133,134)))) (L (((0,4,0,1,false),(0,1,2,3)))))))) (N (N (N (N (L (((12,19,25,26,true),(40,41,102,103)))) (L (((49,14,19,22,false),(291,199,294,171))))) (N (L (((10,15,20,18,false),(71,72,279,51)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((16,41,24,30,false),(91,92,216,217)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((32,47,34,47,false),(129,130,223,224)))) (L (((0,4,0,1,false),(0,1,2,3))))))) (N (N (N (L (((20,28,38,28,false),(36,37,109,110)))) (L (((32,45,34,18,false),(129,130,319,132))))) (N (L (((43,28,19,27,true),(200,201,202,203)))) (L (((0,4,0,1,false),(0,1,2,3)))))) (N (N (L (((23,30,33,17,true),(246,247,182,183)))) (L (((0,4,0,1,false),(0,1,2,3))))) (N (L (((16,27,29,25,false),(240,241,93,94)))) (L (((0,4,0,1,false),(0,1,2,3))))))))))))

private def tupVal (t : ℕ) : Tup5 := (tupPairTree.get t).1

private def tupNextNat (t : ℕ) (bx by_ : Bool) : ℕ :=
  let v := (tupPairTree.get t).2
  match bx, by_ with
  | false, false => v.1
  | false, true  => v.2.1
  | true,  false => v.2.2.1
  | true,  true  => v.2.2.2

private def rawNext (t : Tup5) (bx by_ : Bool) : Tup5 :=
  let (q_xy, q_x1y, q_rx, q_rx1, yb) := t
  (stepNat q_xy bx by_,
   if bx then stepNat q_x1y false by_ else stepNat q_xy true by_,
   stepNat q_rx yb bx,
   if bx then stepNat q_rx1 yb false else stepNat q_rx yb true,
   by_)

private def checkTupEntry (p : Tup5 × Nxt4) : Bool :=
  let v := p.1
  let n := p.2
  (decide (n.1 < 343) && decide (n.2.1 < 343) && decide (n.2.2.1 < 343) && decide (n.2.2.2 < 343)) &&
  (decide (tupVal n.1 = rawNext v false false) &&
   decide (tupVal n.2.1 = rawNext v false true) &&
   decide (tupVal n.2.2.1 = rawNext v true false) &&
   decide (tupVal n.2.2.2 = rawNext v true true)) &&
  (!v.2.2.2.2 || decide (outTree.get v.2.1 = xor (outTree.get v.1) (outTree.get v.2.2.2.1)))

private lemma tup_start :
    tupVal 0 = (0, stepNat 0 true false, 0, stepNat 0 false true, false) := by decide

private lemma tup_all_ok : tupPairTree.all checkTupEntry = true := by decide

private lemma tup_next_sound (t : ℕ) (bx by_ : Bool) :
    tupVal (tupNextNat t bx by_) = rawNext (tupVal t) bx by_ := by
  have h := BTree.all_get checkTupEntry tupPairTree tup_all_ok t
  simp only [checkTupEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨_, ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩⟩, _⟩
  cases bx <;> cases by_ <;> simpa [tupNextNat, tupVal] using ‹_›

private lemma tup_xor_sound (t : ℕ) (hodd : (tupVal t).2.2.2.2 = true) :
    outTree.get (tupVal t).2.1 = xor (outTree.get (tupVal t).1) (outTree.get (tupVal t).2.2.2.1) := by
  have h := BTree.all_get checkTupEntry tupPairTree tup_all_ok t
  simp only [checkTupEntry, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  have h' := h.2
  change (tupVal t).2.2.2.2 = false ∨ _ at h'
  rw [hodd] at h'
  exact h'.resolve_left (by decide)

private lemma run_tuple_reachable (k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    ∃ t : ℕ, tupVal t =
      ((run 0 (k + 1) x y).1, (run 0 (k + 1) (x + 1) y).1, (run 0 (k + 1) (y / 2) x).1,
       (run 0 (k + 1) (y / 2) (x + 1)).1, decide (y % 2 = 1)) := by
  induction k generalizing x y with
  | zero =>
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    refine ⟨0, ?_⟩
    rw [tup_start]
    decide
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    obtain ⟨t, ht⟩ := ih (x / 2) (y / 2) (by omega) (by omega)
    let bx := decide (x % 2 = 1)
    let by_ := decide (y % 2 = 1)
    refine ⟨tupNextNat t bx by_, ?_⟩
    rw [tup_next_sound, ht]
    dsimp only [rawNext]
    have h1 : (x + 1) / 2 = if bx then x / 2 + 1 else x / 2 := by
      by_cases h : x % 2 = 1 <;> simp [bx, h] <;> omega
    have h2 : decide ((x + 1) % 2 = 1) = !bx := by
      by_cases h : x % 2 = 1 <;> simp [bx, h] <;> omega
    rw [run_succ 0 (k + 1) x y, run_succ 0 (k + 1) (x + 1) y,
        run_succ 0 (k + 1) (y / 2) x, run_succ 0 (k + 1) (y / 2) (x + 1)]
    simp only [h1, h2, step]
    cases hbx : bx <;> simp [hbx, bx, by_]

private lemma hAuto_odd_y_succ (x r : ℕ) :
    hAuto (x + 1) (2 * r + 1) = xor (hAuto x (2 * r + 1)) (hAuto r (x + 1)) := by
  let k := max (x + 1) (2 * r + 1) + 1
  have h1 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hx1k : x + 1 < 2 ^ k := lt_of_le_of_lt (le_max_left _ _) (lt_two_pow_succ _)
  have hyk : 2 * r + 1 < 2 ^ k := lt_of_le_of_lt (le_max_right _ _) (lt_two_pow_succ _)
  obtain ⟨t, ht⟩ := run_tuple_reachable k x (2 * r + 1) (by omega) hyk
  have hmod : decide ((2 * r + 1) % 2 = 1) = true := by simp
  have hodd : (tupVal t).2.2.2.2 = true := by rw [ht]; exact hmod
  have heq := tup_xor_sound t hodd
  rw [ht] at heq
  dsimp only at heq
  have hdiv : (2 * r + 1) / 2 = r := by omega
  rw [hdiv] at heq
  rw [hAuto_eq_run (k + 1) (x + 1) (2 * r + 1) (by omega) (by omega),
      hAuto_eq_run (k + 1) x (2 * r + 1) (by omega) (by omega),
      hAuto_eq_run (k + 1) r (x + 1) (by omega) (by omega)]
  exact heq

private lemma penDown_zero (f : ℕ → Bool) : penDown f 0 = true := by
  simp [penDown]

private lemma penDown_succ (f : ℕ → Bool) (j : ℕ) :
    penDown f (j + 1) = xor (penDown f j) (f (j + 1)) := by
  unfold penDown
  have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : j + 1 ∉ Finset.Icc 1 j := by simp
  rw [hIcc, Finset.filter_insert]
  cases hf : f (j + 1)
  · simp
  · simp only [↓reduceIte, Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]
    cases hmod : ((Finset.Icc 1 j).filter fun t => f t = true).card % 2 with
    | zero => simp [Nat.add_mod, hmod]
    | succ m =>
      have hm : m = 0 := by omega
      subst hm
      simp [Nat.add_mod, hmod]

private lemma penDown_hAuto (r x : ℕ) : penDown (fun j => hAuto r j) x = hAuto x (2 * r + 1) := by
  induction x with
  | zero => rw [penDown_zero, hAuto_zero_x]
  | succ x ih => rw [penDown_succ, ih, hAuto_odd_y_succ]

/-! ## Section 3: Exact Characterization of `passes (2 ^ M) k` and No-Corner Property -/

private lemma penDown_scaled (d : ℕ) (hd : 0 < d) (f : ℕ → Bool) (y : ℕ) :
    penDown (fun t => decide (d ∣ t ∧ f (t / d) = true)) y = penDown f (y / d) := by
  unfold penDown
  have hcard : ((Finset.Icc 1 y).filter fun t => decide (d ∣ t ∧ f (t / d) = true) = true).card =
      ((Finset.Icc 1 (y / d)).filter fun q => f q = true).card := by
    refine Finset.card_bij (fun t _ => t / d) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc, decide_eq_true_eq] at ht ⊢
      rcases ht with ⟨⟨ht1, hty⟩, ⟨⟨q, rfl⟩, hfq⟩⟩
      have hq1 : 1 ≤ q := by rcases q with _ | q <;> omega
      have hdiv : d * q / d = q := Nat.mul_div_right q hd
      rw [hdiv] at hfq ⊢
      exact ⟨⟨hq1, (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hty)⟩, hfq⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_filter, decide_eq_true_eq] at ht₁ ht₂
      rcases ht₁.2.1 with ⟨q₁, rfl⟩
      rcases ht₂.2.1 with ⟨q₂, rfl⟩
      rw [Nat.mul_div_right _ hd, Nat.mul_div_right _ hd] at heq
      rw [heq]
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc, decide_eq_true_eq] at hq ⊢
      refine ⟨d * q, ?_, Nat.mul_div_right q hd⟩
      refine ⟨⟨by nlinarith, by have := (Nat.le_div_iff_mul_le hd).mp hq.1.2; nlinarith⟩,
        ⟨q, rfl⟩, by rw [Nat.mul_div_right q hd]; exact hq.2⟩
  rw [hcard]

private lemma penDown_congr (f g : ℕ → Bool) (y : ℕ) (h : ∀ t, 1 ≤ t → t ≤ y → f t = g t) :
    penDown f y = penDown g y := by
  unfold penDown
  have hflt : (Finset.Icc 1 y).filter (fun t => f t = true) =
      (Finset.Icc 1 y).filter (fun t => g t = true) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, hf⟩
    · exact ⟨⟨h1, h2⟩, (h t h1 h2).symm.trans hf⟩
    · exact ⟨⟨h1, h2⟩, (h t h1 h2).trans hf⟩
  rw [hflt]

private lemma passes_spec (M k : ℕ) (hk : k ≤ 2 * M) :
    (∀ x y, (passes (2 ^ M) k).vertical x y =
      decide (y < 2 ^ M ∧ (x = 2 ^ M ∨
        (x < 2 ^ M ∧ 2 ^ (M - (k + 1) / 2) ∣ x ∧
          hAuto (y / (2 * 2 ^ (M - (k + 1) / 2))) (x / 2 ^ (M - (k + 1) / 2)) = true)))) ∧
    (∀ x y, (passes (2 ^ M) k).horizontal x y =
      decide (x < 2 ^ M ∧ (y = 2 ^ M ∨
        (y < 2 ^ M ∧ 2 ^ (M - k / 2) ∣ y ∧
          hAuto (x / 2 ^ (M - k / 2)) (y / 2 ^ (M - k / 2)) = true)))) := by
  induction k with
  | zero =>
    dsimp only [passes, boundary]
    have h01 : (0 + 1) / 2 = 0 := by decide
    simp only [Nat.sub_zero, h01]
    constructor <;> intro x y
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨rfl | rfl, hy⟩
        · exact ⟨hy, Or.inr ⟨Nat.two_pow_pos M, dvd_zero _, by simp [hAuto_zero_y]⟩⟩
        · exact ⟨hy, Or.inl rfl⟩
      · rintro ⟨hy, rfl | ⟨hx, hdvd, _⟩⟩
        · exact ⟨Or.inr rfl, hy⟩
        · exact ⟨Or.inl (Nat.eq_zero_of_dvd_of_lt hdvd hx), hy⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · exact ⟨hx, Or.inr ⟨Nat.two_pow_pos M, dvd_zero _, by simp [hAuto_zero_y]⟩⟩
        · exact ⟨hx, Or.inl rfl⟩
      · rintro ⟨hx, rfl | ⟨hy, hdvd, _⟩⟩
        · exact ⟨Or.inr rfl, hx⟩
        · exact ⟨Or.inl (Nat.eq_zero_of_dvd_of_lt hdvd hy), hx⟩
  | succ k ih =>
    obtain ⟨ihV, ihH⟩ := ih (by omega)
    set d := 2 ^ M / 2 ^ (k / 2 + 1) with hd_def
    have hd_eq : d = 2 ^ (M - (k / 2 + 1)) := by
      rw [hd_def, Nat.pow_div (by omega) (by omega)]
    have hd_pos : 0 < d := by rw [hd_eq]; exact Nat.two_pow_pos _
    have h2d : 2 * d = 2 ^ (M - k / 2) := by
      rw [hd_eq, ← Nat.pow_succ']; congr 1; omega
    by_cases hpar : k % 2 = 0
    · have hup : decide (k % 2 = 0) = true := by simp [hpar]
      have hpx_old : 2 ^ (M - (k + 1) / 2) = 2 * d := by rw [h2d]; congr 1; omega
      have hpy_old : 2 ^ (M - k / 2) = 2 * d := h2d.symm
      have hpx_new : 2 ^ (M - (k + 1 + 1) / 2) = d := by rw [hd_eq]; congr 1; omega
      have hpy_new : 2 ^ (M - (k + 1) / 2) = 2 * d := hpx_old
      simp only [passes, weave, hup, ↓reduceIte, ← hd_def]
      constructor
      · intro x y
        rw [ihV x y, hpx_old, hpx_new]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hys : y < 2 ^ M
        · by_cases hxs : x < 2 ^ M
          · by_cases hmod : x % (2 * d) = d
            · have hnot2d : ¬ (2 * d ∣ x) := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
              have hdiv := Nat.div_add_mod x (2 * d)
              rw [hmod] at hdiv
              have hx_eq : x = d * (2 * (x / (2 * d)) + 1) := by linarith
              have hd_dvd : d ∣ x := ⟨2 * (x / (2 * d)) + 1, hx_eq⟩
              have hxpos : 0 < x := by rw [← hdiv]; omega
              have hxne : x ≠ 2 ^ M := by omega
              have hpen : penDown (fun j => (passes (2 ^ M) k).horizontal x j) y =
                  hAuto (y / (2 * d)) (x / d) := by
                have hcongr : penDown (fun j => (passes (2 ^ M) k).horizontal x j) y =
                    penDown (fun j => decide (2 * d ∣ j ∧ hAuto (x / (2 * d)) (j / (2 * d)) = true)) y := by
                  apply penDown_congr
                  intro t _ hty
                  rw [ihH x t, hpy_old]
                  have hts : t < 2 ^ M := by omega
                  have htne : t ≠ 2 ^ M := by omega
                  apply Bool.eq_iff_iff.mpr
                  simp only [decide_eq_true_eq, hxs, hts, htne, false_or, true_and]
                rw [hcongr, penDown_scaled (2 * d) (by omega), penDown_hAuto]
                congr 1
                have hxd : x / d = 2 * (x / (2 * d)) + 1 := by
                  conv_lhs => rw [hx_eq]
                  exact Nat.mul_div_right _ hd_pos
                exact hxd.symm
              simp only [hys, hxs, hxne, hxpos, hmod, hnot2d, hd_dvd, hpen,
                false_and, false_or, true_and, and_true]
            · have hd_iff : d ∣ x ↔ 2 * d ∣ x := by
                constructor
                · rintro ⟨q, rfl⟩
                  rcases Nat.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
                  · exact ⟨r, by ring⟩
                  · exfalso; apply hmod
                    have : d * (2 * r + 1) = (2 * d) * r + d := by ring
                    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                · rintro ⟨q, rfl⟩; exact ⟨2 * q, by ring⟩
              have hxne : x ≠ 2 ^ M := by omega
              simp only [hys, hxs, hxne, hmod, and_false, false_and, or_false, false_or, true_and]
              by_cases h2dvd : 2 * d ∣ x
              · have hdvd : d ∣ x := hd_iff.mpr h2dvd
                simp only [h2dvd, hdvd, true_and]
                rcases h2dvd with ⟨q, rfl⟩
                have h1 : 2 * d * q / (2 * d) = q := Nat.mul_div_right q (by omega)
                have h2 : 2 * d * q / d = 2 * q := by
                  have : 2 * d * q = d * (2 * q) := by ring
                  rw [this, Nat.mul_div_right _ hd_pos]
                rw [h1, h2, hAuto_even_y]
                have h3 : y / (2 * d) / 2 = y / (2 * (2 * d)) := by
                  rw [Nat.div_div_eq_div_mul]; ring_nf
                rw [h3]
              · have hnd : ¬ (d ∣ x) := fun h => h2dvd (hd_iff.mp h)
                simp [h2dvd, hnd]
          · simp [hys, hxs]
        · simp [hys]
      · intro x y
        rw [ihH x y, hpy_old, hpy_new]
    · have hup : decide (k % 2 = 0) = false := by simp [hpar]
      have hpx_old : 2 ^ (M - (k + 1) / 2) = d := by rw [hd_eq]; congr 1; omega
      have hpy_old : 2 ^ (M - k / 2) = 2 * d := h2d.symm
      have hpx_new : 2 ^ (M - (k + 1 + 1) / 2) = d := by rw [hd_eq]; congr 1; omega
      have hpy_new : 2 ^ (M - (k + 1) / 2) = d := hpx_old
      simp only [passes, weave, hup, Bool.false_eq_true, ↓reduceIte, ← hd_def]
      constructor
      · intro x y
        rw [ihV x y, hpx_old, hpx_new]
      · intro x y
        rw [ihH x y, hpy_old, hpy_new]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hxs : x < 2 ^ M
        · by_cases hys : y < 2 ^ M
          · by_cases hmod : y % (2 * d) = d
            · have hnot2d : ¬ (2 * d ∣ y) := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
              have hdiv := Nat.div_add_mod y (2 * d)
              rw [hmod] at hdiv
              have hy_eq : y = d * (2 * (y / (2 * d)) + 1) := by linarith
              have hd_dvd : d ∣ y := ⟨2 * (y / (2 * d)) + 1, hy_eq⟩
              have hypos : 0 < y := by rw [← hdiv]; omega
              have hyne : y ≠ 2 ^ M := by omega
              have hpen : penDown (fun i => (passes (2 ^ M) k).vertical i y) x =
                  hAuto (x / d) (y / d) := by
                have hcongr : penDown (fun i => (passes (2 ^ M) k).vertical i y) x =
                    penDown (fun i => decide (d ∣ i ∧ hAuto (y / (2 * d)) (i / d) = true)) x := by
                  apply penDown_congr
                  intro t _ htx
                  rw [ihV t y, hpx_old]
                  have hts : t < 2 ^ M := by omega
                  have htne : t ≠ 2 ^ M := by omega
                  apply Bool.eq_iff_iff.mpr
                  simp only [decide_eq_true_eq, hys, hts, htne, false_or, true_and]
                rw [hcongr, penDown_scaled d hd_pos, penDown_hAuto]
                congr 1
                have hyd : y / d = 2 * (y / (2 * d)) + 1 := by
                  conv_lhs => rw [hy_eq]
                  exact Nat.mul_div_right _ hd_pos
                exact hyd.symm
              simp only [hxs, hys, hyne, hypos, hmod, hnot2d, hd_dvd, hpen,
                false_and, false_or, true_and, and_true]
            · have hd_iff : d ∣ y ↔ 2 * d ∣ y := by
                constructor
                · rintro ⟨q, rfl⟩
                  rcases Nat.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
                  · exact ⟨r, by ring⟩
                  · exfalso; apply hmod
                    have : d * (2 * r + 1) = (2 * d) * r + d := by ring
                    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                · rintro ⟨q, rfl⟩; exact ⟨2 * q, by ring⟩
              have hyne : y ≠ 2 ^ M := by omega
              simp only [hxs, hys, hyne, hmod, and_false, false_and, or_false, false_or, true_and]
              by_cases h2dvd : 2 * d ∣ y
              · have hdvd : d ∣ y := hd_iff.mpr h2dvd
                simp only [h2dvd, hdvd, true_and]
                rcases h2dvd with ⟨q, rfl⟩
                have h1 : 2 * d * q / (2 * d) = q := Nat.mul_div_right q (by omega)
                have h2 : 2 * d * q / d = 2 * q := by
                  have : 2 * d * q = d * (2 * q) := by ring
                  rw [this, Nat.mul_div_right _ hd_pos]
                rw [h1, h2, hAuto_even_y]
                have h3 : x / d / 2 = x / (2 * d) := by
                  rw [Nat.div_div_eq_div_mul]; ring_nf
                rw [h3]
              · have hnd : ¬ (d ∣ y) := fun h => h2dvd (hd_iff.mp h)
                simp [h2dvd, hnd]
          · simp [hxs, hys]
        · simp [hxs]

private lemma penDown_ne_implies (f : ℕ → Bool) (j : ℕ) (h : penDown f (j + 1) ≠ penDown f j) :
    f (j + 1) = true := by
  rw [penDown_succ] at h
  cases hf : f (j + 1)
  · simp [hf] at h
  · rfl

private lemma passes_nocorner (M k : ℕ) (hk : k ≤ 2 * M) :
    ∀ x y, 0 < x → x < 2 ^ M → 0 < y → y < 2 ^ M →
      ((passes (2 ^ M) k).vertical x (y - 1) ≠ (passes (2 ^ M) k).vertical x y →
        (passes (2 ^ M) k).horizontal (x - 1) y = true ∧ (passes (2 ^ M) k).horizontal x y = true) ∧
      ((passes (2 ^ M) k).horizontal (x - 1) y ≠ (passes (2 ^ M) k).horizontal x y →
        (passes (2 ^ M) k).vertical x (y - 1) = true ∧ (passes (2 ^ M) k).vertical x y = true) := by
  induction k with
  | zero =>
    intro x y hx1 hxs hy1 hys
    simp only [passes, boundary]
    have : x ≠ 0 ∧ x ≠ 2 ^ M ∧ y ≠ 0 ∧ y ≠ 2 ^ M := by omega
    simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
  | succ k ih =>
    have ih' := ih (by omega)
    have hspec := passes_spec M k (by omega)
    set d := 2 ^ M / 2 ^ (k / 2 + 1) with hd_def
    have hd_eq : d = 2 ^ (M - (k / 2 + 1)) := by
      rw [hd_def, Nat.pow_div (by omega) (by omega)]
    have hd_pos : 0 < d := by rw [hd_eq]; exact Nat.two_pow_pos _
    have h2d : 2 * d = 2 ^ (M - k / 2) := by
      rw [hd_eq, ← Nat.pow_succ']; congr 1; omega
    intro x y hx1 hxs hy1 hys
    by_cases hpar : k % 2 = 0
    · have hup : decide (k % 2 = 0) = true := by simp [hpar]
      simp only [passes, weave, hup, ↓reduceIte, ← hd_def]
      by_cases hmod : x % (2 * d) = d
      · have hdiv_eq : (x - 1) / (2 * d) = x / (2 * d) := by
          have := Nat.div_add_mod x (2 * d)
          have h1 : x - 1 = (2 * d) * (x / (2 * d)) + (d - 1) := by omega
          have hpos : 0 < 2 * d := by omega
          have hlt : d - 1 < 2 * d := by omega
          rw [h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hH_eq : (passes (2 ^ M) k).horizontal (x - 1) y = (passes (2 ^ M) k).horizontal x y := by
          rw [hspec.2 (x - 1) y, hspec.2 x y, ← h2d, hdiv_eq]
          have hx1s : x - 1 < 2 ^ M := by omega
          simp [hx1s, hxs]
        have hpx : 2 ^ (M - (k + 1) / 2) = 2 * d := by rw [h2d]; congr 1; omega
        have hnot2d : ¬ (2 * d ∣ x) := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
        have hxne : x ≠ 2 ^ M := by omega
        have hv_old_y1 : (passes (2 ^ M) k).vertical x (y - 1) = false := by
          rw [hspec.1 x (y - 1), hpx]; simp [hxne, hnot2d]
        have hv_old_y : (passes (2 ^ M) k).vertical x y = false := by
          rw [hspec.1 x y, hpx]; simp [hxne, hnot2d]
        constructor
        · intro hne
          have hys1 : y - 1 < 2 ^ M := by omega
          simp only [hv_old_y1, hv_old_y, hx1, hxs, hmod, hys1, hys, decide_true,
            Bool.false_or, Bool.true_and, and_self] at hne
          obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
          simp only [Nat.succ_sub_one] at hne
          have hHy := penDown_ne_implies _ y' hne.symm
          exact ⟨hH_eq.trans hHy, hHy⟩
        · intro hne; exact absurd hH_eq hne
      · have hint : decide (0 < x ∧ x < 2 ^ M ∧ x % (2 * d) = d) = false := by simp [hmod]
        simp only [hint, Bool.false_and, Bool.or_false]
        exact ih' x y hx1 hxs hy1 hys
    · have hup : decide (k % 2 = 0) = false := by simp [hpar]
      simp only [passes, weave, hup, Bool.false_eq_true, ↓reduceIte, ← hd_def]
      by_cases hmod : y % (2 * d) = d
      · have hdiv_eq : (y - 1) / (2 * d) = y / (2 * d) := by
          have := Nat.div_add_mod y (2 * d)
          have h1 : y - 1 = (2 * d) * (y / (2 * d)) + (d - 1) := by omega
          have hpos : 0 < 2 * d := by omega
          have hlt : d - 1 < 2 * d := by omega
          rw [h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hpx : 2 ^ (M - (k + 1) / 2) = d := by rw [hd_eq]; congr 1; omega
        have hV_eq : (passes (2 ^ M) k).vertical x (y - 1) = (passes (2 ^ M) k).vertical x y := by
          rw [hspec.1 x (y - 1), hspec.1 x y, hpx, hdiv_eq]
          have hy1s : y - 1 < 2 ^ M := by omega
          simp [hy1s, hys]
        have hnot2d : ¬ (2 * d ∣ y) := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
        have hyne : y ≠ 2 ^ M := by omega
        have hh_old_x1 : (passes (2 ^ M) k).horizontal (x - 1) y = false := by
          rw [hspec.2 (x - 1) y, ← h2d]; simp [hyne, hnot2d]
        have hh_old_x : (passes (2 ^ M) k).horizontal x y = false := by
          rw [hspec.2 x y, ← h2d]; simp [hyne, hnot2d]
        constructor
        · intro hne; exact absurd hV_eq hne
        · intro hne
          have hxs1 : x - 1 < 2 ^ M := by omega
          simp only [hh_old_x1, hh_old_x, hy1, hys, hmod, hxs1, hxs, decide_true,
            Bool.false_or, Bool.true_and, and_self] at hne
          obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
          simp only [Nat.succ_sub_one] at hne
          have hVx := penDown_ne_implies _ x' hne.symm
          exact ⟨hV_eq.trans hVx, hVx⟩
      · have hint : decide (0 < y ∧ y < 2 ^ M ∧ y % (2 * d) = d) = false := by simp [hmod]
        simp only [hint, Bool.false_and, Bool.or_false]
        exact ih' x y hx1 hxs hy1 hys

/-! ## Section 4: Rectangular-Component Bijection `a n = #{bottom-left corners}` -/

private def leftMost (v : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | x + 1, y => if v (x + 1) y then x + 1 else leftMost v x y

private def botMost (h : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, y + 1 => if h x (y + 1) then y + 1 else botMost h x y

private lemma leftMost_le (v : ℕ → ℕ → Bool) (x y : ℕ) : leftMost v x y ≤ x := by
  induction x with
  | zero => exact le_refl 0
  | succ x ih => unfold leftMost; split_ifs <;> omega

private lemma botMost_le (h : ℕ → ℕ → Bool) (x y : ℕ) : botMost h x y ≤ y := by
  induction y with
  | zero => exact le_refl 0
  | succ y ih => unfold botMost; split_ifs <;> omega

private lemma v_leftMost (v : ℕ → ℕ → Bool) (hv0 : v 0 y = true) (x : ℕ) :
    v (leftMost v x y) y = true := by
  induction x with
  | zero => exact hv0
  | succ x ih =>
    unfold leftMost
    split_ifs with h
    · exact h
    · exact ih

private lemma h_botMost (h : ℕ → ℕ → Bool) (hh0 : h x 0 = true) (y : ℕ) :
    h x (botMost h x y) = true := by
  induction y with
  | zero => exact hh0
  | succ y ih =>
    unfold botMost
    split_ifs with h1
    · exact h1
    · exact ih

private lemma leftMost_eq_self (v : ℕ → ℕ → Bool) (x y : ℕ) (hv : v x y = true) :
    leftMost v x y = x := by
  cases x with
  | zero => rfl
  | succ x => simp [leftMost, hv]

private lemma botMost_eq_self (h : ℕ → ℕ → Bool) (x y : ℕ) (hh : h x y = true) :
    botMost h x y = y := by
  cases y with
  | zero => rfl
  | succ y => simp [botMost, hh]

private lemma botMost_eq_of_v_false {s : ℕ} {v h : ℕ → ℕ → Bool}
    (hnc : ∀ x y, 0 < x → x < s → 0 < y → y < s →
      (v x (y - 1) ≠ v x y → h (x - 1) y = true ∧ h x y = true) ∧
      (h (x - 1) y ≠ h x y → v x (y - 1) = true ∧ v x y = true))
    (x y : ℕ) (hx : x + 1 < s) (hy : y < s) (hv : v (x + 1) y = false) :
    botMost h (x + 1) y = botMost h x y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    have hc := hnc (x + 1) (y + 1) (by omega) hx (by omega) hy
    simp only [Nat.add_sub_cancel] at hc
    have hheq : h x (y + 1) = h (x + 1) (y + 1) := by
      by_contra hne
      have := (hc.2 hne).2
      rw [hv] at this; cases this
    simp only [botMost, ← hheq]
    split_ifs with hh
    · rfl
    · have hvy : v (x + 1) y = false := by
        by_contra hne
        have hvne : v (x + 1) y ≠ v (x + 1) (y + 1) := by rw [hv]; exact hne
        exact hh (hc.1 hvne).1
      exact ih (by omega) hvy

private lemma leftMost_eq_of_h_false {s : ℕ} {v h : ℕ → ℕ → Bool}
    (hnc : ∀ x y, 0 < x → x < s → 0 < y → y < s →
      (v x (y - 1) ≠ v x y → h (x - 1) y = true ∧ h x y = true) ∧
      (h (x - 1) y ≠ h x y → v x (y - 1) = true ∧ v x y = true))
    (x y : ℕ) (hx : x < s) (hy : y + 1 < s) (hh : h x (y + 1) = false) :
    leftMost v x (y + 1) = leftMost v x y := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have hc := hnc (x + 1) (y + 1) (by omega) hx (by omega) hy
    simp only [Nat.add_sub_cancel] at hc
    have hveq : v (x + 1) y = v (x + 1) (y + 1) := by
      by_contra hne
      have := (hc.1 hne).2
      rw [hh] at this; cases this
    simp only [leftMost, ← hveq]
    split_ifs with hv
    · rfl
    · have hhx : h x (y + 1) = false := by
        by_contra hne
        have hhne : h x (y + 1) ≠ h (x + 1) (y + 1) := by rw [hh]; exact hne
        exact hv (hc.2 hhne).1
      exact ih (by omega) hhx

private lemma a_eq_corner_sum (n : ℕ) :
    a n = ∑ x ∈ Finset.range (side n), ∑ y ∈ Finset.range (side n),
      if (grid n).vertical x y && (grid n).horizontal x y then 1 else 0 := by
  let M := (n + 1) / 2
  have hs : side n = 2 ^ M := rfl
  have hn2M : n ≤ 2 * M := by dsimp [M]; omega
  have hspec := passes_spec M n hn2M
  have hnc := passes_nocorner M n hn2M
  let v := (grid n).vertical
  let h := (grid n).horizontal
  have hv0 : ∀ y < side n, v 0 y = true := by
    intro y hy; rw [hs] at hy; dsimp [v, grid]; rw [hs, hspec.1]
    simp [hy, Nat.two_pow_pos M, hAuto_zero_y]
  have hh0 : ∀ x < side n, h x 0 = true := by
    intro x hx; rw [hs] at hx; dsimp [h, grid]; rw [hs, hspec.2]
    simp [hx, Nat.two_pow_pos M, hAuto_zero_y]
  let canon : Fin (side n) × Fin (side n) → Fin (side n) × Fin (side n) :=
    fun u => (⟨leftMost v u.1.1 u.2.1, lt_of_le_of_lt (leftMost_le v u.1.1 u.2.1) u.1.2⟩,
              ⟨botMost h u.1.1 u.2.1, lt_of_le_of_lt (botMost_le h u.1.1 u.2.1) u.2.2⟩)
  have hcanon_adj : ∀ u w : Fin (side n) × Fin (side n), (cells n).Adj u w → canon u = canon w := by
    have hdir : ∀ u w : Fin (side n) × Fin (side n),
        (((w.1 : ℕ) = (u.1 : ℕ) + 1 ∧ w.2 = u.2 ∧ v w.1 w.2 = false) ∨
         ((w.2 : ℕ) = (u.2 : ℕ) + 1 ∧ w.1 = u.1 ∧ h w.1 w.2 = false)) →
        canon u = canon w := by
      rintro ⟨⟨ux, hux⟩, ⟨uy, huy⟩⟩ ⟨⟨wx, hwx⟩, ⟨wy, hwy⟩⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · dsimp only at h1 h2 h3
        have hwy' : wy = uy := congrArg Fin.val h2
        subst hwy'; subst h1
        apply Prod.ext <;> apply Fin.ext <;> dsimp only [canon]
        · simp [leftMost, h3]
        · exact (botMost_eq_of_v_false hnc ux wy hwx hwy h3).symm
      · dsimp only at h1 h2 h3
        have hwx' : wx = ux := congrArg Fin.val h2
        subst hwx'; subst h1
        apply Prod.ext <;> apply Fin.ext <;> dsimp only [canon]
        · exact (leftMost_eq_of_h_false hnc wx uy hwx hwy h3).symm
        · simp [botMost, h3]
    intro u w hadj
    simp only [cells, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨_, h1 | h2⟩
    · exact hdir u w h1
    · exact (hdir w u h2).symm
  have hcanon_reach : ∀ u w, (cells n).Reachable u w → canon u = canon w := by
    intro u w ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hcanon_adj _ _ hadj).trans ih
  have hreach_left : ∀ (x : ℕ) (hx : x < side n) (y : Fin (side n)),
      (cells n).Reachable (⟨x, hx⟩, y)
        (⟨leftMost v x y.1, lt_of_le_of_lt (leftMost_le v x y.1) hx⟩, y) := by
    intro x hx y
    induction x with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ x ih =>
      by_cases hvx : v (x + 1) y.1 = true
      · have hl : leftMost v (x + 1) y.1 = x + 1 := leftMost_eq_self v (x + 1) y.1 hvx
        have hfin : (⟨leftMost v (x + 1) y.1, lt_of_le_of_lt (leftMost_le v (x + 1) y.1) hx⟩ : Fin (side n)) = ⟨x + 1, hx⟩ :=
          Fin.ext hl
        rw [hfin]
      · have hvxf : v (x + 1) y.1 = false := Bool.eq_false_iff.mpr hvx
        have hadj : (cells n).Adj (⟨x + 1, hx⟩, y) (⟨x, by omega⟩, y) := by
          simp only [cells, SimpleGraph.fromRel_adj]
          exact ⟨fun he => by have := congrArg (fun p => p.1.1) he; dsimp at this; omega,
            Or.inr (Or.inl ⟨trivial, trivial, hvxf⟩)⟩
        have hl : leftMost v (x + 1) y.1 = leftMost v x y.1 := by simp [leftMost, hvxf]
        have hstep := SimpleGraph.Adj.reachable hadj
        have hih := ih (by omega)
        have hfin : (⟨leftMost v (x + 1) y.1, lt_of_le_of_lt (leftMost_le v (x + 1) y.1) hx⟩ : Fin (side n)) =
            ⟨leftMost v x y.1, lt_of_le_of_lt (leftMost_le v x y.1) (by omega)⟩ := Fin.ext hl
        rw [hfin]
        exact hstep.trans hih
  have hreach_bot : ∀ (x : Fin (side n)) (y : ℕ) (hy : y < side n),
      (cells n).Reachable (x, ⟨y, hy⟩)
        (x, ⟨botMost h x.1 y, lt_of_le_of_lt (botMost_le h x.1 y) hy⟩) := by
    intro x y hy
    induction y with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ y ih =>
      by_cases hhy : h x.1 (y + 1) = true
      · have hb : botMost h x.1 (y + 1) = y + 1 := botMost_eq_self h x.1 (y + 1) hhy
        have hfin : (⟨botMost h x.1 (y + 1), lt_of_le_of_lt (botMost_le h x.1 (y + 1)) hy⟩ : Fin (side n)) = ⟨y + 1, hy⟩ :=
          Fin.ext hb
        rw [hfin]
      · have hhyf : h x.1 (y + 1) = false := Bool.eq_false_iff.mpr hhy
        have hadj : (cells n).Adj (x, ⟨y + 1, hy⟩) (x, ⟨y, by omega⟩) := by
          simp only [cells, SimpleGraph.fromRel_adj]
          exact ⟨fun he => by have := congrArg (fun p => p.2.1) he; dsimp at this; omega,
            Or.inr (Or.inr ⟨trivial, trivial, hhyf⟩)⟩
        have hb : botMost h x.1 (y + 1) = botMost h x.1 y := by simp [botMost, hhyf]
        have hstep := SimpleGraph.Adj.reachable hadj
        have hih := ih (by omega)
        have hfin : (⟨botMost h x.1 (y + 1), lt_of_le_of_lt (botMost_le h x.1 (y + 1)) hy⟩ : Fin (side n)) =
            ⟨botMost h x.1 y, lt_of_le_of_lt (botMost_le h x.1 y) (by omega)⟩ := Fin.ext hb
        rw [hfin]
        exact hstep.trans hih
  have hreach_canon : ∀ u : Fin (side n) × Fin (side n), (cells n).Reachable u (canon u) := by
    intro u
    let mid : Fin (side n) × Fin (side n) :=
      (⟨leftMost v u.1.1 u.2.1, lt_of_le_of_lt (leftMost_le v u.1.1 u.2.1) u.1.2⟩, u.2)
    have hr1 : (cells n).Reachable u mid := hreach_left u.1.1 u.1.2 u.2
    have hceq := hcanon_reach u mid hr1
    have hbot_eq : botMost h mid.1.1 u.2.1 = botMost h u.1.1 u.2.1 :=
      (congrArg (fun p => p.2.1) hceq).symm
    have hr2 := hreach_bot mid.1 u.2.1 u.2.2
    have hfin : (mid.1, (⟨botMost h mid.1.1 u.2.1, lt_of_le_of_lt (botMost_le h mid.1.1 u.2.1) u.2.2⟩ : Fin (side n))) =
        canon u := by
      apply Prod.ext
      · rfl
      · exact Fin.ext hbot_eq
    rw [hfin] at hr2
    exact hr1.trans hr2
  have hcanon_isCorner : ∀ u : Fin (side n) × Fin (side n),
      v (canon u).1.1 (canon u).2.1 = true ∧ h (canon u).1.1 (canon u).2.1 = true := by
    intro u
    have hc := hcanon_reach u (canon u) (hreach_canon u)
    have hl : leftMost v (canon u).1.1 (canon u).2.1 = (canon u).1.1 :=
      (congrArg (fun p => p.1.1) hc).symm
    have hb : botMost h (canon u).1.1 (canon u).2.1 = (canon u).2.1 :=
      (congrArg (fun p => p.2.1) hc).symm
    refine ⟨?_, ?_⟩
    · rw [← hl]; exact v_leftMost v (hv0 _ (canon u).2.2) _
    · rw [← hb]; exact h_botMost h (hh0 _ (canon u).1.2) _
  let Corners := {u : Fin (side n) × Fin (side n) // (v u.1.1 u.2.1 && h u.1.1 u.2.1) = true}
  have hequiv : (cells n).ConnectedComponent ≃ Corners :=
    { toFun := SimpleGraph.ConnectedComponent.lift
        (fun u => ⟨canon u, by have ⟨h1, h2⟩ := hcanon_isCorner u; simp [h1, h2]⟩)
        (fun u w p _ => Subtype.ext (hcanon_reach u w ⟨p⟩))
      invFun := fun c => (cells n).connectedComponentMk c.1
      left_inv := fun c => by
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h u =>
          exact SimpleGraph.ConnectedComponent.sound (hreach_canon u).symm
      right_inv := fun ⟨u, hu⟩ => by
        simp only [Bool.and_eq_true] at hu
        apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> dsimp only [canon]
        · exact leftMost_eq_self v u.1.1 u.2.1 hu.1
        · exact botMost_eq_self h u.1.1 u.2.1 hu.2 }
  unfold a
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_filter]
  have h1 : (∑ x : Fin (side n) × Fin (side n), if (v x.1.1 x.2.1 && h x.1.1 x.2.1) = true then 1 else 0) =
      ∑ x : Fin (side n), ∑ y : Fin (side n), if (v x.1 y.1 && h x.1 y.1) = true then 1 else 0 := by
    rw [Fintype.sum_prod_type]
  rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun x => ∑ y : Fin (side n), if (v x y.1 && h x y.1) = true then 1 else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun y => if (v x y && h x y) = true then 1 else 0)]

/-! ## Section 5: Running-XOR Identity and Exact First Differences `2 * (a (n+1) - a n) = B n + Odd n` -/

private lemma run_xor_sum (f p : ℕ → Bool) (hf0 : f 0 = true) (hp0 : p 0 = true)
    (hp : ∀ k, p (k + 1) = xor (p k) (f (k + 1))) (N : ℕ) (hN : 0 < N) :
    2 * (∑ k ∈ Finset.range N, if (f k && p k) = true then 1 else 0) =
      (∑ k ∈ Finset.range N, if f k = true then 1 else 0) + (if p (N - 1) = true then 1 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, Finset.sum_range_one, hf0, hp0, Bool.and_self, ↓reduceIte]
  | succ m ih =>
    have ih' := ih (by omega)
    simp only [Nat.add_sub_cancel] at ih' ⊢
    rw [Finset.sum_range_succ (fun k => if (f k && p k) = true then 1 else 0),
        Finset.sum_range_succ (fun k => if f k = true then 1 else 0)]
    have hstep := hp m
    cases hf : f (m + 1) <;> cases hpm : p m <;>
      simp only [hf, hpm, hstep, Bool.and_false, Bool.and_true,
        Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true] at ih' ⊢ <;> omega

private def sqSum (q : Fin 51) (m : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (2 ^ m), ∑ y ∈ Finset.range (2 ^ m), if out (run q m x y) then 1 else 0

private def rectSum (q : Fin 51) (m : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (2 ^ m), ∑ y ∈ Finset.range (2 ^ (m + 1)), if out (run q (m + 1) x y) then 1 else 0

private def oddRightSum (q : Fin 51) (m : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (2 ^ m), if out (run q (m + 1) (2 ^ (m + 1) - 1) (2 * r + 1)) then 1 else 0

private def oddTopSum (q : Fin 51) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 ^ (m + 1)), if out (run q (m + 2) (2 ^ (m + 1) - 1) (2 * i + 1)) then 1 else 0

private def Bseq (n : ℕ) : ℕ :=
  if n % 2 = 0 then sqSum 0 (n / 2) else rectSum 0 (n / 2)

private def Oddseq (n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n % 2 = 1 then oddRightSum 0 (n / 2)
  else oddTopSum 0 (n / 2 - 1)

private lemma sum_range_two_mul (m : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.range (2 * m), f x =
      (∑ i ∈ Finset.range m, f (2 * i)) + (∑ i ∈ Finset.range m, f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    omega

private lemma a_even_eq (m : ℕ) :
    a (2 * m) = ∑ x ∈ Finset.range (2 ^ m), ∑ y ∈ Finset.range (2 ^ m),
      if hAuto (y / 2) x && hAuto x y then 1 else 0 := by
  rw [a_eq_corner_sum (2 * m)]
  have hs : side (2 * m) = 2 ^ m := by dsimp [side]; congr 1; omega
  rw [hs]
  have hspec := passes_spec m (2 * m) (le_refl _)
  have hpx : 2 ^ (m - (2 * m + 1) / 2) = 1 := by
    have : m - (2 * m + 1) / 2 = 0 := by omega
    rw [this]; rfl
  have hpy : 2 ^ (m - 2 * m / 2) = 1 := by
    have : m - 2 * m / 2 = 0 := by omega
    rw [this]; rfl
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_range] at hx hy
  have hv : (grid (2 * m)).vertical x y = hAuto (y / 2) x := by
    dsimp [grid]; rw [hs, hspec.1, hpx]
    have hxne : x ≠ 2 ^ m := by omega
    simp [hx, hy, hxne]
  have hh : (grid (2 * m)).horizontal x y = hAuto x y := by
    dsimp [grid]; rw [hs, hspec.2, hpy]
    have hyne : y ≠ 2 ^ m := by omega
    simp [hx, hy, hyne]
  rw [hv, hh]

private lemma a_odd_eq (m : ℕ) :
    a (2 * m + 1) = ∑ x ∈ Finset.range (2 ^ (m + 1)), ∑ r ∈ Finset.range (2 ^ m),
      if hAuto r x && hAuto (x / 2) r then 1 else 0 := by
  rw [a_eq_corner_sum (2 * m + 1)]
  have hs : side (2 * m + 1) = 2 ^ (m + 1) := by dsimp [side]; congr 1; omega
  rw [hs]
  have hspec := passes_spec (m + 1) (2 * m + 1) (by omega)
  have hpx : 2 ^ (m + 1 - (2 * m + 1 + 1) / 2) = 1 := by
    have : m + 1 - (2 * m + 1 + 1) / 2 = 0 := by omega
    rw [this]; rfl
  have hpy : 2 ^ (m + 1 - (2 * m + 1) / 2) = 2 := by
    have : m + 1 - (2 * m + 1) / 2 = 1 := by omega
    rw [this]; rfl
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [hp, sum_range_two_mul]
  have hodd_zero : ∑ r ∈ Finset.range (2 ^ m),
      (if (grid (2 * m + 1)).vertical x (2 * r + 1) && (grid (2 * m + 1)).horizontal x (2 * r + 1) then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hh : (grid (2 * m + 1)).horizontal x (2 * r + 1) = false := by
      dsimp [grid]; rw [hs, hspec.2, hpy]
      have hne : 2 * r + 1 ≠ 2 ^ (m + 1) := by omega
      have hnd : ¬ (2 ∣ 2 * r + 1) := by omega
      simp [hne, hnd]
    simp [hh]
  rw [hodd_zero, Nat.add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  have hv : (grid (2 * m + 1)).vertical x (2 * r) = hAuto r x := by
    dsimp [grid]; rw [hs, hspec.1, hpx]
    have hxne : x ≠ 2 ^ (m + 1) := by omega
    have hrlt : 2 * r < 2 ^ (m + 1) := by omega
    have hdiv : 2 * r / 2 = r := by omega
    simp [hx, hrlt, hxne, hdiv]
  have hh : (grid (2 * m + 1)).horizontal x (2 * r) = hAuto (x / 2) r := by
    dsimp [grid]; rw [hs, hspec.2, hpy]
    have hne : 2 * r ≠ 2 ^ (m + 1) := by omega
    have hrlt : 2 * r < 2 ^ (m + 1) := by omega
    have hdiv : 2 * r / 2 = r := by omega
    simp [hx, hrlt, hne, hdiv]
  rw [hv, hh]

private lemma a_zero_eq : a 0 = 1 := by
  have h := a_even_eq 0
  simp only [Nat.mul_zero, pow_zero, Finset.sum_range_one, Nat.zero_div, hAuto_zero_x,
    Bool.and_self, ↓reduceIte] at h
  exact h

private lemma two_mul_a_diff_even (m : ℕ) :
    2 * a (2 * m + 1) = 2 * a (2 * m) + Bseq (2 * m) + Oddseq (2 * m) := by
  rw [a_odd_eq m, a_even_eq m]
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [hp, sum_range_two_mul]
  have heven : ∑ i ∈ Finset.range (2 ^ m), ∑ r ∈ Finset.range (2 ^ m),
      (if hAuto r (2 * i) && hAuto (2 * i / 2) r then 1 else 0) =
      ∑ x ∈ Finset.range (2 ^ m), ∑ y ∈ Finset.range (2 ^ m),
      (if hAuto (y / 2) x && hAuto x y then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    have hdiv : 2 * i / 2 = i := by omega
    rw [hAuto_even_y, hdiv]
  rw [heven, Nat.mul_add]
  have hodd : 2 * ∑ i ∈ Finset.range (2 ^ m), ∑ r ∈ Finset.range (2 ^ m),
      (if hAuto r (2 * i + 1) && hAuto ((2 * i + 1) / 2) r then 1 else 0) =
      (∑ i ∈ Finset.range (2 ^ m), ∑ r ∈ Finset.range (2 ^ m), if hAuto i r then 1 else 0) +
      (∑ i ∈ Finset.range (2 ^ m), if hAuto (2 ^ m - 1) (2 * i + 1) then 1 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiv : (2 * i + 1) / 2 = i := by omega
    have hsw : ∑ r ∈ Finset.range (2 ^ m), (if hAuto r (2 * i + 1) && hAuto ((2 * i + 1) / 2) r then 1 else 0) =
        ∑ r ∈ Finset.range (2 ^ m), (if hAuto i r && hAuto r (2 * i + 1) then 1 else 0) := by
      refine Finset.sum_congr rfl fun r _ => by rw [hdiv, Bool.and_comm]
    rw [hsw]
    exact run_xor_sum (fun r => hAuto i r) (fun r => hAuto r (2 * i + 1))
      (hAuto_zero_y i) (hAuto_zero_x _) (fun k => hAuto_odd_y_succ k i) (2 ^ m) (Nat.two_pow_pos m)
  rw [hodd]
  have hB : Bseq (2 * m) = ∑ i ∈ Finset.range (2 ^ m), ∑ r ∈ Finset.range (2 ^ m), if hAuto i r then 1 else 0 := by
    unfold Bseq sqSum
    have hm : 2 * m % 2 = 0 := by omega
    have hd : 2 * m / 2 = m := by omega
    simp only [hm, ↓reduceIte, hd]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hi hr
    rw [hAuto_eq_run m i r hi hr]
  have hO : Oddseq (2 * m) = ∑ i ∈ Finset.range (2 ^ m), if hAuto (2 ^ m - 1) (2 * i + 1) then 1 else 0 := by
    cases m with
    | zero =>
      simp [Oddseq, hAuto_zero_x]
    | succ m' =>
      unfold Oddseq oddTopSum
      have hne : 2 * (m' + 1) ≠ 0 := by omega
      have hpar : 2 * (m' + 1) % 2 ≠ 1 := by omega
      have hd : 2 * (m' + 1) / 2 - 1 = m' := by omega
      simp only [hne, ↓reduceIte, hpar, hd]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hp1 : 2 ^ (m' + 2) = 2 * 2 ^ (m' + 1) := by ring
      rw [hAuto_eq_run (m' + 2) (2 ^ (m' + 1) - 1) (2 * i + 1) (by omega) (by omega)]
  rw [hB, hO]; omega

private lemma two_mul_a_diff_odd (m : ℕ) :
    2 * a (2 * m + 2) = 2 * a (2 * m + 1) + Bseq (2 * m + 1) + Oddseq (2 * m + 1) := by
  have hev := a_even_eq (m + 1)
  have h2m2 : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [h2m2] at hev
  rw [hev, a_odd_eq m]
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hsplit : ∑ x ∈ Finset.range (2 ^ (m + 1)), ∑ y ∈ Finset.range (2 ^ (m + 1)),
      (if hAuto (y / 2) x && hAuto x y then 1 else 0) =
      (∑ x ∈ Finset.range (2 ^ (m + 1)), ∑ r ∈ Finset.range (2 ^ m),
        if hAuto r x && hAuto (x / 2) r then 1 else 0) +
      (∑ r ∈ Finset.range (2 ^ m), ∑ x ∈ Finset.range (2 ^ (m + 1)),
        if hAuto r x && hAuto x (2 * r + 1) then 1 else 0) := by
    have h1 : ∀ x, ∑ y ∈ Finset.range (2 ^ (m + 1)), (if hAuto (y / 2) x && hAuto x y then 1 else 0) =
        (∑ r ∈ Finset.range (2 ^ m), if hAuto r x && hAuto (x / 2) r then 1 else 0) +
        (∑ r ∈ Finset.range (2 ^ m), if hAuto r x && hAuto x (2 * r + 1) then 1 else 0) := by
      intro x
      rw [hp, sum_range_two_mul]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hdiv : 2 * r / 2 = r := by omega
        rw [hdiv, hAuto_even_y]
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hdiv : (2 * r + 1) / 2 = r := by omega
        rw [hdiv]
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hsplit, Nat.mul_add]
  have hodd : 2 * ∑ r ∈ Finset.range (2 ^ m), ∑ x ∈ Finset.range (2 ^ (m + 1)),
      (if hAuto r x && hAuto x (2 * r + 1) then 1 else 0) =
      (∑ r ∈ Finset.range (2 ^ m), ∑ x ∈ Finset.range (2 ^ (m + 1)), if hAuto r x then 1 else 0) +
      (∑ r ∈ Finset.range (2 ^ m), if hAuto (2 ^ (m + 1) - 1) (2 * r + 1) then 1 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact run_xor_sum (fun x => hAuto r x) (fun x => hAuto x (2 * r + 1))
      (hAuto_zero_y r) (hAuto_zero_x _) (fun k => hAuto_odd_y_succ k r) (2 ^ (m + 1)) (Nat.two_pow_pos _)
  rw [hodd]
  have hB : Bseq (2 * m + 1) =
      ∑ r ∈ Finset.range (2 ^ m), ∑ x ∈ Finset.range (2 ^ (m + 1)), if hAuto r x then 1 else 0 := by
    unfold Bseq rectSum
    have hpar : (2 * m + 1) % 2 ≠ 0 := by omega
    have hd : (2 * m + 1) / 2 = m := by omega
    simp only [hpar, ↓reduceIte, hd]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hr hx
    rw [hAuto_eq_run (m + 1) r x (by omega) hx]
  have hO : Oddseq (2 * m + 1) =
      ∑ r ∈ Finset.range (2 ^ m), if hAuto (2 ^ (m + 1) - 1) (2 * r + 1) then 1 else 0 := by
    unfold Oddseq oddRightSum
    have hne : 2 * m + 1 ≠ 0 := by omega
    have hpar : (2 * m + 1) % 2 = 1 := by omega
    have hd : (2 * m + 1) / 2 = m := by omega
    simp only [hne, ↓reduceIte, hpar, hd]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [hAuto_eq_run (m + 1) (2 ^ (m + 1) - 1) (2 * r + 1) (by omega) (by omega)]
  rw [hB, hO]; omega

private lemma two_mul_a_diff (n : ℕ) :
    2 * (a (n + 1) : ℤ) - 2 * (a n : ℤ) = (Bseq n : ℤ) + (Oddseq n : ℤ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h := two_mul_a_diff_even m
    have h2 : m + m = 2 * m := by omega
    rw [h2]; omega
  · have h := two_mul_a_diff_odd m
    have h2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [h2]; omega

/-! ## Section 6: Matrix Recurrences for `Bseq` and `Oddseq` and Power-Series Proof of `H2` -/

private lemma sum_range_split_pow (k : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.range (2 ^ (k + 1)), f x =
      (∑ x ∈ Finset.range (2 ^ k), f x) + (∑ x ∈ Finset.range (2 ^ k), f (2 ^ k + x)) := by
  have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  rw [hp, Finset.sum_range_add]

private lemma sqSum_succ (q : Fin 51) (m : ℕ) :
    sqSum q (m + 1) =
      sqSum (step q false false) m + sqSum (step q false true) m +
      sqSum (step q true false) m + sqSum (step q true true) m := by
  conv_lhs => unfold sqSum
  rw [sum_range_split_pow]
  have hleft : ∑ x ∈ Finset.range (2 ^ m), ∑ y ∈ Finset.range (2 ^ (m + 1)),
      (if out (run q (m + 1) x y) then 1 else 0) =
      sqSum (step q false false) m + sqSum (step q false true) m := by
    unfold sqSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    rw [sum_range_split_pow]
    congr 1
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_range] at hy
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [run_cons_msb q m x y (by omega) (by omega)]
      simp [Nat.not_le.mpr hx, Nat.not_le.mpr hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_range] at hy
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [run_cons_msb q m x (2 ^ m + y) (by omega) (by omega)]
      have hge : 2 ^ m ≤ 2 ^ m + y := by omega
      have hmod : (2 ^ m + y) % 2 ^ m = y := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hy]
      simp [Nat.not_le.mpr hx, hge, Nat.mod_eq_of_lt hx, hmod]
  have hright : ∑ x ∈ Finset.range (2 ^ m), ∑ y ∈ Finset.range (2 ^ (m + 1)),
      (if out (run q (m + 1) (2 ^ m + x) y) then 1 else 0) =
      sqSum (step q true false) m + sqSum (step q true true) m := by
    unfold sqSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    rw [sum_range_split_pow]
    congr 1
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_range] at hy
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [run_cons_msb q m (2 ^ m + x) y (by omega) (by omega)]
      have hge : 2 ^ m ≤ 2 ^ m + x := by omega
      have hmod : (2 ^ m + x) % 2 ^ m = x := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hx]
      simp [hge, Nat.not_le.mpr hy, hmod, Nat.mod_eq_of_lt hy]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_range] at hy
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [run_cons_msb q m (2 ^ m + x) (2 ^ m + y) (by omega) (by omega)]
      have hgex : 2 ^ m ≤ 2 ^ m + x := by omega
      have hgey : 2 ^ m ≤ 2 ^ m + y := by omega
      have hmodx : (2 ^ m + x) % 2 ^ m = x := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hx]
      have hmody : (2 ^ m + y) % 2 ^ m = y := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hy]
      simp [hgex, hgey, hmodx, hmody]
  rw [hleft, hright]; omega

private lemma rectSum_eq (q : Fin 51) (m : ℕ) :
    rectSum q m = sqSum (step q false false) m + sqSum (step q false true) m := by
  unfold rectSum sqSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  rw [sum_range_split_pow]
  congr 1
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_range] at hy
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [run_cons_msb q m x y (by omega) (by omega)]
    simp [Nat.not_le.mpr hx, Nat.not_le.mpr hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_range] at hy
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [run_cons_msb q m x (2 ^ m + y) (by omega) (by omega)]
    have hge : 2 ^ m ≤ 2 ^ m + y := by omega
    have hmod : (2 ^ m + y) % 2 ^ m = y := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hy]
    simp [Nat.not_le.mpr hx, hge, Nat.mod_eq_of_lt hx, hmod]

private lemma oddRightSum_succ (q : Fin 51) (m : ℕ) :
    oddRightSum q (m + 1) = oddRightSum (step q true false) m + oddRightSum (step q true true) m := by
  unfold oddRightSum
  rw [sum_range_split_pow]
  have hp1 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
  have hp0 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos _
  have hge_x : 2 ^ (m + 1) ≤ 2 ^ (m + 2) - 1 := by omega
  have hmod_x : (2 ^ (m + 2) - 1) % 2 ^ (m + 1) = 2 ^ (m + 1) - 1 := by
    have : 2 ^ (m + 2) - 1 = 2 ^ (m + 1) + (2 ^ (m + 1) - 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [run_cons_msb q (m + 1) (2 ^ (m + 2) - 1) (2 * r + 1) (by omega) (by omega)]
    have hlt_y : 2 * r + 1 < 2 ^ (m + 1) := by omega
    simp [hge_x, Nat.not_le.mpr hlt_y, hmod_x, Nat.mod_eq_of_lt hlt_y]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [run_cons_msb q (m + 1) (2 ^ (m + 2) - 1) (2 * (2 ^ m + r) + 1) (by omega) (by omega)]
    have hge_y : 2 ^ (m + 1) ≤ 2 * (2 ^ m + r) + 1 := by omega
    have hmod_y : (2 * (2 ^ m + r) + 1) % 2 ^ (m + 1) = 2 * r + 1 := by
      have : 2 * (2 ^ m + r) + 1 = 2 ^ (m + 1) + (2 * r + 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp [hge_x, hge_y, hmod_x, hmod_y]

private lemma oddTopSum_eq (q : Fin 51) (m : ℕ) :
    oddTopSum q m = oddRightSum (step q false false) m + oddRightSum (step q false true) m := by
  unfold oddTopSum oddRightSum
  rw [sum_range_split_pow]
  have hp1 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
  have hp0 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hlt_x : 2 ^ (m + 1) - 1 < 2 ^ (m + 1) := by
    have := Nat.two_pow_pos (m + 1); omega
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [run_cons_msb q (m + 1) (2 ^ (m + 1) - 1) (2 * i + 1) (by omega) (by omega)]
    have hlt_y : 2 * i + 1 < 2 ^ (m + 1) := by omega
    simp [Nat.not_le.mpr hlt_x, Nat.not_le.mpr hlt_y, Nat.mod_eq_of_lt hlt_x, Nat.mod_eq_of_lt hlt_y]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [run_cons_msb q (m + 1) (2 ^ (m + 1) - 1) (2 * (2 ^ m + i) + 1) (by omega) (by omega)]
    have hge_y : 2 ^ (m + 1) ≤ 2 * (2 ^ m + i) + 1 := by omega
    have hmod_y : (2 * (2 ^ m + i) + 1) % 2 ^ (m + 1) = 2 * i + 1 := by
      have : 2 * (2 ^ m + i) + 1 = 2 ^ (m + 1) + (2 * i + 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp [Nat.not_le.mpr hlt_x, hge_y, Nat.mod_eq_of_lt hlt_x, hmod_y]

private def vecM : ℕ → Fin 51 → ℤ
  | 0, q => if out q then 1 else 0
  | m + 1, q =>
      vecM m (step q false false) + vecM m (step q false true) +
      vecM m (step q true false) + vecM m (step q true true)

private lemma vecM_succ (m : ℕ) (q : Fin 51) :
    vecM (m + 1) q = vecM m (step q false false) + vecM m (step q false true) +
      vecM m (step q true false) + vecM m (step q true true) := rfl

private def vecK : ℕ → Fin 51 → ℤ
  | 0, q => if out (step q true true) then 1 else 0
  | m + 1, q => vecK m (step q true false) + vecK m (step q true true)

private lemma vecK_succ (m : ℕ) (q : Fin 51) :
    vecK (m + 1) q = vecK m (step q true false) + vecK m (step q true true) := rfl

private lemma sqSum_eq_vecM (m : ℕ) (q : Fin 51) : (sqSum q m : ℤ) = vecM m q := by
  induction m generalizing q with
  | zero =>
    simp only [sqSum, vecM, pow_zero, Finset.sum_range_one, run]
    split_ifs with h <;> simp [h]
  | succ m ih =>
    rw [sqSum_succ, vecM_succ]; push_cast; rw [ih, ih, ih, ih]

private lemma rectSum_eq_vecM (m : ℕ) (q : Fin 51) :
    (rectSum q m : ℤ) = vecM m (step q false false) + vecM m (step q false true) := by
  rw [rectSum_eq]; push_cast; rw [sqSum_eq_vecM, sqSum_eq_vecM]

private lemma oddRightSum_eq_vecK (m : ℕ) (q : Fin 51) : (oddRightSum q m : ℤ) = vecK m q := by
  induction m generalizing q with
  | zero =>
    simp only [oddRightSum, vecK, pow_zero, Finset.sum_range_one, run]
    have h1 : decide ((2 ^ (0 + 1) - 1) % 2 = 1) = true := by decide
    rw [h1, decide_true]; split_ifs <;> simp
  | succ m ih =>
    rw [oddRightSum_succ, vecK_succ]; push_cast; rw [ih, ih]

private lemma oddTopSum_eq_vecK (m : ℕ) (q : Fin 51) :
    (oddTopSum q m : ℤ) = vecK m (step q false false) + vecK m (step q false true) := by
  rw [oddTopSum_eq]; push_cast; rw [oddRightSum_eq_vecK, oddRightSum_eq_vecK]

open BTree in
private def vecMTree0 : BTree ℤ := N (N (N (N (N (N (L (1)) (L (0))) (N (L (1)) (L (0)))) (N (N (L (1)) (L (1))) (N (L (0)) (L (0))))) (N (N (N (L (1)) (L (0))) (N (L (0)) (L (0)))) (N (N (L (0)) (L (0))) (N (L (0)) (L (0)))))) (N (N (N (N (L (1)) (L (0))) (N (L (1)) (L (1)))) (N (N (L (1)) (L (1))) (N (L (1)) (L (0))))) (N (N (N (L (1)) (L (1))) (N (L (1)) (L (0)))) (N (N (L (1)) (L (1))) (N (L (1)) (L (0))))))) (N (N (N (N (N (L (1)) (L (1))) (N (L (1)) (L (0)))) (N (N (L (0)) (L (1))) (N (L (1)) (L (0))))) (N (N (N (L (0)) (L (0))) (N (L (0)) (L (0)))) (N (N (L (0)) (L (1))) (N (L (1)) (L (0)))))) (N (N (N (N (L (1)) (L (1))) (N (L (1)) (L (0)))) (N (N (L (1)) (L (1))) (N (L (1)) (L (0))))) (N (N (N (L (1)) (L (0))) (N (L (0)) (L (0)))) (N (N (L (0)) (L (1))) (N (L (0)) (L (0)))))))
open BTree in
private def vecMTree1 : BTree ℤ := N (N (N (N (N (N (L (3)) (L (2))) (N (L (4)) (L (2)))) (N (N (L (4)) (L (2))) (N (L (1)) (L (0))))) (N (N (N (L (3)) (L (0))) (N (L (1)) (L (0)))) (N (N (L (2)) (L (1))) (N (L (0)) (L (0)))))) (N (N (N (N (L (3)) (L (1))) (N (L (4)) (L (3)))) (N (N (L (3)) (L (4))) (N (L (3)) (L (0))))) (N (N (N (L (2)) (L (4))) (N (L (4)) (L (0)))) (N (N (L (3)) (L (2))) (N (L (4)) (L (0))))))) (N (N (N (N (N (L (4)) (L (2))) (N (L (3)) (L (0)))) (N (N (L (0)) (L (3))) (N (L (2)) (L (0))))) (N (N (N (L (1)) (L (1))) (N (L (1)) (L (0)))) (N (N (L (2)) (L (3))) (N (L (3)) (L (0)))))) (N (N (N (N (L (4)) (L (2))) (N (L (3)) (L (0)))) (N (N (L (2)) (L (3))) (N (L (2)) (L (0))))) (N (N (N (L (3)) (L (1))) (N (L (0)) (L (0)))) (N (N (L (1)) (L (2))) (N (L (1)) (L (0)))))))
open BTree in
private def vecMTree2 : BTree ℤ := N (N (N (N (N (N (L (11)) (L (10))) (N (L (12)) (L (10)))) (N (N (L (14)) (L (8))) (N (L (7)) (L (0))))) (N (N (N (L (9)) (L (4))) (N (L (5)) (L (0)))) (N (N (L (10)) (L (7))) (N (L (0)) (L (0)))))) (N (N (N (N (L (11)) (L (5))) (N (L (14)) (L (11)))) (N (N (L (11)) (L (12))) (N (L (9)) (L (0))))) (N (N (N (L (8)) (L (14))) (N (L (14)) (L (0)))) (N (N (L (9)) (L (8))) (N (L (12)) (L (0))))))) (N (N (N (N (N (L (12)) (L (8))) (N (L (11)) (L (4)))) (N (N (L (2)) (L (11))) (N (L (8)) (L (0))))) (N (N (N (L (7)) (L (7))) (N (L (5)) (L (0)))) (N (N (L (10)) (L (9))) (N (L (11)) (L (0)))))) (N (N (N (N (L (14)) (L (6))) (N (L (11)) (L (0)))) (N (N (L (8)) (L (11))) (N (L (6)) (L (0))))) (N (N (N (L (11)) (L (7))) (N (L (2)) (L (0)))) (N (N (L (5)) (L (4))) (N (L (7)) (L (0)))))))
open BTree in
private def vecMTree3 : BTree ℤ := N (N (N (N (N (N (L (39)) (L (42))) (N (L (44)) (L (42)))) (N (N (L (50)) (L (28))) (N (L (31)) (L (0))))) (N (N (N (L (33)) (L (20))) (N (L (25)) (L (0)))) (N (N (L (42)) (L (35))) (N (L (0)) (L (0)))))) (N (N (N (N (L (39)) (L (25))) (N (L (50)) (L (43)))) (N (N (L (39)) (L (44))) (N (L (33)) (L (0))))) (N (N (N (L (28)) (L (50))) (N (L (50)) (L (0)))) (N (N (L (33)) (L (28))) (N (L (44)) (L (0))))))) (N (N (N (N (N (L (44)) (L (28))) (N (L (39)) (L (20)))) (N (N (L (10)) (L (43))) (N (L (28)) (L (0))))) (N (N (N (L (35)) (L (31))) (N (L (25)) (L (0)))) (N (N (L (42)) (L (33))) (N (L (39)) (L (0)))))) (N (N (N (N (L (50)) (L (18))) (N (L (39)) (L (0)))) (N (N (L (28)) (L (39))) (N (L (18)) (L (0))))) (N (N (N (L (39)) (L (31))) (N (L (10)) (L (0)))) (N (N (L (25)) (L (8))) (N (L (31)) (L (0)))))))
open BTree in
private def vecMTree4 : BTree ℤ := N (N (N (N (N (N (L (151)) (L (162))) (N (L (156)) (L (162)))) (N (N (L (178)) (L (116))) (N (L (135)) (L (0))))) (N (N (N (L (125)) (L (92))) (N (L (109)) (L (0)))) (N (N (L (162)) (L (143))) (N (L (0)) (L (0)))))) (N (N (N (N (L (143)) (L (109))) (N (L (178)) (L (159)))) (N (N (L (143)) (L (156))) (N (L (125)) (L (0))))) (N (N (N (L (116)) (L (178))) (N (L (178)) (L (0)))) (N (N (L (125)) (L (108))) (N (L (156)) (L (0))))))) (N (N (N (N (N (L (156)) (L (108))) (N (L (151)) (L (92)))) (N (N (L (50)) (L (159))) (N (L (108)) (L (0))))) (N (N (N (L (143)) (L (135))) (N (L (109)) (L (0)))) (N (N (L (162)) (L (125))) (N (L (151)) (L (0)))))) (N (N (N (N (L (178)) (L (66))) (N (L (143)) (L (0)))) (N (N (L (108)) (L (151))) (N (L (66)) (L (0))))) (N (N (N (L (143)) (L (127))) (N (L (50)) (L (0)))) (N (N (L (109)) (L (16))) (N (L (127)) (L (0)))))))
open BTree in
private def vecMTree5 : BTree ℤ := N (N (N (N (N (N (L (575)) (L (610))) (N (L (580)) (L (610)))) (N (N (L (642)) (L (468))) (N (L (543)) (L (0))))) (N (N (N (L (493)) (L (380))) (N (L (461)) (L (0)))) (N (N (L (610)) (L (567))) (N (L (0)) (L (0)))))) (N (N (N (N (L (535)) (L (461))) (N (L (642)) (L (599)))) (N (N (L (535)) (L (580))) (N (L (493)) (L (0))))) (N (N (N (L (468)) (L (642))) (N (L (642)) (L (0)))) (N (N (L (493)) (L (412))) (N (L (580)) (L (0))))))) (N (N (N (N (N (L (580)) (L (412))) (N (L (575)) (L (380)))) (N (N (L (218)) (L (599))) (N (L (412)) (L (0))))) (N (N (N (L (567)) (L (543))) (N (L (461)) (L (0)))) (N (N (L (610)) (L (493))) (N (L (575)) (L (0)))))) (N (N (N (N (L (642)) (L (250))) (N (L (535)) (L (0)))) (N (N (L (412)) (L (575))) (N (L (250)) (L (0))))) (N (N (N (L (535)) (L (503))) (N (L (218)) (L (0)))) (N (N (L (461)) (L (32))) (N (L (503)) (L (0)))))))
open BTree in
private def vecMTree6 : BTree ℤ := N (N (N (N (N (N (L (2215)) (L (2290))) (N (L (2180)) (L (2290)))) (N (N (L (2354)) (L (1908))) (N (L (2151)) (L (0))))) (N (N (N (L (1941)) (L (1532))) (N (L (1877)) (L (0)))) (N (N (L (2290)) (L (2175))) (N (L (0)) (L (0)))))) (N (N (N (N (L (2015)) (L (1877))) (N (L (2354)) (L (2239)))) (N (N (L (2015)) (L (2180))) (N (L (1941)) (L (0))))) (N (N (N (L (1908)) (L (2354))) (N (L (2354)) (L (0)))) (N (N (L (1941)) (L (1596))) (N (L (2180)) (L (0))))))) (N (N (N (N (N (L (2180)) (L (1596))) (N (L (2215)) (L (1532)))) (N (N (L (922)) (L (2239))) (N (L (1596)) (L (0))))) (N (N (N (L (2175)) (L (2151))) (N (L (1877)) (L (0)))) (N (N (L (2290)) (L (1941))) (N (L (2215)) (L (0)))))) (N (N (N (N (L (2354)) (L (986))) (N (L (2015)) (L (0)))) (N (N (L (1596)) (L (2215))) (N (L (986)) (L (0))))) (N (N (N (L (2015)) (L (1951))) (N (L (922)) (L (0)))) (N (N (L (1877)) (L (64))) (N (L (1951)) (L (0)))))))
open BTree in
private def vecMTree7 : BTree ℤ := N (N (N (N (N (N (L (8511)) (L (8610))) (N (L (8292)) (L (8610)))) (N (N (L (8738)) (L (7636))) (N (L (8383)) (L (0))))) (N (N (N (L (7629)) (L (6044))) (N (L (7501)) (L (0)))) (N (N (L (8610)) (L (8327))) (N (L (0)) (L (0)))))) (N (N (N (N (L (7671)) (L (7501))) (N (L (8738)) (L (8455)))) (N (N (L (7671)) (L (8292))) (N (L (7629)) (L (0))))) (N (N (N (L (7636)) (L (8738))) (N (L (8738)) (L (0)))) (N (N (L (7629)) (L (6172))) (N (L (8292)) (L (0))))))) (N (N (N (N (N (L (8292)) (L (6172))) (N (L (8511)) (L (6044)))) (N (N (L (3754)) (L (8455))) (N (L (6172)) (L (0))))) (N (N (N (L (8327)) (L (8383))) (N (L (7501)) (L (0)))) (N (N (L (8610)) (L (7629))) (N (L (8511)) (L (0)))))) (N (N (N (N (L (8738)) (L (3882))) (N (L (7671)) (L (0)))) (N (N (L (6172)) (L (8511))) (N (L (3882)) (L (0))))) (N (N (N (L (7671)) (L (7543))) (N (L (3754)) (L (0)))) (N (N (L (7501)) (L (128))) (N (L (7543)) (L (0)))))))
open BTree in
private def vecMTree8 : BTree ℤ := N (N (N (N (N (N (L (32759)) (L (32562))) (N (L (31716)) (L (32562)))) (N (N (L (32818)) (L (30260))) (N (L (32503)) (L (0))))) (N (N (N (L (29813)) (L (23612))) (N (L (29557)) (L (0)))) (N (N (L (32562)) (L (31775))) (N (L (0)) (L (0)))))) (N (N (N (N (L (29295)) (L (29557))) (N (L (32818)) (L (32031)))) (N (N (L (29295)) (L (31716))) (N (L (29813)) (L (0))))) (N (N (N (L (30260)) (L (32818))) (N (L (32818)) (L (0)))) (N (N (L (29813)) (L (23868))) (N (L (31716)) (L (0))))))) (N (N (N (N (N (L (31716)) (L (23868))) (N (L (32759)) (L (23612)))) (N (N (L (15002)) (L (32031))) (N (L (23868)) (L (0))))) (N (N (N (L (31775)) (L (32503))) (N (L (29557)) (L (0)))) (N (N (L (32562)) (L (29813))) (N (L (32759)) (L (0)))))) (N (N (N (N (L (32818)) (L (15258))) (N (L (29295)) (L (0)))) (N (N (L (23868)) (L (32759))) (N (L (15258)) (L (0))))) (N (N (N (L (29295)) (L (29039))) (N (L (15002)) (L (0)))) (N (N (L (29557)) (L (256))) (N (L (29039)) (L (0)))))))
open BTree in
private def vecMTree9 : BTree ℤ := N (N (N (N (N (N (L (126063)) (L (123714))) (N (L (121668)) (L (123714)))) (N (N (L (124226)) (L (118740))) (N (L (125551)) (L (0))))) (N (N (N (L (115997)) (L (91676))) (N (L (115485)) (L (0)))) (N (N (L (123714)) (L (121495))) (N (L (0)) (L (0)))))) (N (N (N (N (L (112295)) (L (115485))) (N (L (124226)) (L (122007)))) (N (N (L (112295)) (L (121668))) (N (L (115997)) (L (0))))) (N (N (N (L (118740)) (L (124226))) (N (L (124226)) (L (0)))) (N (N (L (115997)) (L (92188))) (N (L (121668)) (L (0))))))) (N (N (N (N (N (L (121668)) (L (92188))) (N (L (126063)) (L (91676)))) (N (N (L (59114)) (L (122007))) (N (L (92188)) (L (0))))) (N (N (N (L (121495)) (L (125551))) (N (L (115485)) (L (0)))) (N (N (L (123714)) (L (115997))) (N (L (126063)) (L (0)))))) (N (N (N (N (L (124226)) (L (59626))) (N (L (112295)) (L (0)))) (N (N (L (92188)) (L (126063))) (N (L (59626)) (L (0))))) (N (N (N (L (112295)) (L (111783))) (N (L (59114)) (L (0)))) (N (N (L (115485)) (L (512))) (N (L (111783)) (L (0)))))))

private lemma vecM0_eq : ∀ q : Fin 51, vecM 0 q = vecMTree0.get q.1 := by decide
private lemma vecM1_step : ∀ q : Fin 51, vecMTree1.get q.1 =
    vecMTree0.get (step q false false).1 + vecMTree0.get (step q false true).1 +
    vecMTree0.get (step q true false).1 + vecMTree0.get (step q true true).1 := by decide
private lemma vecM2_step : ∀ q : Fin 51, vecMTree2.get q.1 =
    vecMTree1.get (step q false false).1 + vecMTree1.get (step q false true).1 +
    vecMTree1.get (step q true false).1 + vecMTree1.get (step q true true).1 := by decide
private lemma vecM3_step : ∀ q : Fin 51, vecMTree3.get q.1 =
    vecMTree2.get (step q false false).1 + vecMTree2.get (step q false true).1 +
    vecMTree2.get (step q true false).1 + vecMTree2.get (step q true true).1 := by decide
private lemma vecM4_step : ∀ q : Fin 51, vecMTree4.get q.1 =
    vecMTree3.get (step q false false).1 + vecMTree3.get (step q false true).1 +
    vecMTree3.get (step q true false).1 + vecMTree3.get (step q true true).1 := by decide
private lemma vecM5_step : ∀ q : Fin 51, vecMTree5.get q.1 =
    vecMTree4.get (step q false false).1 + vecMTree4.get (step q false true).1 +
    vecMTree4.get (step q true false).1 + vecMTree4.get (step q true true).1 := by decide
private lemma vecM6_step : ∀ q : Fin 51, vecMTree6.get q.1 =
    vecMTree5.get (step q false false).1 + vecMTree5.get (step q false true).1 +
    vecMTree5.get (step q true false).1 + vecMTree5.get (step q true true).1 := by decide
private lemma vecM7_step : ∀ q : Fin 51, vecMTree7.get q.1 =
    vecMTree6.get (step q false false).1 + vecMTree6.get (step q false true).1 +
    vecMTree6.get (step q true false).1 + vecMTree6.get (step q true true).1 := by decide
private lemma vecM8_step : ∀ q : Fin 51, vecMTree8.get q.1 =
    vecMTree7.get (step q false false).1 + vecMTree7.get (step q false true).1 +
    vecMTree7.get (step q true false).1 + vecMTree7.get (step q true true).1 := by decide
private lemma vecM9_step : ∀ q : Fin 51, vecMTree9.get q.1 =
    vecMTree8.get (step q false false).1 + vecMTree8.get (step q false true).1 +
    vecMTree8.get (step q true false).1 + vecMTree8.get (step q true true).1 := by decide

private lemma vecM1_eq (q : Fin 51) : vecM 1 q = vecMTree1.get q.1 := by
  rw [vecM_succ, vecM0_eq, vecM0_eq, vecM0_eq, vecM0_eq, ← vecM1_step]
private lemma vecM2_eq (q : Fin 51) : vecM 2 q = vecMTree2.get q.1 := by
  rw [vecM_succ, vecM1_eq, vecM1_eq, vecM1_eq, vecM1_eq, ← vecM2_step]
private lemma vecM3_eq (q : Fin 51) : vecM 3 q = vecMTree3.get q.1 := by
  rw [vecM_succ, vecM2_eq, vecM2_eq, vecM2_eq, vecM2_eq, ← vecM3_step]
private lemma vecM4_eq (q : Fin 51) : vecM 4 q = vecMTree4.get q.1 := by
  rw [vecM_succ, vecM3_eq, vecM3_eq, vecM3_eq, vecM3_eq, ← vecM4_step]
private lemma vecM5_eq (q : Fin 51) : vecM 5 q = vecMTree5.get q.1 := by
  rw [vecM_succ, vecM4_eq, vecM4_eq, vecM4_eq, vecM4_eq, ← vecM5_step]
private lemma vecM6_eq (q : Fin 51) : vecM 6 q = vecMTree6.get q.1 := by
  rw [vecM_succ, vecM5_eq, vecM5_eq, vecM5_eq, vecM5_eq, ← vecM6_step]
private lemma vecM7_eq (q : Fin 51) : vecM 7 q = vecMTree7.get q.1 := by
  rw [vecM_succ, vecM6_eq, vecM6_eq, vecM6_eq, vecM6_eq, ← vecM7_step]
private lemma vecM8_eq (q : Fin 51) : vecM 8 q = vecMTree8.get q.1 := by
  rw [vecM_succ, vecM7_eq, vecM7_eq, vecM7_eq, vecM7_eq, ← vecM8_step]
private lemma vecM9_eq (q : Fin 51) : vecM 9 q = vecMTree9.get q.1 := by
  rw [vecM_succ, vecM8_eq, vecM8_eq, vecM8_eq, vecM8_eq, ← vecM9_step]

private lemma vecMTree_annihilator : ∀ q : Fin 51,
    vecMTree9.get q.1 - 9 * vecMTree8.get q.1 + 24 * vecMTree7.get q.1 - 88 * vecMTree5.get q.1 +
      96 * vecMTree4.get q.1 + 48 * vecMTree3.get q.1 - 144 * vecMTree2.get q.1 +
      128 * vecMTree1.get q.1 - 64 * vecMTree0.get q.1 = 0 := by decide

private lemma vecM_annihilator_base (q : Fin 51) :
    vecM 9 q - 9 * vecM 8 q + 24 * vecM 7 q - 88 * vecM 5 q + 96 * vecM 4 q +
      48 * vecM 3 q - 144 * vecM 2 q + 128 * vecM 1 q - 64 * vecM 0 q = 0 := by
  rw [vecM9_eq, vecM8_eq, vecM7_eq, vecM5_eq, vecM4_eq, vecM3_eq, vecM2_eq, vecM1_eq, vecM0_eq]
  exact vecMTree_annihilator q

private lemma vecM_annihilator (m : ℕ) (q : Fin 51) :
    vecM (m + 9) q - 9 * vecM (m + 8) q + 24 * vecM (m + 7) q - 88 * vecM (m + 5) q +
      96 * vecM (m + 4) q + 48 * vecM (m + 3) q - 144 * vecM (m + 2) q +
      128 * vecM (m + 1) q - 64 * vecM m q = 0 := by
  induction m generalizing q with
  | zero => exact vecM_annihilator_base q
  | succ m ih =>
    rw [show m + 1 + 9 = (m + 9) + 1 by omega, show m + 1 + 8 = (m + 8) + 1 by omega,
        show m + 1 + 7 = (m + 7) + 1 by omega, show m + 1 + 5 = (m + 5) + 1 by omega,
        show m + 1 + 4 = (m + 4) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega,
        show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega]
    rw [vecM_succ m, vecM_succ (m + 1), vecM_succ (m + 2), vecM_succ (m + 3),
        vecM_succ (m + 4), vecM_succ (m + 5), vecM_succ (m + 7), vecM_succ (m + 8), vecM_succ (m + 9)]
    have h1 := ih (step q false false)
    have h2 := ih (step q false true)
    have h3 := ih (step q true false)
    have h4 := ih (step q true true)
    linarith

private lemma vecK_annihilator_base : ∀ q : Fin 51,
    vecK 2 q - vecK 1 q - 2 * vecK 0 q = 0 := by decide

private lemma vecK_annihilator (m : ℕ) (q : Fin 51) :
    vecK (m + 2) q - vecK (m + 1) q - 2 * vecK m q = 0 := by
  induction m generalizing q with
  | zero => exact vecK_annihilator_base q
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega]
    rw [vecK_succ m, vecK_succ (m + 1), vecK_succ (m + 2)]
    have h1 := ih (step q true false)
    have h2 := ih (step q true true)
    linarith

private lemma Bseq_even (m : ℕ) : (Bseq (2 * m) : ℤ) = vecM m 0 := by
  unfold Bseq
  have hp : 2 * m % 2 = 0 := by omega
  have hd : 2 * m / 2 = m := by omega
  simp only [hp, ↓reduceIte, hd, sqSum_eq_vecM]

private lemma Bseq_odd (m : ℕ) :
    (Bseq (2 * m + 1) : ℤ) = vecM m (step 0 false false) + vecM m (step 0 false true) := by
  unfold Bseq
  have hp : (2 * m + 1) % 2 ≠ 0 := by omega
  have hd : (2 * m + 1) / 2 = m := by omega
  simp only [hp, ↓reduceIte, hd, rectSum_eq_vecM]

private lemma Bseq_rec (n : ℕ) :
    (Bseq (n + 18) : ℤ) - 9 * (Bseq (n + 16) : ℤ) + 24 * (Bseq (n + 14) : ℤ) -
      88 * (Bseq (n + 10) : ℤ) + 96 * (Bseq (n + 8) : ℤ) + 48 * (Bseq (n + 6) : ℤ) -
      144 * (Bseq (n + 4) : ℤ) + 128 * (Bseq (n + 2) : ℤ) - 64 * (Bseq n : ℤ) = 0 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m + 18 = 2 * (m + 9) by omega, show m + m + 16 = 2 * (m + 8) by omega,
        show m + m + 14 = 2 * (m + 7) by omega, show m + m + 10 = 2 * (m + 5) by omega,
        show m + m + 8 = 2 * (m + 4) by omega, show m + m + 6 = 2 * (m + 3) by omega,
        show m + m + 4 = 2 * (m + 2) by omega, show m + m + 2 = 2 * (m + 1) by omega,
        show m + m = 2 * m by omega]
    simp only [Bseq_even]
    exact vecM_annihilator m 0
  · rw [show 2 * m + 1 + 18 = 2 * (m + 9) + 1 by omega, show 2 * m + 1 + 16 = 2 * (m + 8) + 1 by omega,
        show 2 * m + 1 + 14 = 2 * (m + 7) + 1 by omega, show 2 * m + 1 + 10 = 2 * (m + 5) + 1 by omega,
        show 2 * m + 1 + 8 = 2 * (m + 4) + 1 by omega, show 2 * m + 1 + 6 = 2 * (m + 3) + 1 by omega,
        show 2 * m + 1 + 4 = 2 * (m + 2) + 1 by omega, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
    simp only [Bseq_odd]
    have h0 := vecM_annihilator m (step 0 false false)
    have h1 := vecM_annihilator m (step 0 false true)
    linarith

private lemma Oddseq_odd (m : ℕ) : (Oddseq (2 * m + 1) : ℤ) = vecK m 0 := by
  unfold Oddseq
  have hne : 2 * m + 1 ≠ 0 := by omega
  have hp : (2 * m + 1) % 2 = 1 := by omega
  have hd : (2 * m + 1) / 2 = m := by omega
  simp only [hne, ↓reduceIte, hp, hd, oddRightSum_eq_vecK]

private lemma Oddseq_even_succ (m : ℕ) :
    (Oddseq (2 * m + 2) : ℤ) = vecK m (step 0 false false) + vecK m (step 0 false true) := by
  unfold Oddseq
  have hne : 2 * m + 2 ≠ 0 := by omega
  have hp : (2 * m + 2) % 2 ≠ 1 := by omega
  have hd : (2 * m + 2) / 2 - 1 = m := by omega
  simp only [hne, ↓reduceIte, hp, hd, oddTopSum_eq_vecK]

private lemma Oddseq_rec (n : ℕ) (hn : 1 ≤ n) :
    (Oddseq (n + 4) : ℤ) - (Oddseq (n + 2) : ℤ) - 2 * (Oddseq n : ℤ) = 0 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [show m' + 1 + (m' + 1) + 4 = 2 * (m' + 2) + 2 by omega,
        show m' + 1 + (m' + 1) + 2 = 2 * (m' + 1) + 2 by omega,
        show m' + 1 + (m' + 1) = 2 * m' + 2 by omega]
    simp only [Oddseq_even_succ]
    have h0 := vecK_annihilator m' (step 0 false false)
    have h1 := vecK_annihilator m' (step 0 false true)
    linarith
  · rw [show 2 * m + 1 + 4 = 2 * (m + 2) + 1 by omega,
        show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
    simp only [Oddseq_odd]
    exact vecK_annihilator m 0

private lemma Bseq_init :
    (Bseq 0 : ℤ) = 1 ∧ (Bseq 1 : ℤ) = 2 ∧ (Bseq 2 : ℤ) = 3 ∧ (Bseq 3 : ℤ) = 7 ∧
    (Bseq 4 : ℤ) = 11 ∧ (Bseq 5 : ℤ) = 23 ∧ (Bseq 6 : ℤ) = 39 ∧ (Bseq 7 : ℤ) = 83 ∧
    (Bseq 8 : ℤ) = 151 ∧ (Bseq 9 : ℤ) = 307 ∧ (Bseq 10 : ℤ) = 575 ∧ (Bseq 11 : ℤ) = 1155 ∧
    (Bseq 12 : ℤ) = 2215 ∧ (Bseq 13 : ℤ) = 4395 ∧ (Bseq 14 : ℤ) = 8511 ∧ (Bseq 15 : ℤ) = 16803 ∧
    (Bseq 16 : ℤ) = 32759 ∧ (Bseq 17 : ℤ) = 64475 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Bseq_even 0).trans ((vecM0_eq 0).trans (by decide))
  · exact (Bseq_odd 0).trans (by rw [vecM0_eq, vecM0_eq]; decide)
  · exact (Bseq_even 1).trans ((vecM1_eq 0).trans (by decide))
  · exact (Bseq_odd 1).trans (by rw [vecM1_eq, vecM1_eq]; decide)
  · exact (Bseq_even 2).trans ((vecM2_eq 0).trans (by decide))
  · exact (Bseq_odd 2).trans (by rw [vecM2_eq, vecM2_eq]; decide)
  · exact (Bseq_even 3).trans ((vecM3_eq 0).trans (by decide))
  · exact (Bseq_odd 3).trans (by rw [vecM3_eq, vecM3_eq]; decide)
  · exact (Bseq_even 4).trans ((vecM4_eq 0).trans (by decide))
  · exact (Bseq_odd 4).trans (by rw [vecM4_eq, vecM4_eq]; decide)
  · exact (Bseq_even 5).trans ((vecM5_eq 0).trans (by decide))
  · exact (Bseq_odd 5).trans (by rw [vecM5_eq, vecM5_eq]; decide)
  · exact (Bseq_even 6).trans ((vecM6_eq 0).trans (by decide))
  · exact (Bseq_odd 6).trans (by rw [vecM6_eq, vecM6_eq]; decide)
  · exact (Bseq_even 7).trans ((vecM7_eq 0).trans (by decide))
  · exact (Bseq_odd 7).trans (by rw [vecM7_eq, vecM7_eq]; decide)
  · exact (Bseq_even 8).trans ((vecM8_eq 0).trans (by decide))
  · exact (Bseq_odd 8).trans (by rw [vecM8_eq, vecM8_eq]; decide)

private lemma Oddseq_init :
    (Oddseq 0 : ℤ) = 1 ∧ (Oddseq 1 : ℤ) = 0 ∧ (Oddseq 2 : ℤ) = 1 ∧
    (Oddseq 3 : ℤ) = 1 ∧ (Oddseq 4 : ℤ) = 1 := by
  refine ⟨by simp [Oddseq], ?_, ?_, ?_, ?_⟩
  · rw [show (1 : ℕ) = 2 * 0 + 1 by omega, Oddseq_odd]; decide
  · rw [show (2 : ℕ) = 2 * 0 + 2 by omega, Oddseq_even_succ]; decide
  · rw [show (3 : ℕ) = 2 * 1 + 1 by omega, Oddseq_odd]; decide
  · rw [show (4 : ℕ) = 2 * 1 + 2 by omega, Oddseq_even_succ]; decide

private lemma mul_eq_zero_of_const_one {p f : ℤ⟦X⟧}
    (hp : PowerSeries.constantCoeff p = 1) (hpf : p * f = 0) : f = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 := congrArg (PowerSeries.coeff n) hpf
    rw [PowerSeries.coeff_mul, map_zero, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
    rw [Finset.sum_range_succ'] at h0
    have hrest : ∑ k ∈ Finset.range n, PowerSeries.coeff (k + 1) p * PowerSeries.coeff (n - (k + 1)) f = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ih (n - (k + 1)) (by omega), map_zero, mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hp, one_mul] at h0
    simpa using h0

private lemma coeff_X_pow_mul (k : ℕ) (f : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((X : ℤ⟦X⟧) ^ k * f) = if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, Finset.sum_eq_single k]
    · simp [PowerSeries.coeff_X_pow]
    · intro b _ hbk; simp [PowerSeries.coeff_X_pow, hbk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hkn]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    have hbk : b ≠ k := by omega
    simp [PowerSeries.coeff_X_pow, hbk]

private lemma coeff_C_mul_X_pow_mul (c : ℤ) (k : ℕ) (f : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((C c * (X : ℤ⟦X⟧) ^ k) * f) =
      if k ≤ n then c * PowerSeries.coeff (n - k) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul]
  split_ifs <;> simp

private lemma coeff_C_X_pow (n : ℕ) (c : ℤ) (m : ℕ) :
    PowerSeries.coeff n (C c * (X : ℤ⟦X⟧) ^ m) = if n = m then c else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp

private noncomputable def P9 : ℤ⟦X⟧ :=
  (1 - 2 * X ^ 2) * (1 - X - 2 * X ^ 2 + 2 * X ^ 3 - 4 * X ^ 4 + 4 * X ^ 6 - 4 * X ^ 7)

private noncomputable def P9neg : ℤ⟦X⟧ :=
  1 + X - 4 * X ^ 2 - 4 * X ^ 3 + 4 * X ^ 5 + 12 * X ^ 6 + 4 * X ^ 7 - 8 * X ^ 8 - 8 * X ^ 9

private noncomputable def QB : ℤ⟦X⟧ :=
  1 + X - 3 * X ^ 2 - 8 * X ^ 5 + 4 * X ^ 6 + 4 * X ^ 7 - 4 * X ^ 8

private noncomputable def DJ : ℤ⟦X⟧ := (1 + X ^ 2) * (1 - 2 * X ^ 2)

private noncomputable def QOdd : ℤ⟦X⟧ := 1 + X ^ 3 - 2 * X ^ 4

private noncomputable def Bseries : ℤ⟦X⟧ := PowerSeries.mk (fun n => (Bseq n : ℤ))
private noncomputable def Oddseries : ℤ⟦X⟧ := PowerSeries.mk (fun n => (Oddseq n : ℤ))
private noncomputable def Aseries : ℤ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℤ))

private lemma P9_mul_B : P9 * Bseries = QB := by
  have hprod : P9neg * P9 =
      1 - 9 * X ^ 2 + 24 * X ^ 4 - 88 * X ^ 8 + 96 * X ^ 10 + 48 * X ^ 12 -
      144 * X ^ 14 + 128 * X ^ 16 - 64 * X ^ 18 := by
    unfold P9 P9neg; ring
  have hconst : PowerSeries.constantCoeff P9neg = 1 := by
    unfold P9neg; simp
  suffices h : P9neg * (P9 * Bseries - QB) = 0 from
    sub_eq_zero.mp (mul_eq_zero_of_const_one hconst h)
  rw [mul_sub, ← mul_assoc, hprod]
  have hRHS : P9neg * QB = 1 + (2) * X + (-6) * X ^ 2 + (-11) * X ^ 3 + (8) * X ^ 4 + (8) * X ^ 5 + (12) * X ^ 6 + (44) * X ^ 7 + (-24) * X ^ 8 + (-64) * X ^ 9 + (-16) * X ^ 10 + (-40) * X ^ 11 + (32) * X ^ 12 + (112) * X ^ 13 + (-80) * X ^ 15 + (32) * X ^ 17 := by
    unfold P9neg QB; ring
  rw [hRHS, sub_eq_zero]
  ext n
  rcases Bseq_init with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩
  have hL : PowerSeries.coeff n
      ((1 - 9 * X ^ 2 + 24 * X ^ 4 - 88 * X ^ 8 + 96 * X ^ 10 + 48 * X ^ 12 -
        144 * X ^ 14 + 128 * X ^ 16 - 64 * X ^ 18) * Bseries) =
      (Bseq n : ℤ)
      - (if 2 ≤ n then 9 * (Bseq (n - 2) : ℤ) else 0)
      + (if 4 ≤ n then 24 * (Bseq (n - 4) : ℤ) else 0)
      - (if 8 ≤ n then 88 * (Bseq (n - 8) : ℤ) else 0)
      + (if 10 ≤ n then 96 * (Bseq (n - 10) : ℤ) else 0)
      + (if 12 ≤ n then 48 * (Bseq (n - 12) : ℤ) else 0)
      - (if 14 ≤ n then 144 * (Bseq (n - 14) : ℤ) else 0)
      + (if 16 ≤ n then 128 * (Bseq (n - 16) : ℤ) else 0)
      - (if 18 ≤ n then 64 * (Bseq (n - 18) : ℤ) else 0) := by
    have hsplit : (1 - 9 * X ^ 2 + 24 * X ^ 4 - 88 * X ^ 8 + 96 * X ^ 10 + 48 * X ^ 12 -
        144 * X ^ 14 + 128 * X ^ 16 - 64 * X ^ 18) * Bseries =
        Bseries - (C 9 * X ^ 2) * Bseries + (C 24 * X ^ 4) * Bseries - (C 88 * X ^ 8) * Bseries +
        (C 96 * X ^ 10) * Bseries + (C 48 * X ^ 12) * Bseries - (C 144 * X ^ 14) * Bseries +
        (C 128 * X ^ 16) * Bseries - (C 64 * X ^ 18) * Bseries := by
      simp only [map_ofNat]; ring
    rw [hsplit]
    simp only [map_sub, map_add, coeff_C_mul_X_pow_mul, Bseries, PowerSeries.coeff_mk]
  rw [hL]
  have hrew : (1 + (2) * X + (-6) * X ^ 2 + (-11) * X ^ 3 + (8) * X ^ 4 + (8) * X ^ 5 + (12) * X ^ 6 + (44) * X ^ 7 + (-24) * X ^ 8 + (-64) * X ^ 9 + (-16) * X ^ 10 + (-40) * X ^ 11 + (32) * X ^ 12 + (112) * X ^ 13 + (-80) * X ^ 15 + (32) * X ^ 17 : ℤ⟦X⟧) = C 1 * X ^ 0 + C (2) * X ^ 1 + C (-6) * X ^ 2 + C (-11) * X ^ 3 + C (8) * X ^ 4 + C (8) * X ^ 5 + C (12) * X ^ 6 + C (44) * X ^ 7 + C (-24) * X ^ 8 + C (-64) * X ^ 9 + C (-16) * X ^ 10 + C (-40) * X ^ 11 + C (32) * X ^ 12 + C (112) * X ^ 13 + C (-80) * X ^ 15 + C (32) * X ^ 17 := by
    simp only [map_one, map_ofNat, map_neg, pow_zero, pow_one, mul_one]
  rw [hrew]
  by_cases hn : n < 18
  · simp only [map_add, coeff_C_X_pow]
    interval_cases n <;>
      simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17] <;>
      decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 18 := ⟨n - 18, by omega⟩
    have h1 : ∀ (c : ℤ) (m : ℕ), m < 18 → PowerSeries.coeff (k + 18) (C c * (X : ℤ⟦X⟧) ^ m) = 0 := by
      intro c m hm
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [show k + 18 ≠ m by omega]
    simp only [map_add, h1 _ 0 (by omega), h1 _ 1 (by omega), h1 _ 2 (by omega), h1 _ 3 (by omega), h1 _ 4 (by omega), h1 _ 5 (by omega), h1 _ 6 (by omega), h1 _ 7 (by omega), h1 _ 8 (by omega), h1 _ 9 (by omega), h1 _ 10 (by omega), h1 _ 11 (by omega), h1 _ 12 (by omega), h1 _ 13 (by omega), h1 _ 15 (by omega), h1 _ 17 (by omega), add_zero]
    have hrec := Bseq_rec k
    simp only [show 2 ≤ k + 18 by omega, show 4 ≤ k + 18 by omega, show 8 ≤ k + 18 by omega,
      show 10 ≤ k + 18 by omega, show 12 ≤ k + 18 by omega, show 14 ≤ k + 18 by omega,
      show 16 ≤ k + 18 by omega, show 18 ≤ k + 18 by omega, ↓reduceIte,
      show k + 18 - 2 = k + 16 by omega, show k + 18 - 4 = k + 14 by omega,
      show k + 18 - 8 = k + 10 by omega, show k + 18 - 10 = k + 8 by omega,
      show k + 18 - 12 = k + 6 by omega, show k + 18 - 14 = k + 4 by omega,
      show k + 18 - 16 = k + 2 by omega, show k + 18 - 18 = k by omega]
    exact hrec

private lemma DJ_mul_Odd : DJ * Oddseries = QOdd := by
  ext n
  rcases Oddseq_init with ⟨o0, o1, o2, o3, o4⟩
  have hsplit : DJ * Oddseries =
      Oddseries - (C 1 * X ^ 2) * Oddseries - (C 2 * X ^ 4) * Oddseries := by
    unfold DJ; simp only [map_one, map_ofNat]; ring
  rw [hsplit]
  simp only [map_sub, coeff_C_mul_X_pow_mul, Oddseries, PowerSeries.coeff_mk, one_mul]
  have hrew : QOdd = C 1 * X ^ 0 + C 1 * X ^ 3 - C 2 * X ^ 4 := by
    unfold QOdd; simp only [map_one, map_ofNat, pow_zero, one_mul]
  rw [hrew]
  by_cases hn : n < 5
  · simp only [map_sub, map_add, coeff_C_X_pow]
    interval_cases n <;> simp only [o0, o1, o2, o3, o4] <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have h1 : ∀ (c : ℤ) (m : ℕ), m < 5 → PowerSeries.coeff (k + 4) (C c * (X : ℤ⟦X⟧) ^ m) = 0 := by
      intro c m hm
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [show k + 4 ≠ m by omega]
    simp only [map_sub, map_add, h1 _ 0 (by omega), h1 _ 3 (by omega), h1 _ 4 (by omega),
      add_zero, sub_zero]
    simp only [show 2 ≤ k + 4 by omega, show 4 ≤ k + 4 by omega, ↓reduceIte,
      show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega]
    exact Oddseq_rec k (by omega)

private lemma two_mul_one_sub_X_A :
    2 * (1 - X) * Aseries = 2 + X * (Bseries + Oddseries) := by
  ext n
  have hL : PowerSeries.coeff n (2 * (1 - X) * Aseries) =
      2 * (a n : ℤ) - if 1 ≤ n then 2 * (a (n - 1) : ℤ) else 0 := by
    have hs : 2 * (1 - X) * Aseries = C 2 * Aseries - (C 2 * X ^ 1) * Aseries := by
      simp only [map_ofNat, pow_one]; ring
    rw [hs, map_sub, PowerSeries.coeff_C_mul, coeff_C_mul_X_pow_mul]
    simp [Aseries]
  have hR : PowerSeries.coeff n (2 + X * (Bseries + Oddseries)) =
      (if n = 0 then 2 else 0) +
      if 1 ≤ n then (Bseq (n - 1) : ℤ) + (Oddseq (n - 1) : ℤ) else 0 := by
    have hs : 2 + X * (Bseries + Oddseries) = C 2 + X ^ 1 * (Bseries + Oddseries) := by
      simp only [map_ofNat, pow_one]
    rw [hs, map_add, PowerSeries.coeff_C, coeff_X_pow_mul]
    simp [Bseries, Oddseries]
  rw [hL, hR]
  cases n with
  | zero => simp [a_zero_eq]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.one_le_iff_ne_zero, ne_eq, not_false_eq_true,
      Nat.add_sub_cancel, zero_add]
    exact two_mul_a_diff m

theorem solution_aux : OMA.R_oeis_a328078_R1.H2 := by
  unfold OMA.R_oeis_a328078_R1.H2
  let D7 : ℤ⟦X⟧ := 1 - X - 2 * X ^ 2 + 2 * X ^ 3 - 4 * X ^ 4 + 4 * X ^ 6 - 4 * X ^ 7
  have h2 : 2 * ((1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2) * D7 * Aseries) =
      2 * (1 - 3 * X ^ 2 + X ^ 3 - 2 * X ^ 4 - 5 * X ^ 5 + 8 * X ^ 6 - X ^ 7 -
        4 * X ^ 8 + 8 * X ^ 9 - 4 * X ^ 10 + 4 * X ^ 12) := by
    have hstep1 : 2 * ((1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2) * D7 * Aseries) =
        (1 + X ^ 2) * (1 - 2 * X ^ 2) * D7 * (2 * (1 - X) * Aseries) := by ring
    rw [hstep1, two_mul_one_sub_X_A]
    have hstep2 : (1 + X ^ 2) * (1 - 2 * X ^ 2) * D7 * (2 + X * (Bseries + Oddseries)) =
        2 * (1 + X ^ 2) * P9 + X * (1 + X ^ 2) * (P9 * Bseries) +
        X * D7 * (DJ * Oddseries) := by
      unfold P9 DJ D7; ring
    rw [hstep2, P9_mul_B, DJ_mul_Odd]
    unfold P9 QB QOdd D7; ring
  ext n
  have hn := congrArg (PowerSeries.coeff n) h2
  have hc2 : ∀ f : ℤ⟦X⟧, PowerSeries.coeff n (2 * f) = 2 * PowerSeries.coeff n f := fun f => by
    rw [show (2 : ℤ⟦X⟧) = C 2 from rfl, PowerSeries.coeff_C_mul]
  rw [hc2, hc2] at hn
  exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide) hn

theorem solution_H3 : OMA.R_oeis_a328078_R1.H3 := by
  intro n hn
  unfold recurrenceAt
  have hH2 := solution_aux
  unfold OMA.R_oeis_a328078_R1.H2 at hH2
  have hL_eq : (1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2) *
      (1 - X - 2 * X ^ 2 + 2 * X ^ 3 - 4 * X ^ 4 + 4 * X ^ 6 - 4 * X ^ 7) * Aseries =
      Aseries
      - (C 2 * X ^ 1) * Aseries - (C 2 * X ^ 2) * Aseries + (C 6 * X ^ 3) * Aseries
      - (C 7 * X ^ 4) * Aseries + (C 4 * X ^ 5) * Aseries + (C 12 * X ^ 6) * Aseries
      - (C 20 * X ^ 7) * Aseries + (C 12 * X ^ 8) * Aseries - (C 12 * X ^ 10) * Aseries
      + (C 16 * X ^ 11) * Aseries - (C 8 * X ^ 12) * Aseries := by
    simp only [map_ofNat, pow_one]; ring
  have hR_eq : (1 - 3 * X ^ 2 + X ^ 3 - 2 * X ^ 4 - 5 * X ^ 5 + 8 * X ^ 6 - X ^ 7 -
      4 * X ^ 8 + 8 * X ^ 9 - 4 * X ^ 10 + 4 * X ^ 12 : ℤ⟦X⟧) =
      C 1 * X ^ 0 - C 3 * X ^ 2 + C 1 * X ^ 3 - C 2 * X ^ 4 - C 5 * X ^ 5 +
      C 8 * X ^ 6 - C 1 * X ^ 7 - C 4 * X ^ 8 + C 8 * X ^ 9 - C 4 * X ^ 10 + C 4 * X ^ 12 := by
    simp only [map_one, map_ofNat, pow_zero, one_mul]
  change (1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2) *
    (1 - X - 2 * X ^ 2 + 2 * X ^ 3 - 4 * X ^ 4 + 4 * X ^ 6 - 4 * X ^ 7) * Aseries = _ at hH2
  rw [hL_eq, hR_eq] at hH2
  have hcoeff := congrArg (PowerSeries.coeff n) hH2
  have hzero : ∀ (c : ℤ) (m : ℕ), m ≤ 12 → PowerSeries.coeff n (C c * (X : ℤ⟦X⟧) ^ m) = 0 := by
    intro c m hm
    rw [coeff_C_X_pow]
    exact if_neg (by omega)
  simp only [map_sub, map_add, coeff_C_mul_X_pow_mul, Aseries, PowerSeries.coeff_mk,
    show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
    show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, show 8 ≤ n by omega,
    show 10 ≤ n by omega, show 11 ≤ n by omega, show 12 ≤ n by omega, ↓reduceIte,
    hzero _ 0 (by omega), hzero _ 2 (by omega), hzero _ 3 (by omega), hzero _ 4 (by omega),
    hzero _ 5 (by omega), hzero _ 6 (by omega), hzero _ 7 (by omega), hzero _ 8 (by omega),
    hzero _ 9 (by omega), hzero _ 10 (by omega), hzero _ 12 (by omega),
    add_zero, sub_zero] at hcoeff
  linarith

end OMA.Proof_oeis_a328078_R1_H3

theorem OMA.solution : OMA.R_oeis_a328078_R1.H3 :=
  OMA.Proof_oeis_a328078_R1_H3.solution_H3
