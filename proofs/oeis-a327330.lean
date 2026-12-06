import OMAStatements.S_oeis_a327330
import Mathlib

namespace OMA.Aux327330

open OMA.S_oeis_a327330

def enc (s : Stage) : List (ℕ × ℕ) × ℕ :=
  (s.rows.map (fun r => (r.occupied, r.free)), s.total)

def dec (p : List (ℕ × ℕ) × ℕ) : Stage :=
  ⟨p.1.map (fun q => ⟨q.1, q.2⟩), p.2⟩

lemma dec_enc (s : Stage) : dec (enc s) = s := by
  cases s with
  | mk rows total =>
    simp only [dec, enc, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id rows]
    apply List.map_congr_left
    intro r _
    rfl

def pk : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, x => if x = 0 then 0 else pk f (x &&& (x - 1)) + 1

lemma cb_step (x : ℕ) : countBits x = x % 2 + countBits (x / 2) := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h
    simp [countBits]
  · unfold countBits
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

lemma kern : ∀ x : ℕ, 0 < x → countBits x = countBits (x &&& (x - 1)) + 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rw [cb_step (x &&& (x - 1)), Nat.and_div_two]
    have hm : (x &&& (x - 1)) % 2 = (x % 2) &&& ((x - 1) % 2) := by
      have h := Nat.and_mod_two_pow (a := x) (b := x - 1) (n := 1)
      simpa using h
    rw [hm]
    have e01 : (0 &&& 1 : ℕ) = 0 := by decide
    have e10 : (1 &&& 0 : ℕ) = 0 := by decide
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have h1 : (x - 1) % 2 = 1 := by omega
      have h2 : (x - 1) / 2 = x / 2 - 1 := by omega
      have hpos : 0 < x / 2 := by omega
      have hlt : x / 2 < x := by omega
      have hi := ih (x / 2) hlt hpos
      have hs := cb_step x
      rw [h1, h2, h, e01]
      omega
    · have h1 : (x - 1) % 2 = 0 := by omega
      have h2 : (x - 1) / 2 = x / 2 := by omega
      have hs := cb_step x
      rw [h1, h2, h, e10, Nat.and_self]
      omega

lemma pk_eq (f : ℕ) : ∀ x : ℕ, x ≤ f → pk f x = countBits x := by
  induction f with
  | zero =>
    intro x hx
    have hx0 : x = 0 := Nat.le_zero.mp hx
    subst hx0
    simp [pk, countBits]
  | succ f ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0
      simp [pk, countBits]
    · have hpos : 0 < x := Nat.pos_of_ne_zero h0
      have hle : x &&& (x - 1) ≤ f := le_trans Nat.and_le_right (by omega)
      rw [kern x hpos, ← ih _ hle]
      show (if x = 0 then 0 else pk f (x &&& (x - 1)) + 1) = _
      rw [if_neg h0]

lemma cb_fun : countBits = fun x => pk x x := by
  funext x
  exact (pk_eq x x le_rfl).symm

def placeG (cb : ℕ → ℕ) (vertical : Bool) (s : Stage) : Stage :=
  let free := s.rows.map Row.free
  let rows := zeroRows 2 ++ s.rows ++ zeroRows 2
  let left := if vertical then
      free.map (· <<< 1) ++ zeroBits 4
    else
      zeroBits 1 ++ free ++ zeroBits 3
  let right := if vertical then
      zeroBits 4 ++ free.map (· <<< 1)
    else
      zeroBits 1 ++ free.map (· <<< 2) ++ zeroBits 3
  let emitted := List.zipWith Prod.mk left right
  let next := List.zipWith (fun row (a, b) =>
      let old := row.occupied <<< 1
      let single := a ^^^ b
      ⟨old ||| (a ||| b), single ^^^ (single &&& old)⟩) rows emitted
  ⟨next, s.total + (free.map cb).sum⟩

lemma place_eq0 (v : Bool) (s : Stage) : place v s = placeG countBits v s := rfl

lemma place_eq (v : Bool) (s : Stage) : place v s = placeG (fun x => pk x x) v s := by
  rw [place_eq0, cb_fun]

def forceNat {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

lemma forceNat_eq {α : Type} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  cases x <;> rfl

abbrev PS : Type := ℕ × ℕ × ℕ × ℕ

def stepP (v : Bool) (p : PS) : PS :=
  let old := (p.1 <<< 512) <<< 1
  let L := if v then p.2.1 <<< 1 else p.2.1 <<< 256
  let R := if v then (p.2.1 <<< 1) <<< 1024 else (p.2.1 <<< 2) <<< 256
  let single := L ^^^ R
  (old ||| (L ||| R), single ^^^ (single &&& old), p.2.2.1 + pk p.2.1 p.2.1, p.2.2.2 + 4)

def stepK {α : Type} (v : Bool) (p : PS) (k : PS → α) : α :=
  forceNat (stepP v p).1 fun a => forceNat (stepP v p).2.1 fun b =>
    forceNat (stepP v p).2.2.1 fun c => forceNat (stepP v p).2.2.2 fun d => k (a, b, c, d)

lemma stepK_eq {α : Type} (v : Bool) (p : PS) (k : PS → α) : stepK v p k = k (stepP v p) := by
  unfold stepK
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq]

def bsel (b : Bool) (n : ℕ) : Bool := if n % 2 = 0 then b else !b

def iterP (b : Bool) : ℕ → PS
  | 0 => (1, 1, 0, 1)
  | n + 1 => stepP (bsel b n) (iterP b n)

def iterK {α : Type} (b : Bool) : ℕ → (PS → α) → α
  | 0, k => k (1, 1, 0, 1)
  | n + 1, k => iterK b n (fun p => stepK (bsel b n) p k)

lemma iterK_eq {α : Type} (b : Bool) (n : ℕ) (k : PS → α) : iterK b n k = k (iterP b n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    show iterK b n (fun p => stepK (bsel b n) p k) = k (stepP (bsel b n) (iterP b n))
    rw [ih, stepK_eq]

def build : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | c + 1, O, F => (O % 2 ^ 256, F % 2 ^ 256) :: build c (O >>> 256) (F >>> 256)

def unp (p : PS) : List (ℕ × ℕ) × ℕ := (build p.2.2.2 p.1 p.2.1, p.2.2.1)

def chk (b : Bool) (n : ℕ) : Bool :=
  iterK b n (fun p => stepK (bsel b n) p (fun q =>
    decide (enc (placeG (fun x => pk x x) (bsel b n) (dec (unp p))) = unp q)))

lemma chk_sound (b : Bool) (n : ℕ) (h : chk b n = true)
    (h0 : run b n = dec (unp (iterP b n))) :
    run b (n + 1) = dec (unp (iterP b (n + 1))) := by
  unfold chk at h
  rw [iterK_eq, stepK_eq] at h
  have h2 := of_decide_eq_true h
  show place (bsel b n) (run b n) = dec (unp (stepP (bsel b n) (iterP b n)))
  rw [← h2, dec_enc, place_eq, h0]

lemma base_eq : (([(1, 1)], 0) : List (ℕ × ℕ) × ℕ) = unp (1, 1, 0, 1) := by decide +kernel

lemma run_zero (b : Bool) : run b 0 = dec (unp (iterP b 0)) := by
  show dec ([(1, 1)], 0) = dec (unp (1, 1, 0, 1))
  rw [base_eq]

lemma iterK_total (b : Bool) (n v : ℕ) (h : iterK b n (fun p => p.2.2.1) = v) :
    (iterP b n).2.2.1 = v := by
  rw [iterK_eq] at h
  exact h

lemma term_of (b : Bool) (n v : ℕ) (hr : run b n = dec (unp (iterP b n)))
    (h : iterK b n (fun p => p.2.2.1) = v) : term b n = v := by
  show (run b n).total = v
  rw [hr]
  exact iterK_total b n v h

theorem rt0 : run true 0 = dec (unp (iterP true 0)) := run_zero true

def qt0 : chk true 0 = true := by decide +kernel

theorem rt1 : run true 1 = dec (unp (iterP true 1)) :=
  chk_sound true 0 qt0 rt0

def qt1 : chk true 1 = true := by decide +kernel

theorem rt2 : run true 2 = dec (unp (iterP true 2)) :=
  chk_sound true 1 qt1 rt1

def qt2 : chk true 2 = true := by decide +kernel

theorem rt3 : run true 3 = dec (unp (iterP true 3)) :=
  chk_sound true 2 qt2 rt2

def qt3 : chk true 3 = true := by decide +kernel

theorem rt4 : run true 4 = dec (unp (iterP true 4)) :=
  chk_sound true 3 qt3 rt3

def qt4 : chk true 4 = true := by decide +kernel

theorem rt5 : run true 5 = dec (unp (iterP true 5)) :=
  chk_sound true 4 qt4 rt4

def qt5 : chk true 5 = true := by decide +kernel

theorem rt6 : run true 6 = dec (unp (iterP true 6)) :=
  chk_sound true 5 qt5 rt5

def qt6 : chk true 6 = true := by decide +kernel

theorem rt7 : run true 7 = dec (unp (iterP true 7)) :=
  chk_sound true 6 qt6 rt6

def qt7 : chk true 7 = true := by decide +kernel

theorem rt8 : run true 8 = dec (unp (iterP true 8)) :=
  chk_sound true 7 qt7 rt7

def qt8 : chk true 8 = true := by decide +kernel

theorem rt9 : run true 9 = dec (unp (iterP true 9)) :=
  chk_sound true 8 qt8 rt8

def qt9 : chk true 9 = true := by decide +kernel

theorem rt10 : run true 10 = dec (unp (iterP true 10)) :=
  chk_sound true 9 qt9 rt9

def qt10 : chk true 10 = true := by decide +kernel

theorem rt11 : run true 11 = dec (unp (iterP true 11)) :=
  chk_sound true 10 qt10 rt10

def qt11 : chk true 11 = true := by decide +kernel

theorem rt12 : run true 12 = dec (unp (iterP true 12)) :=
  chk_sound true 11 qt11 rt11

def qt12 : chk true 12 = true := by decide +kernel

theorem rt13 : run true 13 = dec (unp (iterP true 13)) :=
  chk_sound true 12 qt12 rt12

def qt13 : chk true 13 = true := by decide +kernel

theorem rt14 : run true 14 = dec (unp (iterP true 14)) :=
  chk_sound true 13 qt13 rt13

def qt14 : chk true 14 = true := by decide +kernel

theorem rt15 : run true 15 = dec (unp (iterP true 15)) :=
  chk_sound true 14 qt14 rt14

def qt15 : chk true 15 = true := by decide +kernel

theorem rt16 : run true 16 = dec (unp (iterP true 16)) :=
  chk_sound true 15 qt15 rt15

def qt16 : chk true 16 = true := by decide +kernel

theorem rt17 : run true 17 = dec (unp (iterP true 17)) :=
  chk_sound true 16 qt16 rt16

def qt17 : chk true 17 = true := by decide +kernel

theorem rt18 : run true 18 = dec (unp (iterP true 18)) :=
  chk_sound true 17 qt17 rt17

def qt18 : chk true 18 = true := by decide +kernel

theorem rt19 : run true 19 = dec (unp (iterP true 19)) :=
  chk_sound true 18 qt18 rt18

def qt19 : chk true 19 = true := by decide +kernel

theorem rt20 : run true 20 = dec (unp (iterP true 20)) :=
  chk_sound true 19 qt19 rt19

def qt20 : chk true 20 = true := by decide +kernel

theorem rt21 : run true 21 = dec (unp (iterP true 21)) :=
  chk_sound true 20 qt20 rt20

def qt21 : chk true 21 = true := by decide +kernel

theorem rt22 : run true 22 = dec (unp (iterP true 22)) :=
  chk_sound true 21 qt21 rt21

def qt22 : chk true 22 = true := by decide +kernel

theorem rt23 : run true 23 = dec (unp (iterP true 23)) :=
  chk_sound true 22 qt22 rt22

def qt23 : chk true 23 = true := by decide +kernel

theorem rt24 : run true 24 = dec (unp (iterP true 24)) :=
  chk_sound true 23 qt23 rt23

def qt24 : chk true 24 = true := by decide +kernel

theorem rt25 : run true 25 = dec (unp (iterP true 25)) :=
  chk_sound true 24 qt24 rt24

def qt25 : chk true 25 = true := by decide +kernel

theorem rt26 : run true 26 = dec (unp (iterP true 26)) :=
  chk_sound true 25 qt25 rt25

def qt26 : chk true 26 = true := by decide +kernel

theorem rt27 : run true 27 = dec (unp (iterP true 27)) :=
  chk_sound true 26 qt26 rt26

def qt27 : chk true 27 = true := by decide +kernel

theorem rt28 : run true 28 = dec (unp (iterP true 28)) :=
  chk_sound true 27 qt27 rt27

def qt28 : chk true 28 = true := by decide +kernel

theorem rt29 : run true 29 = dec (unp (iterP true 29)) :=
  chk_sound true 28 qt28 rt28

def qt29 : chk true 29 = true := by decide +kernel

theorem rt30 : run true 30 = dec (unp (iterP true 30)) :=
  chk_sound true 29 qt29 rt29

def qt30 : chk true 30 = true := by decide +kernel

theorem rt31 : run true 31 = dec (unp (iterP true 31)) :=
  chk_sound true 30 qt30 rt30

def qt31 : chk true 31 = true := by decide +kernel

theorem rt32 : run true 32 = dec (unp (iterP true 32)) :=
  chk_sound true 31 qt31 rt31

def qt32 : chk true 32 = true := by decide +kernel

theorem rt33 : run true 33 = dec (unp (iterP true 33)) :=
  chk_sound true 32 qt32 rt32

def qt33 : chk true 33 = true := by decide +kernel

theorem rt34 : run true 34 = dec (unp (iterP true 34)) :=
  chk_sound true 33 qt33 rt33

def qt34 : chk true 34 = true := by decide +kernel

theorem rt35 : run true 35 = dec (unp (iterP true 35)) :=
  chk_sound true 34 qt34 rt34

def qt35 : chk true 35 = true := by decide +kernel

theorem rt36 : run true 36 = dec (unp (iterP true 36)) :=
  chk_sound true 35 qt35 rt35

def qt36 : chk true 36 = true := by decide +kernel

theorem rt37 : run true 37 = dec (unp (iterP true 37)) :=
  chk_sound true 36 qt36 rt36

def qt37 : chk true 37 = true := by decide +kernel

theorem rt38 : run true 38 = dec (unp (iterP true 38)) :=
  chk_sound true 37 qt37 rt37

def qt38 : chk true 38 = true := by decide +kernel

theorem rt39 : run true 39 = dec (unp (iterP true 39)) :=
  chk_sound true 38 qt38 rt38

def qt39 : chk true 39 = true := by decide +kernel

theorem rt40 : run true 40 = dec (unp (iterP true 40)) :=
  chk_sound true 39 qt39 rt39

def qt40 : chk true 40 = true := by decide +kernel

theorem rt41 : run true 41 = dec (unp (iterP true 41)) :=
  chk_sound true 40 qt40 rt40

def qt41 : chk true 41 = true := by decide +kernel

theorem rt42 : run true 42 = dec (unp (iterP true 42)) :=
  chk_sound true 41 qt41 rt41

def qt42 : chk true 42 = true := by decide +kernel

theorem rt43 : run true 43 = dec (unp (iterP true 43)) :=
  chk_sound true 42 qt42 rt42

def qt43 : chk true 43 = true := by decide +kernel

theorem rt44 : run true 44 = dec (unp (iterP true 44)) :=
  chk_sound true 43 qt43 rt43

def qt44 : chk true 44 = true := by decide +kernel

theorem rt45 : run true 45 = dec (unp (iterP true 45)) :=
  chk_sound true 44 qt44 rt44

def qt45 : chk true 45 = true := by decide +kernel

theorem rt46 : run true 46 = dec (unp (iterP true 46)) :=
  chk_sound true 45 qt45 rt45

def qt46 : chk true 46 = true := by decide +kernel

theorem rt47 : run true 47 = dec (unp (iterP true 47)) :=
  chk_sound true 46 qt46 rt46

def qt47 : chk true 47 = true := by decide +kernel

theorem rt48 : run true 48 = dec (unp (iterP true 48)) :=
  chk_sound true 47 qt47 rt47

def qt48 : chk true 48 = true := by decide +kernel

theorem rt49 : run true 49 = dec (unp (iterP true 49)) :=
  chk_sound true 48 qt48 rt48

def qt49 : chk true 49 = true := by decide +kernel

theorem rt50 : run true 50 = dec (unp (iterP true 50)) :=
  chk_sound true 49 qt49 rt49

def qt50 : chk true 50 = true := by decide +kernel

theorem rt51 : run true 51 = dec (unp (iterP true 51)) :=
  chk_sound true 50 qt50 rt50

def qt51 : chk true 51 = true := by decide +kernel

theorem rt52 : run true 52 = dec (unp (iterP true 52)) :=
  chk_sound true 51 qt51 rt51

def qt52 : chk true 52 = true := by decide +kernel

theorem rt53 : run true 53 = dec (unp (iterP true 53)) :=
  chk_sound true 52 qt52 rt52

def qt53 : chk true 53 = true := by decide +kernel

theorem rt54 : run true 54 = dec (unp (iterP true 54)) :=
  chk_sound true 53 qt53 rt53

def qt54 : chk true 54 = true := by decide +kernel

theorem rt55 : run true 55 = dec (unp (iterP true 55)) :=
  chk_sound true 54 qt54 rt54

def qt55 : chk true 55 = true := by decide +kernel

theorem rt56 : run true 56 = dec (unp (iterP true 56)) :=
  chk_sound true 55 qt55 rt55

def qt56 : chk true 56 = true := by decide +kernel

theorem rt57 : run true 57 = dec (unp (iterP true 57)) :=
  chk_sound true 56 qt56 rt56

def qt57 : chk true 57 = true := by decide +kernel

theorem rt58 : run true 58 = dec (unp (iterP true 58)) :=
  chk_sound true 57 qt57 rt57

def qt58 : chk true 58 = true := by decide +kernel

theorem rt59 : run true 59 = dec (unp (iterP true 59)) :=
  chk_sound true 58 qt58 rt58

def qt59 : chk true 59 = true := by decide +kernel

theorem rt60 : run true 60 = dec (unp (iterP true 60)) :=
  chk_sound true 59 qt59 rt59

def qt60 : chk true 60 = true := by decide +kernel

theorem rt61 : run true 61 = dec (unp (iterP true 61)) :=
  chk_sound true 60 qt60 rt60

def qt61 : chk true 61 = true := by decide +kernel

theorem rt62 : run true 62 = dec (unp (iterP true 62)) :=
  chk_sound true 61 qt61 rt61

def qt62 : chk true 62 = true := by decide +kernel

theorem rt63 : run true 63 = dec (unp (iterP true 63)) :=
  chk_sound true 62 qt62 rt62

def qt63 : chk true 63 = true := by decide +kernel

theorem rt64 : run true 64 = dec (unp (iterP true 64)) :=
  chk_sound true 63 qt63 rt63

def qt64 : chk true 64 = true := by decide +kernel

theorem rt65 : run true 65 = dec (unp (iterP true 65)) :=
  chk_sound true 64 qt64 rt64

def qt65 : chk true 65 = true := by decide +kernel

theorem rt66 : run true 66 = dec (unp (iterP true 66)) :=
  chk_sound true 65 qt65 rt65

def qt66 : chk true 66 = true := by decide +kernel

theorem rt67 : run true 67 = dec (unp (iterP true 67)) :=
  chk_sound true 66 qt66 rt66

def qt67 : chk true 67 = true := by decide +kernel

theorem rt68 : run true 68 = dec (unp (iterP true 68)) :=
  chk_sound true 67 qt67 rt67

def qt68 : chk true 68 = true := by decide +kernel

theorem rt69 : run true 69 = dec (unp (iterP true 69)) :=
  chk_sound true 68 qt68 rt68

def qt69 : chk true 69 = true := by decide +kernel

theorem rt70 : run true 70 = dec (unp (iterP true 70)) :=
  chk_sound true 69 qt69 rt69

def qt70 : chk true 70 = true := by decide +kernel

theorem rt71 : run true 71 = dec (unp (iterP true 71)) :=
  chk_sound true 70 qt70 rt70

def qt71 : chk true 71 = true := by decide +kernel

theorem rt72 : run true 72 = dec (unp (iterP true 72)) :=
  chk_sound true 71 qt71 rt71

def qt72 : chk true 72 = true := by decide +kernel

theorem rt73 : run true 73 = dec (unp (iterP true 73)) :=
  chk_sound true 72 qt72 rt72

def qt73 : chk true 73 = true := by decide +kernel

theorem rt74 : run true 74 = dec (unp (iterP true 74)) :=
  chk_sound true 73 qt73 rt73

def qt74 : chk true 74 = true := by decide +kernel

theorem rt75 : run true 75 = dec (unp (iterP true 75)) :=
  chk_sound true 74 qt74 rt74

def qt75 : chk true 75 = true := by decide +kernel

theorem rt76 : run true 76 = dec (unp (iterP true 76)) :=
  chk_sound true 75 qt75 rt75

def qt76 : chk true 76 = true := by decide +kernel

theorem rt77 : run true 77 = dec (unp (iterP true 77)) :=
  chk_sound true 76 qt76 rt76

def qt77 : chk true 77 = true := by decide +kernel

theorem rt78 : run true 78 = dec (unp (iterP true 78)) :=
  chk_sound true 77 qt77 rt77

def qt78 : chk true 78 = true := by decide +kernel

theorem rt79 : run true 79 = dec (unp (iterP true 79)) :=
  chk_sound true 78 qt78 rt78

def qt79 : chk true 79 = true := by decide +kernel

theorem rt80 : run true 80 = dec (unp (iterP true 80)) :=
  chk_sound true 79 qt79 rt79

def qt80 : chk true 80 = true := by decide +kernel

theorem rt81 : run true 81 = dec (unp (iterP true 81)) :=
  chk_sound true 80 qt80 rt80

def qt81 : chk true 81 = true := by decide +kernel

theorem rt82 : run true 82 = dec (unp (iterP true 82)) :=
  chk_sound true 81 qt81 rt81

def qt82 : chk true 82 = true := by decide +kernel

theorem rt83 : run true 83 = dec (unp (iterP true 83)) :=
  chk_sound true 82 qt82 rt82

def qt83 : chk true 83 = true := by decide +kernel

theorem rt84 : run true 84 = dec (unp (iterP true 84)) :=
  chk_sound true 83 qt83 rt83

def qt84 : chk true 84 = true := by decide +kernel

theorem rt85 : run true 85 = dec (unp (iterP true 85)) :=
  chk_sound true 84 qt84 rt84

def qt85 : chk true 85 = true := by decide +kernel

theorem rt86 : run true 86 = dec (unp (iterP true 86)) :=
  chk_sound true 85 qt85 rt85

def qt86 : chk true 86 = true := by decide +kernel

theorem rt87 : run true 87 = dec (unp (iterP true 87)) :=
  chk_sound true 86 qt86 rt86

def qt87 : chk true 87 = true := by decide +kernel

theorem rt88 : run true 88 = dec (unp (iterP true 88)) :=
  chk_sound true 87 qt87 rt87

def qt88 : chk true 88 = true := by decide +kernel

theorem rt89 : run true 89 = dec (unp (iterP true 89)) :=
  chk_sound true 88 qt88 rt88

def qt89 : chk true 89 = true := by decide +kernel

theorem rt90 : run true 90 = dec (unp (iterP true 90)) :=
  chk_sound true 89 qt89 rt89

def qt90 : chk true 90 = true := by decide +kernel

theorem rt91 : run true 91 = dec (unp (iterP true 91)) :=
  chk_sound true 90 qt90 rt90

def qt91 : chk true 91 = true := by decide +kernel

theorem rt92 : run true 92 = dec (unp (iterP true 92)) :=
  chk_sound true 91 qt91 rt91

def qt92 : chk true 92 = true := by decide +kernel

theorem rt93 : run true 93 = dec (unp (iterP true 93)) :=
  chk_sound true 92 qt92 rt92

def qt93 : chk true 93 = true := by decide +kernel

theorem rt94 : run true 94 = dec (unp (iterP true 94)) :=
  chk_sound true 93 qt93 rt93

def qt94 : chk true 94 = true := by decide +kernel

theorem rt95 : run true 95 = dec (unp (iterP true 95)) :=
  chk_sound true 94 qt94 rt94

def qt95 : chk true 95 = true := by decide +kernel

theorem rt96 : run true 96 = dec (unp (iterP true 96)) :=
  chk_sound true 95 qt95 rt95

def qt96 : chk true 96 = true := by decide +kernel

theorem rt97 : run true 97 = dec (unp (iterP true 97)) :=
  chk_sound true 96 qt96 rt96

def qt97 : chk true 97 = true := by decide +kernel

theorem rt98 : run true 98 = dec (unp (iterP true 98)) :=
  chk_sound true 97 qt97 rt97

def qt98 : chk true 98 = true := by decide +kernel

theorem rt99 : run true 99 = dec (unp (iterP true 99)) :=
  chk_sound true 98 qt98 rt98

def qt99 : chk true 99 = true := by decide +kernel

theorem rt100 : run true 100 = dec (unp (iterP true 100)) :=
  chk_sound true 99 qt99 rt99

def qt100 : chk true 100 = true := by decide +kernel

theorem rt101 : run true 101 = dec (unp (iterP true 101)) :=
  chk_sound true 100 qt100 rt100

def qt101 : chk true 101 = true := by decide +kernel

theorem rt102 : run true 102 = dec (unp (iterP true 102)) :=
  chk_sound true 101 qt101 rt101

def qt102 : chk true 102 = true := by decide +kernel

theorem rt103 : run true 103 = dec (unp (iterP true 103)) :=
  chk_sound true 102 qt102 rt102

def qt103 : chk true 103 = true := by decide +kernel

theorem rt104 : run true 104 = dec (unp (iterP true 104)) :=
  chk_sound true 103 qt103 rt103

def qt104 : chk true 104 = true := by decide +kernel

theorem rt105 : run true 105 = dec (unp (iterP true 105)) :=
  chk_sound true 104 qt104 rt104

def qt105 : chk true 105 = true := by decide +kernel

theorem rt106 : run true 106 = dec (unp (iterP true 106)) :=
  chk_sound true 105 qt105 rt105

def qt106 : chk true 106 = true := by decide +kernel

theorem rt107 : run true 107 = dec (unp (iterP true 107)) :=
  chk_sound true 106 qt106 rt106

def qt107 : chk true 107 = true := by decide +kernel

theorem rt108 : run true 108 = dec (unp (iterP true 108)) :=
  chk_sound true 107 qt107 rt107

def qt108 : chk true 108 = true := by decide +kernel

theorem rt109 : run true 109 = dec (unp (iterP true 109)) :=
  chk_sound true 108 qt108 rt108

def qt109 : chk true 109 = true := by decide +kernel

theorem rt110 : run true 110 = dec (unp (iterP true 110)) :=
  chk_sound true 109 qt109 rt109

def qt110 : chk true 110 = true := by decide +kernel

theorem rt111 : run true 111 = dec (unp (iterP true 111)) :=
  chk_sound true 110 qt110 rt110

def qt111 : chk true 111 = true := by decide +kernel

theorem rt112 : run true 112 = dec (unp (iterP true 112)) :=
  chk_sound true 111 qt111 rt111

def qt112 : chk true 112 = true := by decide +kernel

theorem rt113 : run true 113 = dec (unp (iterP true 113)) :=
  chk_sound true 112 qt112 rt112

def qt113 : chk true 113 = true := by decide +kernel

theorem rt114 : run true 114 = dec (unp (iterP true 114)) :=
  chk_sound true 113 qt113 rt113

def qt114 : chk true 114 = true := by decide +kernel

theorem rt115 : run true 115 = dec (unp (iterP true 115)) :=
  chk_sound true 114 qt114 rt114

def qt115 : chk true 115 = true := by decide +kernel

theorem rt116 : run true 116 = dec (unp (iterP true 116)) :=
  chk_sound true 115 qt115 rt115

def qt116 : chk true 116 = true := by decide +kernel

theorem rt117 : run true 117 = dec (unp (iterP true 117)) :=
  chk_sound true 116 qt116 rt116

def qt117 : chk true 117 = true := by decide +kernel

theorem rt118 : run true 118 = dec (unp (iterP true 118)) :=
  chk_sound true 117 qt117 rt117

def qt118 : chk true 118 = true := by decide +kernel

theorem rt119 : run true 119 = dec (unp (iterP true 119)) :=
  chk_sound true 118 qt118 rt118

def qt119 : chk true 119 = true := by decide +kernel

theorem rt120 : run true 120 = dec (unp (iterP true 120)) :=
  chk_sound true 119 qt119 rt119

def qt120 : chk true 120 = true := by decide +kernel

theorem rt121 : run true 121 = dec (unp (iterP true 121)) :=
  chk_sound true 120 qt120 rt120

def qt121 : chk true 121 = true := by decide +kernel

theorem rt122 : run true 122 = dec (unp (iterP true 122)) :=
  chk_sound true 121 qt121 rt121

def qt122 : chk true 122 = true := by decide +kernel

theorem rt123 : run true 123 = dec (unp (iterP true 123)) :=
  chk_sound true 122 qt122 rt122

def qt123 : chk true 123 = true := by decide +kernel

theorem rt124 : run true 124 = dec (unp (iterP true 124)) :=
  chk_sound true 123 qt123 rt123

def qt124 : chk true 124 = true := by decide +kernel

theorem rt125 : run true 125 = dec (unp (iterP true 125)) :=
  chk_sound true 124 qt124 rt124

def qt125 : chk true 125 = true := by decide +kernel

theorem rt126 : run true 126 = dec (unp (iterP true 126)) :=
  chk_sound true 125 qt125 rt125

def qt126 : chk true 126 = true := by decide +kernel

theorem rt127 : run true 127 = dec (unp (iterP true 127)) :=
  chk_sound true 126 qt126 rt126

def qt127 : chk true 127 = true := by decide +kernel

theorem rt128 : run true 128 = dec (unp (iterP true 128)) :=
  chk_sound true 127 qt127 rt127

def ft : iterK true 128 (fun p => p.2.2.1) = 7273 := by decide +kernel

theorem tt : term true 128 = 7273 :=
  term_of true 128 7273 rt128 ft

theorem rf0 : run false 0 = dec (unp (iterP false 0)) := run_zero false

def qf0 : chk false 0 = true := by decide +kernel

theorem rf1 : run false 1 = dec (unp (iterP false 1)) :=
  chk_sound false 0 qf0 rf0

def qf1 : chk false 1 = true := by decide +kernel

theorem rf2 : run false 2 = dec (unp (iterP false 2)) :=
  chk_sound false 1 qf1 rf1

def qf2 : chk false 2 = true := by decide +kernel

theorem rf3 : run false 3 = dec (unp (iterP false 3)) :=
  chk_sound false 2 qf2 rf2

def qf3 : chk false 3 = true := by decide +kernel

theorem rf4 : run false 4 = dec (unp (iterP false 4)) :=
  chk_sound false 3 qf3 rf3

def qf4 : chk false 4 = true := by decide +kernel

theorem rf5 : run false 5 = dec (unp (iterP false 5)) :=
  chk_sound false 4 qf4 rf4

def qf5 : chk false 5 = true := by decide +kernel

theorem rf6 : run false 6 = dec (unp (iterP false 6)) :=
  chk_sound false 5 qf5 rf5

def qf6 : chk false 6 = true := by decide +kernel

theorem rf7 : run false 7 = dec (unp (iterP false 7)) :=
  chk_sound false 6 qf6 rf6

def qf7 : chk false 7 = true := by decide +kernel

theorem rf8 : run false 8 = dec (unp (iterP false 8)) :=
  chk_sound false 7 qf7 rf7

def qf8 : chk false 8 = true := by decide +kernel

theorem rf9 : run false 9 = dec (unp (iterP false 9)) :=
  chk_sound false 8 qf8 rf8

def qf9 : chk false 9 = true := by decide +kernel

theorem rf10 : run false 10 = dec (unp (iterP false 10)) :=
  chk_sound false 9 qf9 rf9

def qf10 : chk false 10 = true := by decide +kernel

theorem rf11 : run false 11 = dec (unp (iterP false 11)) :=
  chk_sound false 10 qf10 rf10

def qf11 : chk false 11 = true := by decide +kernel

theorem rf12 : run false 12 = dec (unp (iterP false 12)) :=
  chk_sound false 11 qf11 rf11

def qf12 : chk false 12 = true := by decide +kernel

theorem rf13 : run false 13 = dec (unp (iterP false 13)) :=
  chk_sound false 12 qf12 rf12

def qf13 : chk false 13 = true := by decide +kernel

theorem rf14 : run false 14 = dec (unp (iterP false 14)) :=
  chk_sound false 13 qf13 rf13

def qf14 : chk false 14 = true := by decide +kernel

theorem rf15 : run false 15 = dec (unp (iterP false 15)) :=
  chk_sound false 14 qf14 rf14

def qf15 : chk false 15 = true := by decide +kernel

theorem rf16 : run false 16 = dec (unp (iterP false 16)) :=
  chk_sound false 15 qf15 rf15

def qf16 : chk false 16 = true := by decide +kernel

theorem rf17 : run false 17 = dec (unp (iterP false 17)) :=
  chk_sound false 16 qf16 rf16

def qf17 : chk false 17 = true := by decide +kernel

theorem rf18 : run false 18 = dec (unp (iterP false 18)) :=
  chk_sound false 17 qf17 rf17

def qf18 : chk false 18 = true := by decide +kernel

theorem rf19 : run false 19 = dec (unp (iterP false 19)) :=
  chk_sound false 18 qf18 rf18

def qf19 : chk false 19 = true := by decide +kernel

theorem rf20 : run false 20 = dec (unp (iterP false 20)) :=
  chk_sound false 19 qf19 rf19

def qf20 : chk false 20 = true := by decide +kernel

theorem rf21 : run false 21 = dec (unp (iterP false 21)) :=
  chk_sound false 20 qf20 rf20

def qf21 : chk false 21 = true := by decide +kernel

theorem rf22 : run false 22 = dec (unp (iterP false 22)) :=
  chk_sound false 21 qf21 rf21

def qf22 : chk false 22 = true := by decide +kernel

theorem rf23 : run false 23 = dec (unp (iterP false 23)) :=
  chk_sound false 22 qf22 rf22

def qf23 : chk false 23 = true := by decide +kernel

theorem rf24 : run false 24 = dec (unp (iterP false 24)) :=
  chk_sound false 23 qf23 rf23

def qf24 : chk false 24 = true := by decide +kernel

theorem rf25 : run false 25 = dec (unp (iterP false 25)) :=
  chk_sound false 24 qf24 rf24

def qf25 : chk false 25 = true := by decide +kernel

theorem rf26 : run false 26 = dec (unp (iterP false 26)) :=
  chk_sound false 25 qf25 rf25

def qf26 : chk false 26 = true := by decide +kernel

theorem rf27 : run false 27 = dec (unp (iterP false 27)) :=
  chk_sound false 26 qf26 rf26

def qf27 : chk false 27 = true := by decide +kernel

theorem rf28 : run false 28 = dec (unp (iterP false 28)) :=
  chk_sound false 27 qf27 rf27

def qf28 : chk false 28 = true := by decide +kernel

theorem rf29 : run false 29 = dec (unp (iterP false 29)) :=
  chk_sound false 28 qf28 rf28

def qf29 : chk false 29 = true := by decide +kernel

theorem rf30 : run false 30 = dec (unp (iterP false 30)) :=
  chk_sound false 29 qf29 rf29

def qf30 : chk false 30 = true := by decide +kernel

theorem rf31 : run false 31 = dec (unp (iterP false 31)) :=
  chk_sound false 30 qf30 rf30

def qf31 : chk false 31 = true := by decide +kernel

theorem rf32 : run false 32 = dec (unp (iterP false 32)) :=
  chk_sound false 31 qf31 rf31

def qf32 : chk false 32 = true := by decide +kernel

theorem rf33 : run false 33 = dec (unp (iterP false 33)) :=
  chk_sound false 32 qf32 rf32

def qf33 : chk false 33 = true := by decide +kernel

theorem rf34 : run false 34 = dec (unp (iterP false 34)) :=
  chk_sound false 33 qf33 rf33

def qf34 : chk false 34 = true := by decide +kernel

theorem rf35 : run false 35 = dec (unp (iterP false 35)) :=
  chk_sound false 34 qf34 rf34

def qf35 : chk false 35 = true := by decide +kernel

theorem rf36 : run false 36 = dec (unp (iterP false 36)) :=
  chk_sound false 35 qf35 rf35

def qf36 : chk false 36 = true := by decide +kernel

theorem rf37 : run false 37 = dec (unp (iterP false 37)) :=
  chk_sound false 36 qf36 rf36

def qf37 : chk false 37 = true := by decide +kernel

theorem rf38 : run false 38 = dec (unp (iterP false 38)) :=
  chk_sound false 37 qf37 rf37

def qf38 : chk false 38 = true := by decide +kernel

theorem rf39 : run false 39 = dec (unp (iterP false 39)) :=
  chk_sound false 38 qf38 rf38

def qf39 : chk false 39 = true := by decide +kernel

theorem rf40 : run false 40 = dec (unp (iterP false 40)) :=
  chk_sound false 39 qf39 rf39

def qf40 : chk false 40 = true := by decide +kernel

theorem rf41 : run false 41 = dec (unp (iterP false 41)) :=
  chk_sound false 40 qf40 rf40

def qf41 : chk false 41 = true := by decide +kernel

theorem rf42 : run false 42 = dec (unp (iterP false 42)) :=
  chk_sound false 41 qf41 rf41

def qf42 : chk false 42 = true := by decide +kernel

theorem rf43 : run false 43 = dec (unp (iterP false 43)) :=
  chk_sound false 42 qf42 rf42

def qf43 : chk false 43 = true := by decide +kernel

theorem rf44 : run false 44 = dec (unp (iterP false 44)) :=
  chk_sound false 43 qf43 rf43

def qf44 : chk false 44 = true := by decide +kernel

theorem rf45 : run false 45 = dec (unp (iterP false 45)) :=
  chk_sound false 44 qf44 rf44

def qf45 : chk false 45 = true := by decide +kernel

theorem rf46 : run false 46 = dec (unp (iterP false 46)) :=
  chk_sound false 45 qf45 rf45

def qf46 : chk false 46 = true := by decide +kernel

theorem rf47 : run false 47 = dec (unp (iterP false 47)) :=
  chk_sound false 46 qf46 rf46

def qf47 : chk false 47 = true := by decide +kernel

theorem rf48 : run false 48 = dec (unp (iterP false 48)) :=
  chk_sound false 47 qf47 rf47

def qf48 : chk false 48 = true := by decide +kernel

theorem rf49 : run false 49 = dec (unp (iterP false 49)) :=
  chk_sound false 48 qf48 rf48

def qf49 : chk false 49 = true := by decide +kernel

theorem rf50 : run false 50 = dec (unp (iterP false 50)) :=
  chk_sound false 49 qf49 rf49

def qf50 : chk false 50 = true := by decide +kernel

theorem rf51 : run false 51 = dec (unp (iterP false 51)) :=
  chk_sound false 50 qf50 rf50

def qf51 : chk false 51 = true := by decide +kernel

theorem rf52 : run false 52 = dec (unp (iterP false 52)) :=
  chk_sound false 51 qf51 rf51

def qf52 : chk false 52 = true := by decide +kernel

theorem rf53 : run false 53 = dec (unp (iterP false 53)) :=
  chk_sound false 52 qf52 rf52

def qf53 : chk false 53 = true := by decide +kernel

theorem rf54 : run false 54 = dec (unp (iterP false 54)) :=
  chk_sound false 53 qf53 rf53

def qf54 : chk false 54 = true := by decide +kernel

theorem rf55 : run false 55 = dec (unp (iterP false 55)) :=
  chk_sound false 54 qf54 rf54

def qf55 : chk false 55 = true := by decide +kernel

theorem rf56 : run false 56 = dec (unp (iterP false 56)) :=
  chk_sound false 55 qf55 rf55

def qf56 : chk false 56 = true := by decide +kernel

theorem rf57 : run false 57 = dec (unp (iterP false 57)) :=
  chk_sound false 56 qf56 rf56

def qf57 : chk false 57 = true := by decide +kernel

theorem rf58 : run false 58 = dec (unp (iterP false 58)) :=
  chk_sound false 57 qf57 rf57

def qf58 : chk false 58 = true := by decide +kernel

theorem rf59 : run false 59 = dec (unp (iterP false 59)) :=
  chk_sound false 58 qf58 rf58

def qf59 : chk false 59 = true := by decide +kernel

theorem rf60 : run false 60 = dec (unp (iterP false 60)) :=
  chk_sound false 59 qf59 rf59

def qf60 : chk false 60 = true := by decide +kernel

theorem rf61 : run false 61 = dec (unp (iterP false 61)) :=
  chk_sound false 60 qf60 rf60

def qf61 : chk false 61 = true := by decide +kernel

theorem rf62 : run false 62 = dec (unp (iterP false 62)) :=
  chk_sound false 61 qf61 rf61

def qf62 : chk false 62 = true := by decide +kernel

theorem rf63 : run false 63 = dec (unp (iterP false 63)) :=
  chk_sound false 62 qf62 rf62

def qf63 : chk false 63 = true := by decide +kernel

theorem rf64 : run false 64 = dec (unp (iterP false 64)) :=
  chk_sound false 63 qf63 rf63

def qf64 : chk false 64 = true := by decide +kernel

theorem rf65 : run false 65 = dec (unp (iterP false 65)) :=
  chk_sound false 64 qf64 rf64

def qf65 : chk false 65 = true := by decide +kernel

theorem rf66 : run false 66 = dec (unp (iterP false 66)) :=
  chk_sound false 65 qf65 rf65

def qf66 : chk false 66 = true := by decide +kernel

theorem rf67 : run false 67 = dec (unp (iterP false 67)) :=
  chk_sound false 66 qf66 rf66

def qf67 : chk false 67 = true := by decide +kernel

theorem rf68 : run false 68 = dec (unp (iterP false 68)) :=
  chk_sound false 67 qf67 rf67

def qf68 : chk false 68 = true := by decide +kernel

theorem rf69 : run false 69 = dec (unp (iterP false 69)) :=
  chk_sound false 68 qf68 rf68

def qf69 : chk false 69 = true := by decide +kernel

theorem rf70 : run false 70 = dec (unp (iterP false 70)) :=
  chk_sound false 69 qf69 rf69

def qf70 : chk false 70 = true := by decide +kernel

theorem rf71 : run false 71 = dec (unp (iterP false 71)) :=
  chk_sound false 70 qf70 rf70

def qf71 : chk false 71 = true := by decide +kernel

theorem rf72 : run false 72 = dec (unp (iterP false 72)) :=
  chk_sound false 71 qf71 rf71

def qf72 : chk false 72 = true := by decide +kernel

theorem rf73 : run false 73 = dec (unp (iterP false 73)) :=
  chk_sound false 72 qf72 rf72

def qf73 : chk false 73 = true := by decide +kernel

theorem rf74 : run false 74 = dec (unp (iterP false 74)) :=
  chk_sound false 73 qf73 rf73

def qf74 : chk false 74 = true := by decide +kernel

theorem rf75 : run false 75 = dec (unp (iterP false 75)) :=
  chk_sound false 74 qf74 rf74

def qf75 : chk false 75 = true := by decide +kernel

theorem rf76 : run false 76 = dec (unp (iterP false 76)) :=
  chk_sound false 75 qf75 rf75

def qf76 : chk false 76 = true := by decide +kernel

theorem rf77 : run false 77 = dec (unp (iterP false 77)) :=
  chk_sound false 76 qf76 rf76

def qf77 : chk false 77 = true := by decide +kernel

theorem rf78 : run false 78 = dec (unp (iterP false 78)) :=
  chk_sound false 77 qf77 rf77

def qf78 : chk false 78 = true := by decide +kernel

theorem rf79 : run false 79 = dec (unp (iterP false 79)) :=
  chk_sound false 78 qf78 rf78

def qf79 : chk false 79 = true := by decide +kernel

theorem rf80 : run false 80 = dec (unp (iterP false 80)) :=
  chk_sound false 79 qf79 rf79

def qf80 : chk false 80 = true := by decide +kernel

theorem rf81 : run false 81 = dec (unp (iterP false 81)) :=
  chk_sound false 80 qf80 rf80

def qf81 : chk false 81 = true := by decide +kernel

theorem rf82 : run false 82 = dec (unp (iterP false 82)) :=
  chk_sound false 81 qf81 rf81

def qf82 : chk false 82 = true := by decide +kernel

theorem rf83 : run false 83 = dec (unp (iterP false 83)) :=
  chk_sound false 82 qf82 rf82

def qf83 : chk false 83 = true := by decide +kernel

theorem rf84 : run false 84 = dec (unp (iterP false 84)) :=
  chk_sound false 83 qf83 rf83

def qf84 : chk false 84 = true := by decide +kernel

theorem rf85 : run false 85 = dec (unp (iterP false 85)) :=
  chk_sound false 84 qf84 rf84

def qf85 : chk false 85 = true := by decide +kernel

theorem rf86 : run false 86 = dec (unp (iterP false 86)) :=
  chk_sound false 85 qf85 rf85

def qf86 : chk false 86 = true := by decide +kernel

theorem rf87 : run false 87 = dec (unp (iterP false 87)) :=
  chk_sound false 86 qf86 rf86

def qf87 : chk false 87 = true := by decide +kernel

theorem rf88 : run false 88 = dec (unp (iterP false 88)) :=
  chk_sound false 87 qf87 rf87

def qf88 : chk false 88 = true := by decide +kernel

theorem rf89 : run false 89 = dec (unp (iterP false 89)) :=
  chk_sound false 88 qf88 rf88

def qf89 : chk false 89 = true := by decide +kernel

theorem rf90 : run false 90 = dec (unp (iterP false 90)) :=
  chk_sound false 89 qf89 rf89

def qf90 : chk false 90 = true := by decide +kernel

theorem rf91 : run false 91 = dec (unp (iterP false 91)) :=
  chk_sound false 90 qf90 rf90

def qf91 : chk false 91 = true := by decide +kernel

theorem rf92 : run false 92 = dec (unp (iterP false 92)) :=
  chk_sound false 91 qf91 rf91

def qf92 : chk false 92 = true := by decide +kernel

theorem rf93 : run false 93 = dec (unp (iterP false 93)) :=
  chk_sound false 92 qf92 rf92

def qf93 : chk false 93 = true := by decide +kernel

theorem rf94 : run false 94 = dec (unp (iterP false 94)) :=
  chk_sound false 93 qf93 rf93

def qf94 : chk false 94 = true := by decide +kernel

theorem rf95 : run false 95 = dec (unp (iterP false 95)) :=
  chk_sound false 94 qf94 rf94

def qf95 : chk false 95 = true := by decide +kernel

theorem rf96 : run false 96 = dec (unp (iterP false 96)) :=
  chk_sound false 95 qf95 rf95

def qf96 : chk false 96 = true := by decide +kernel

theorem rf97 : run false 97 = dec (unp (iterP false 97)) :=
  chk_sound false 96 qf96 rf96

def qf97 : chk false 97 = true := by decide +kernel

theorem rf98 : run false 98 = dec (unp (iterP false 98)) :=
  chk_sound false 97 qf97 rf97

def qf98 : chk false 98 = true := by decide +kernel

theorem rf99 : run false 99 = dec (unp (iterP false 99)) :=
  chk_sound false 98 qf98 rf98

def qf99 : chk false 99 = true := by decide +kernel

theorem rf100 : run false 100 = dec (unp (iterP false 100)) :=
  chk_sound false 99 qf99 rf99

def qf100 : chk false 100 = true := by decide +kernel

theorem rf101 : run false 101 = dec (unp (iterP false 101)) :=
  chk_sound false 100 qf100 rf100

def qf101 : chk false 101 = true := by decide +kernel

theorem rf102 : run false 102 = dec (unp (iterP false 102)) :=
  chk_sound false 101 qf101 rf101

def qf102 : chk false 102 = true := by decide +kernel

theorem rf103 : run false 103 = dec (unp (iterP false 103)) :=
  chk_sound false 102 qf102 rf102

def qf103 : chk false 103 = true := by decide +kernel

theorem rf104 : run false 104 = dec (unp (iterP false 104)) :=
  chk_sound false 103 qf103 rf103

def qf104 : chk false 104 = true := by decide +kernel

theorem rf105 : run false 105 = dec (unp (iterP false 105)) :=
  chk_sound false 104 qf104 rf104

def qf105 : chk false 105 = true := by decide +kernel

theorem rf106 : run false 106 = dec (unp (iterP false 106)) :=
  chk_sound false 105 qf105 rf105

def qf106 : chk false 106 = true := by decide +kernel

theorem rf107 : run false 107 = dec (unp (iterP false 107)) :=
  chk_sound false 106 qf106 rf106

def qf107 : chk false 107 = true := by decide +kernel

theorem rf108 : run false 108 = dec (unp (iterP false 108)) :=
  chk_sound false 107 qf107 rf107

def qf108 : chk false 108 = true := by decide +kernel

theorem rf109 : run false 109 = dec (unp (iterP false 109)) :=
  chk_sound false 108 qf108 rf108

def qf109 : chk false 109 = true := by decide +kernel

theorem rf110 : run false 110 = dec (unp (iterP false 110)) :=
  chk_sound false 109 qf109 rf109

def qf110 : chk false 110 = true := by decide +kernel

theorem rf111 : run false 111 = dec (unp (iterP false 111)) :=
  chk_sound false 110 qf110 rf110

def qf111 : chk false 111 = true := by decide +kernel

theorem rf112 : run false 112 = dec (unp (iterP false 112)) :=
  chk_sound false 111 qf111 rf111

def qf112 : chk false 112 = true := by decide +kernel

theorem rf113 : run false 113 = dec (unp (iterP false 113)) :=
  chk_sound false 112 qf112 rf112

def qf113 : chk false 113 = true := by decide +kernel

theorem rf114 : run false 114 = dec (unp (iterP false 114)) :=
  chk_sound false 113 qf113 rf113

def qf114 : chk false 114 = true := by decide +kernel

theorem rf115 : run false 115 = dec (unp (iterP false 115)) :=
  chk_sound false 114 qf114 rf114

def qf115 : chk false 115 = true := by decide +kernel

theorem rf116 : run false 116 = dec (unp (iterP false 116)) :=
  chk_sound false 115 qf115 rf115

def qf116 : chk false 116 = true := by decide +kernel

theorem rf117 : run false 117 = dec (unp (iterP false 117)) :=
  chk_sound false 116 qf116 rf116

def qf117 : chk false 117 = true := by decide +kernel

theorem rf118 : run false 118 = dec (unp (iterP false 118)) :=
  chk_sound false 117 qf117 rf117

def qf118 : chk false 118 = true := by decide +kernel

theorem rf119 : run false 119 = dec (unp (iterP false 119)) :=
  chk_sound false 118 qf118 rf118

def qf119 : chk false 119 = true := by decide +kernel

theorem rf120 : run false 120 = dec (unp (iterP false 120)) :=
  chk_sound false 119 qf119 rf119

def qf120 : chk false 120 = true := by decide +kernel

theorem rf121 : run false 121 = dec (unp (iterP false 121)) :=
  chk_sound false 120 qf120 rf120

def qf121 : chk false 121 = true := by decide +kernel

theorem rf122 : run false 122 = dec (unp (iterP false 122)) :=
  chk_sound false 121 qf121 rf121

def qf122 : chk false 122 = true := by decide +kernel

theorem rf123 : run false 123 = dec (unp (iterP false 123)) :=
  chk_sound false 122 qf122 rf122

def qf123 : chk false 123 = true := by decide +kernel

theorem rf124 : run false 124 = dec (unp (iterP false 124)) :=
  chk_sound false 123 qf123 rf123

def qf124 : chk false 124 = true := by decide +kernel

theorem rf125 : run false 125 = dec (unp (iterP false 125)) :=
  chk_sound false 124 qf124 rf124

def qf125 : chk false 125 = true := by decide +kernel

theorem rf126 : run false 126 = dec (unp (iterP false 126)) :=
  chk_sound false 125 qf125 rf125

def qf126 : chk false 126 = true := by decide +kernel

theorem rf127 : run false 127 = dec (unp (iterP false 127)) :=
  chk_sound false 126 qf126 rf126

def qf127 : chk false 127 = true := by decide +kernel

theorem rf128 : run false 128 = dec (unp (iterP false 128)) :=
  chk_sound false 127 qf127 rf127

def ff : iterK false 128 (fun p => p.2.2.1) = 7277 := by decide +kernel

theorem tf : term false 128 = 7277 :=
  term_of false 128 7277 rf128 ff

theorem ne128 : term true (2 ^ 7) ≠ term false (2 ^ 7) := by
  have h : (2 : ℕ) ^ 7 = 128 := by norm_num
  rw [h, tt, tf]
  decide

end OMA.Aux327330

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327330.main) := by
  intro h
  exact OMA.Aux327330.ne128 (h 7)
