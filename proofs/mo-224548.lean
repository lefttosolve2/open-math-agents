import OMAStatements.S_mo_224548
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

open OMA.S_mo_224548

namespace OMA.P_mo_224548

lemma decode (a b : Nat) : unpair (pair a b) = (a,b) := by
  by_cases h : a < b
  · rw [pair, if_pos h, unpair, Nat.sqrt_add_eq b (by omega)]
    simp [show b * b + a - b * b = a by omega, h]
  · rw [pair, if_neg h, unpair, Nat.add_assoc, Nat.sqrt_add_eq a (by omega)]
    simp [show a * a + (a + b) - a * a = a + b by omega,
      show ¬ a + b < a by omega]

lemma baseMono {base p x a b v} (h : a ≤ b) (e : runBase base p x a = some v) :
    runBase base p x b = some v := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact e
  | succ b ih =>
    by_cases hb : a ≤ b
    · rw [runBase.eq_2, ih hb]
    · obtain rfl : a = b + 1 := by omega
      exact e

lemma fuelMono (base : Nat → Nat → Nat → Option Nat) (p x a b v : Nat)
    (h : a ≤ b) (e : evalM base p x a = some v) : evalM base p x b = some v := by
  induction a using Nat.strong_induction_on generalizing p x b v with
  | h a ih =>
    cases a with
    | zero => simp [evalM] at e
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have hab : a ≤ b := by omega
        rw [evalM.eq_2] at e ⊢
        by_cases h0 : p % 4 = 0
        · simp only [if_pos h0] at e ⊢
          exact baseMono hab e
        by_cases h1 : p % 4 = 1
        · simp only [if_neg h0, if_pos h1] at e ⊢
          cases hc : evalM base (p / 4) x a with
          | none => simp [hc] at e
          | some B =>
            rw [ih a (by omega) (p / 4) x b B hab hc]
            by_cases hB : B + 1 ≤ a
            · simpa only [hc, dif_pos hB, dif_pos (hB.trans hab)] using e
            · simp [hc, hB] at e
        by_cases h2 : p % 4 = 2
        · simp only [if_neg h0, if_neg h1, if_pos h2] at e ⊢
          split at e
          · rename_i hs
            rw [dif_pos ⟨hs.1.trans hab, hs.2.trans hab⟩]
            simpa only [Nat.min_def, if_pos hs.1, if_pos (hs.1.trans hab)] using e
          · contradiction
        · simp only [if_neg h0, if_neg h1, if_neg h2] at e ⊢
          split at e
          · rename_i hs
            rw [if_pos hs]
            exact ih a (by omega) _ _ b v hab e
          · rename_i hs
            simpa only [if_neg hs] using e

lemma decodeTag (p r : Nat) (hr : r < 4) :
    (4*p+r) % 4 = r ∧ (4*p+r) / 4 = p := by omega

lemma diagonal {base T} (ht : TimeConstructible base T) :
    ∃ L, InDTIME base (fun x => T x + 2) L ∧
      ∀ f, (∀ q, ∃ y, f (pair q y) ≤ T (pair q y)) → ¬ InDTIME base f L := by
  obtain ⟨c, hc⟩ := ht
  let d := 4*c+1
  let L := fun x => evalM base d x (T x+2) = some 1
  have hd (x : Nat) : evalM base d x (T x+2) =
      match evalM base (unpair x).1 x (T x) with
      | some v => some (if v % 2 = 1 then 0 else 1)
      | none => some 0 := by
    obtain ⟨hr, hb⟩ := decodeTag c 1 (by decide)
    change evalM base (4*c+1) x ((T x+1)+1) = _
    rw [evalM.eq_2]
    simp only [hr, hb, if_false, if_true, Nat.one_ne_zero,
      fuelMono base c x (T x) (T x+1) (T x) (by omega) (hc x), dif_pos (Nat.le_refl _)]
    cases evalM base (unpair x).1 x (T x) <;> rfl
  refine ⟨L, ⟨d, ?_⟩, ?_⟩
  · intro x
    unfold L
    rw [hd]
    split
    · split
      · exact ⟨0, rfl, by simp⟩
      · exact ⟨1, rfl, by simp⟩
    · exact ⟨0, rfl, by simp⟩
  · rintro f hf ⟨p, hp⟩
    obtain ⟨y, hy⟩ := hf p
    obtain ⟨v, hv, hL⟩ := hp (pair p y)
    have hv' := fuelMono _ _ _ _ _ _ hy hv
    unfold L at hL
    rw [hd, decode, hv'] at hL
    by_cases he : v % 2 = 1 <;> simp [he] at hL

lemma slice (T f : Nat → Nat) (h : ∃ N, ∀ x, N ≤ x → f x ≤ T x) :
    ∀ q, ∃ y, f (pair q y) ≤ T (pair q y) := by
  rintro q
  obtain ⟨N,hN⟩ := h
  refine ⟨N+q+1, hN _ ?_⟩
  rw [pair, if_pos (by omega)]
  nlinarith

lemma scan (chk : Nat → Option Nat) (n : Nat) :
    scanWitness chk n % 2 = 1 ↔ ∃ w < n, ∃ v, chk w = some v ∧ v % 2 = 1 := by
  induction n with
  | zero => simp [scanWitness]
  | succ n ih =>
    rw [scanWitness.eq_2]
    have hs : ∀ w : Nat, w < n+1 ↔ w < n ∨ w = n := by omega
    simp only [hs, or_and_right, exists_or, exists_eq_left, ← ih]
    cases he : chk n <;> simp [he]
    rename_i v
    by_cases h : v % 2 = 1 <;> simp [h]

lemma twoBound (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

lemma expBound (x a b : Nat) : x^a + x^b + a + b + 1 < x^(a+b+4) + (a+b+4) := by
  by_cases hx : x ≤ 1
  · have ha := Nat.pow_le_pow_left hx a
    have hb := Nat.pow_le_pow_left hx b
    simp only [Nat.one_pow] at ha hb
    omega
  · have ha : x^a ≤ x^(a+b) := Nat.pow_le_pow_right (by omega) (by omega)
    have hb : x^b ≤ x^(a+b) := Nat.pow_le_pow_right (by omega) (by omega)
    have hc : 2 * x^(a+b) ≤ x^(a+b+1) := by
      rw [pow_succ, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    have hd : x^(a+b+1) ≤ x^(a+b+4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

lemma npExp {base L} : InNP base L → InEXP base L := by
  rintro ⟨pv,a,b,_,hL⟩
  refine ⟨a+b+4, 4*pair pv (pair a b)+2, ?_⟩
  intro x
  let V := x^b+b
  let W := 2^(x^a+a)
  let C := 2^(x^(a+b+4)+(a+b+4))
  have hC : W * (V+1) < C := by
    calc
      _ ≤ W * 2^V := Nat.mul_le_mul_left _ (twoBound V)
      _ = 2^(x^a+a+V) := by simp only [W, pow_add]
      _ < C := by
        apply Nat.pow_lt_pow_right (by decide)
        have := expBound x a b
        dsimp [V]
        omega
  have hV : V ≤ C-1 := by
    have hW : 0 < W := pow_pos (by decide) _
    have := Nat.le_mul_of_pos_left (V+1) hW
    omega
  obtain ⟨hr,hb⟩ := decodeTag (pair pv (pair a b)) 2 (by decide)
  refine ⟨scanWitness (fun w => evalM base pv (pair x w) V) W, ?_, ?_⟩
  · change evalM base _ x C = _
    have hCe : C = (C-1)+1 := by omega
    conv => lhs; rw [hCe, evalM.eq_2]
    simp only [hr, hb, decode, Prod.fst, Prod.snd, if_false, if_true]
    change (if _ : V ≤ C-1 ∧ W*(V+1) ≤ C-1 then _ else none) = _
    rw [dif_pos ⟨hV, by omega⟩]
    simp [V, W, Nat.min_def, hV]
  · rw [scan]
    exact hL x

lemma padBound (x k : Nat) :
    (pair x (x*x))^k+k+1 ≤ x^(5*k+3^k+k+2)+(5*k+3^k+k+2) := by
  by_cases hx : x ≤ 1
  · rcases show x = 0 ∨ x = 1 by omega with rfl | rfl
    · generalize 3^k = z
      cases k <;> simp [pair, Nat.zero_pow] <;> omega
    · simp [pair]
      omega
  · have hxx : x < x*x := by nlinarith
    have hp : pair x (x*x) ≤ x^5 := by
      rw [pair, if_pos hxx]
      have h4 : x ≤ x^4 := by
        simpa using (Nat.pow_le_pow_right (n := x) (by omega) (show 1 ≤ 4 by decide))
      have h5 : 2*x^4 ≤ x^5 := by
        rw [show (5 : Nat) = 4+1 by decide, pow_succ, Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
      nlinarith
    generalize 3^k = z
    have h : (pair x (x*x))^k ≤ x^(5*k+z+k+2) := calc
      _ ≤ (x^5)^k := Nat.pow_le_pow_left hp k
      _ = x^(5*k) := (pow_mul x 5 k).symm
      _ ≤ _ := Nat.pow_le_pow_right (n := x) (by omega) (by omega)
    omega

lemma pad {base L} : InNP base L → InNP base (fun x => L (pair x (x*x))) := by
  rintro ⟨pv,kw,kt,ht,hL⟩
  let K := fun k : Nat => 5*k+3^k+k+2
  let p := 4*pair pv kw+3
  have hp (x w : Nat) :
      evalM base p (pair x w) (x^(K kt)+K kt) =
        if w < 2^((pair x (x*x))^kw+kw) then
          evalM base pv (pair (pair x (x*x)) w) (x^(K kt)+K kt-1)
        else some 0 := by
    have hV := padBound x kt
    change evalM base (4*pair pv kw+3) (pair x w) (x^(K kt)+K kt) = _
    obtain ⟨hr,hb⟩ := decodeTag (pair pv kw) 3 (by decide)
    have he : x^(K kt)+K kt = (x^(K kt)+K kt-1)+1 := by dsimp [K]; omega
    conv => lhs; rw [he, evalM.eq_2]
    simp [hr, hb, decode]
  have hm (x w v : Nat) :
      evalM base pv (pair (pair x (x*x)) w) ((pair x (x*x))^kt+kt) = some v →
      evalM base pv (pair (pair x (x*x)) w) (x^(K kt)+K kt-1) = some v := by
    apply fuelMono
    have := padBound x kt
    dsimp [K]
    omega
  refine ⟨p, K kw, K kt, ?_, ?_⟩
  · intro x w _
    rw [hp]
    split
    · obtain ⟨v,hv⟩ := ht _ w (by assumption)
      exact ⟨v,hm x w v hv⟩
    · exact ⟨0,rfl⟩
  · intro x
    change L (pair x (x*x)) ↔ _
    rw [hL]
    constructor
    · rintro ⟨w,hw,v,hv,hodd⟩
      refine ⟨w, Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) ?_), v, ?_, hodd⟩
      · have := padBound x kw
        dsimp [K]
        omega
      · rw [hp, if_pos hw]
        exact hm x w v hv
    · rintro ⟨w,_,v,hv,hodd⟩
      rw [hp] at hv
      split at hv
      · rename_i hw
        obtain ⟨u,hu⟩ := ht _ w hw
        have : u = v := Option.some.inj ((hm x w u hu).symm.trans hv)
        exact ⟨w,hw,u,hu,by simpa [this] using hodd⟩
      · have hz : v = 0 := (Option.some.inj hv).symm
        subst v
        simp at hodd

end OMA.P_mo_224548

open OMA.P_mo_224548

theorem OMA.solution : type_of% @OMA.S_mo_224548.main := by
  have poly : ∀ base T, TimeConstructible base T → SuperPoly T →
      ∃ L, InDTIME base (fun x => T x+2) L ∧ ¬ InP base L := by
    intro base T ht hs
    obtain ⟨L,hL,hn⟩ := diagonal ht
    exact ⟨L,hL,fun ⟨k,c,h⟩ => hn _ (slice T _ (hs k c)) h⟩
  refine ⟨⟨decode,fuelMono⟩, ⟨?_,poly⟩, ⟨?_,?_⟩, ⟨fun _ _ => npExp,?_⟩,
    ⟨?_,fun _ _ => pad⟩⟩
  · intro base T f ht hf
    obtain ⟨L,hL,hn⟩ := diagonal ht
    exact ⟨L,hL,hn f hf⟩
  · intro base T ht hs hi
    obtain ⟨L,hL,hn⟩ := poly base T ht hs
    exact ⟨L,hi L hL,hn⟩
  · intro base hp T ht hs hi
    obtain ⟨L,hL,hn⟩ := poly base T ht hs
    exact hn (hp L (hi L hL))
  · intro base T ht hs hi
    obtain ⟨L,hL,hn⟩ := diagonal ht
    obtain ⟨k,hk⟩ := npExp (hi L hL)
    exact hn _ (slice T _ (hs k)) hk
  · intro base T₀ T hi ht hf h
    obtain ⟨L,hL,hn⟩ := diagonal ht
    exact hn T₀ hf (hi L (h L hL))
