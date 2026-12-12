import OMAStatements.S_mo_224548
import Mathlib

-- Problem: mo-224548
-- Upstream: https://mathoverflow.net/questions/224548
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_224548
open OMA.S_mo_224548

theorem inv (a b : ℕ) : unpair (pair a b) = (a,b) := by
  unfold pair unpair
  split
  · simp [Nat.sqrt_add_eq b (a := a) (by omega), *]
  · rw [Nat.add_assoc, Nat.sqrt_add_eq a (a := a+b) (by omega)]
    simp

abbrev Machine := ℕ → ℕ → ℕ → Option ℕ

theorem step (b : Machine) (p x t v : ℕ) (h : evalM b p x t = some v) :
    evalM b p x (t+1) = some v := by
  induction t generalizing p x v with
  | zero => rw [evalM] at h; contradiction
  | succ t ih =>
    rw [evalM.eq_2] at h ⊢
    dsimp only at h ⊢
    split at h <;> rename_i h0
    · rw [if_pos h0, runBase, h]
    rw [if_neg h0]
    split at h <;> rename_i h1
    · rw [if_pos h1]
      split at h
      · contradiction
      next B he =>
        rw [ih _ _ B he]
        dsimp only
        split at h
        · rw [dif_pos (show B + 1 ≤ t + 1 by omega)]
          exact h
        · contradiction
    rw [if_neg h1]
    split at h <;> rename_i h2
    · rw [if_pos h2]
      split at h
      next hc =>
        rw [dif_pos (And.intro (Nat.le_succ_of_le hc.1) (Nat.le_succ_of_le hc.2))]
        simp only [Nat.min_def, if_pos hc.1, if_pos (Nat.le_succ_of_le hc.1)] at h ⊢
        exact h
      · contradiction
    rw [if_neg h2]
    split at h <;> rename_i hw
    · rw [if_pos hw]
      exact ih _ _ _ h
    · rw [if_neg hw]
      exact h

theorem mono (b : Machine) (p x s t v : ℕ) (hst : s ≤ t)
    (h : evalM b p x s = some v) : evalM b p x t = some v := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact step b p x t v ih

def flip (o : Option ℕ) : ℕ :=
  match o with
  | none => 0
  | some v => if v % 2 = 1 then 0 else 1

def diag (b : Machine) (T : ℕ → ℕ) (x : ℕ) : Prop :=
  flip (evalM b (unpair x).1 x (T x)) % 2 = 1

theorem clocked (b : Machine) (T : ℕ → ℕ) (ht : TimeConstructible b T) :
    InDTIME b (fun x => T x + 2) (diag b T) := by
  obtain ⟨p,hp⟩ := ht
  refine ⟨4*p+1, fun x => ⟨flip (evalM b (unpair x).1 x (T x)), ?_, Iff.rfl⟩⟩
  rw [evalM.eq_2, show (4*p+1)%4 = 1 by omega, show (4*p+1)/4 = p by omega]
  simp only [one_ne_zero, ↓reduceIte, step _ _ _ _ _ (hp x), le_refl]
  cases evalM b (unpair x).1 x (T x) <;> rfl

theorem separate (b : Machine) (T f : ℕ → ℕ)
    (dom : ∀ q, ∃ y, f (pair q y) ≤ T (pair q y)) : ¬ InDTIME b f (diag b T) := by
  rintro ⟨p,hp⟩
  obtain ⟨y,hy⟩ := dom p
  obtain ⟨v,hv,hl⟩ := hp (pair p y)
  unfold diag at hl
  rw [inv, mono _ _ _ _ _ _ hy hv] at hl
  by_cases h : v % 2 = 1 <;> simp [flip,h] at hl

theorem slice (T f : ℕ → ℕ) (h : ∃ N, ∀ n : ℕ, N ≤ n → f n ≤ T n)
    (q : ℕ) : ∃ y, f (pair q y) ≤ T (pair q y) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨q+N+1,hN _ ?_⟩
  rw [pair, if_pos (by omega)]
  nlinarith

theorem scan (c : ℕ → Option ℕ) (n : ℕ) :
    scanWitness c n % 2 = 1 ↔ ∃ w, w < n ∧ ∃ v, c w = some v ∧ v % 2 = 1 := by
  induction n with
  | zero => simp [scanWitness]
  | succ n ih =>
    rw [scanWitness]
    have aux (P : ℕ → Prop) : (∃ w, w < n+1 ∧ P w) ↔ P n ∨ ∃ w, w < n ∧ P w := by
      simp only [Nat.lt_succ_iff, le_iff_eq_or_lt, or_and_right, exists_or, exists_eq_left]
    rw [aux]
    cases h : c n with
    | none => simp [ih]
    | some v => by_cases hv : v % 2 = 1 <;> simp [hv,ih]

theorem sumBound (x a b : ℕ) :
    x^a + a + (x^b + b) + 1 ≤ x^(a+b+4) + (a+b+4) := by
  by_cases hx : x ≤ 1
  · have h (i : ℕ) : x^i ≤ 1 := by simpa using Nat.pow_le_pow_left hx i
    have := h a
    have := h b
    omega
  have ha := Nat.pow_le_pow_right (n := x) (by omega) (show a ≤ a+b+3 by omega)
  have hb := Nat.pow_le_pow_right (n := x) (by omega) (show b ≤ a+b+3 by omega)
  rw [show a+b+4 = a+b+3+1 by omega, pow_succ]
  have := Nat.mul_le_mul_left (x^(a+b+3)) (show 2 ≤ x by omega)
  nlinarith

theorem exponential (b : Machine) (L : ℕ → Prop) (h : InNP b L) : InEXP b L := by
  obtain ⟨p,a,d,_,hl⟩ := h
  let body := pair p (pair a d)
  refine ⟨a+d+4,4*body+2,?_⟩
  intro x
  let W := 2^(x^a+a)
  let V := x^d+d
  let t := W*(V+1)
  have hw : 0 < W := by unfold W; positivity
  have ht : V ≤ t := by unfold t; nlinarith
  have hbound : t+1 ≤ 2^(x^(a+d+4)+(a+d+4)) := by
    calc
      t+1 ≤ W*2^(V+1) := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self hw
      _ = 2^(x^a+a+(V+1)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold V; simpa [add_assoc] using sumBound x a d)
  refine ⟨scanWitness (fun w => evalM b p (pair x w) V) W, mono _ _ _ _ _ _ hbound ?_,
    (hl x).trans (scan _ _).symm⟩
  rw [evalM.eq_2, show (4*body+2)%4 = 2 by omega, show (4*body+2)/4 = body by omega]
  simp only [body, inv, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
  rw [dif_pos (And.intro ht (le_refl t))]
  unfold V at ht
  simp only [Nat.min_def, if_pos ht]
  rfl

def budget (d : ℕ) := 6*d+3^d+d+2

theorem padBound (x d : ℕ) :
    (pair x (x*x))^d+d+1 ≤ x^(budget d)+budget d := by
  unfold budget
  by_cases hx : x ≤ 1
  · have hy : pair x (x*x) ≤ 3 := by interval_cases x <;> decide
    have := Nat.pow_le_pow_left hy d
    omega
  have hy : pair x (x*x) ≤ x^6 := by
    rw [pair, if_pos (by nlinarith : x < x*x)]
    have h4 : x ≤ x^4 := by
      simpa using Nat.pow_le_pow_right (n := x) (by omega) (show 1 ≤ 4 by decide)
    have h2 : 2 ≤ x^2 := by nlinarith
    calc
      _ = x^4+x := by ring
      _ ≤ x^4*x^2 := by nlinarith
      _ = _ := by ring
  have h := Nat.pow_le_pow_left hy d
  rw [← pow_mul] at h
  have hle (z : ℕ) : 6*d ≤ 6*d+z+d+2 := by omega
  have := Nat.pow_le_pow_right (n := x) (by omega) (show 6*d ≤ 6*d+3^d+d+2 from hle _)
  rw [Nat.add_assoc]
  exact Nat.add_le_add (h.trans this) (show d+1 ≤ 6*d+3^d+d+2 from by generalize (3:ℕ)^d = z; omega)

theorem padding (b : Machine) (L : ℕ → Prop) (h : InNP b L) :
    InNP b (fun x => L (pair x (x*x))) := by
  obtain ⟨p,a,d,total,hl⟩ := h
  let body := pair p a
  let q := 4*body+3
  let y := fun x => pair x (x*x)
  have sim (x w : ℕ) :
      ∃ v, evalM b q (pair x w) (x^budget d+budget d) = some v ∧
        (v%2 = 1 ↔ w < 2^(y x ^ a+a) ∧
          ∃ u, evalM b p (pair (y x) w) (y x ^ d+d) = some u ∧ u%2 = 1) := by
    have eq : evalM b q (pair x w) (y x ^ d+d+1) =
        if w < 2^(y x ^ a+a) then evalM b p (pair (y x) w) (y x ^ d+d) else some 0 := by
      rw [evalM.eq_2, show q%4 = 3 by unfold q; omega, show q/4 = body by unfold q; omega]
      norm_num [body, inv, y]
    by_cases hw : w < 2^(y x ^ a+a)
    · obtain ⟨v,hv⟩ := total (y x) w hw
      rw [if_pos hw,hv] at eq
      exact ⟨v,mono _ _ _ _ _ _ (padBound x d) eq,by simp [hw,hv]⟩
    · rw [if_neg hw] at eq
      exact ⟨0,mono _ _ _ _ _ _ (padBound x d) eq,by simp [hw]⟩
  refine ⟨q,budget a,budget d,?_,?_⟩
  · intro x w _
    obtain ⟨v,hv,_⟩ := sim x w
    exact ⟨v,hv⟩
  intro x
  dsimp only
  rw [hl]
  constructor
  · rintro ⟨w,hw,hu⟩
    obtain ⟨v,hv,he⟩ := sim x w
    exact ⟨w,lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_succ_le (padBound x a))),v,hv,he.mpr ⟨hw,hu⟩⟩
  · rintro ⟨w,_,v,hv,hodd⟩
    obtain ⟨u,hu,he⟩ := sim x w
    rw [hv] at hu
    cases hu
    exact ⟨w,he.mp hodd⟩

theorem beyond (b : Machine) (T : ℕ → ℕ) (h : SuperPoly T) : ¬ InP b (diag b T) := by
  rintro ⟨k,c,hp⟩
  exact separate b T (fun x => x^k+c) (slice _ _ (h k c)) hp

end OMA.Aux_mo_224548

open OMA.Aux_mo_224548

theorem OMA.solution : type_of% @OMA.S_mo_224548.main := by
  refine ⟨⟨inv, OMA.Aux_mo_224548.mono⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨exponential,?_⟩, ?_,padding⟩
  · intro b T f ht hd
    exact ⟨diag b T,clocked b T ht,separate b T f hd⟩
  · intro b T ht hs
    exact ⟨diag b T,clocked b T ht,beyond b T hs⟩
  · intro b T ht hs hi
    exact ⟨diag b T,hi _ (clocked b T ht),beyond b T hs⟩
  · intro b hp T ht hs hi
    exact beyond b T hs (hp _ (hi _ (clocked b T ht)))
  · intro b T ht hs hi
    obtain ⟨k,hk⟩ := exponential b _ (hi _ (clocked b T ht))
    exact separate b T (fun x => 2^(x^k+k)) (slice _ _ (hs k)) hk
  · intro b f T hp ht hd hi
    exact separate b T f hd (hp _ (hi _ (clocked b T ht)))
