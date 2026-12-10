import OMAStatements.S_mo_57828
import Mathlib

open OMA.S_mo_57828
open scoped BigOperators

namespace OMA.P_mo_57828

lemma bitsBound (k : Nat) (v : Fin k → Bool) : encodeBits v < 2^k := by
  induction k with
  | zero => simp [encodeBits]
  | succ k ih =>
    have h := ih (fun i : Fin k => v i.succ)
    have hb : (v 0).toNat ≤ 1 := by cases v 0 <;> decide
    change (v 0).toNat + 2 * encodeBits (fun i : Fin k => v i.succ) < 2^(k+1)
    rw [pow_succ]; omega

lemma decEnc (k : Nat) (v : Fin k → Bool) : decodeBits (encodeBits v) = v := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    let u : Fin k → Bool := fun i => v i.succ
    have hb : (v 0).toNat ≤ 1 := by cases v 0 <;> decide
    change decodeBits ((v 0).toNat + 2 * encodeBits u) = v
    have hd : ((v 0).toNat + 2 * encodeBits u) / 2 = encodeBits u := by omega
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change decide (((v 0).toNat + 2 * encodeBits u) % 2 = 1) = v 0
      cases h : v 0 <;> simp [h] <;> omega
    · change decodeBits (k := k) (((v 0).toNat + 2 * encodeBits u) / 2) j = u j
      rw [hd, ih]

lemma encDec (k m : Nat) (h : m < 2^k) : encodeBits (decodeBits (k := k) m) = m := by
  induction k generalizing m with
  | zero => simp [encodeBits] at *; omega
  | succ k ih =>
    rw [pow_succ] at h
    have hd := ih (m/2) (by omega)
    change (decide (m % 2 = 1)).toNat + 2 * encodeBits (decodeBits (k := k) (m/2)) = m
    rw [hd]
    by_cases hm : m % 2 = 1 <;> simp [hm] <;> omega

lemma ttLeft (n : Nat) (f : TruthTable n) :
    encodeTruthTable f < 2^(2^n) ∧ decodeTruthTable (encodeTruthTable f) = f := by
  refine ⟨bitsBound _ _, ?_⟩
  funext x
  unfold decodeTruthTable encodeTruthTable
  rw [decEnc, decEnc]

lemma ttRight (n m : Nat) (h : m < 2^(2^n)) :
    encodeTruthTable (decodeTruthTable (n := n) m) = m := by
  unfold encodeTruthTable decodeTruthTable
  have he : (fun i : Fin (2^n) => decodeBits (k := 2^n) m ⟨encodeBits (decodeBits (k := n) i.val), by rw [encDec n _ i.isLt]; exact i.isLt⟩) = decodeBits m := by
    funext i
    congr 1
    exact Fin.ext (encDec n _ i.isLt)
  rw [he, encDec _ _ h]

abbrev GateCode (k : Nat) := Bool ⊕ (Fin k ⊕ ((Fin k × Fin k) ⊕ (Fin k × Fin k)))
def gateCode {k : Nat} : Gate k → GateCode k
  | .const b => .inl b
  | .not i => .inr (.inl i)
  | .and i j => .inr (.inr (.inl (i,j)))
  | .or i j => .inr (.inr (.inr (i,j)))

lemma gateInj (k : Nat) : Function.Injective (@gateCode k) := by
  intro a b h
  cases a <;> cases b <;> simp_all [gateCode, GateCode]

lemma prodBound (n s : Nat) : (∏ i : Fin s, gateBound (n+i.val)) = prodGateBounds n s := by
  induction s with
  | zero => simp [prodGateBounds]
  | succ s ih => rw [Fin.prod_univ_castSucc]; simpa [prodGateBounds] using congrArg (· * gateBound (n+s)) ih

lemma shannon (n s : Nat) (h : circuitBound n s < 2^(2^n)) :
    ∃ f : TruthTable n, ¬ HasCircuitSizeLE f s := by
  classical
  by_contra! hn
  let c (f : TruthTable n) : Circuit n s := Classical.choose (hn f)
  have hc (f : TruthTable n) : Computes (c f) f := Classical.choose_spec (hn f)
  let code (f : TruthTable n) : Fin (n+s) × ((i : Fin s) → GateCode (n+i.val)) :=
    ((c f).out, fun i => gateCode ((c f).gates i))
  have hi : Function.Injective code := by
    intro f g e
    have ho : (c f).out = (c g).out := congrArg Prod.fst e
    have hg : (c f).gates = (c g).gates := by
      funext i
      exact gateInj _ (congrFun (congrArg Prod.snd e) i)
    have he : c f = c g := by
      cases e₁ : c f; cases e₂ : c g
      simp_all
    funext x
    rw [← hc f x, ← hc g x, he]
  letI (k : Nat) : Fintype (GateCode k) := inferInstanceAs (Fintype (Bool ⊕ (Fin k ⊕ ((Fin k × Fin k) ⊕ (Fin k × Fin k)))))
  have hh := Fintype.card_le_of_injective code hi
  simp only [TruthTable, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod, Fintype.card_pi] at hh
  have hg (k : Nat) : Fintype.card (GateCode k) = gateBound k := by
    change Fintype.card (Bool ⊕ (Fin k ⊕ ((Fin k × Fin k) ⊕ (Fin k × Fin k)))) = _
    simp [gateBound]; omega
  simp only [hg, prodBound] at hh
  exact (not_le_of_gt h) hh

lemma maxSearch (o : Nat → Bool) (fuel lo hi : Nat)
    (mono : ∀ a b, a ≤ b → o b = true → o a = true)
    (hl : lo ≤ hi) (hf : hi < lo + 2^fuel) (ht : o lo = true) (he : o (hi+1) = false) :
    let m := binSearchMaxStep o fuel lo hi
    lo ≤ m ∧ m ≤ hi ∧ o m = true ∧ o (m+1) = false := by
  induction fuel generalizing lo hi with
  | zero => simp [binSearchMaxStep]; have : hi = lo := by simp at hf; omega
            subst hi; exact ⟨hl, ht, he⟩
  | succ fuel ih =>
    simp only [binSearchMaxStep]
    split
    · rename_i h; have : hi = lo := by omega
      subst hi; exact ⟨le_rfl, le_rfl, ht, he⟩
    · rename_i h
      rw [pow_succ] at hf
      let mid := (lo+hi+1)/2
      change (let m := if o mid then binSearchMaxStep o fuel mid hi else binSearchMaxStep o fuel lo (mid-1); lo ≤ m ∧ m ≤ hi ∧ o m = true ∧ o (m+1) = false)
      have hm : lo < mid ∧ mid ≤ hi := by dsimp [mid]; omega
      split
      · rename_i hmid
        obtain ⟨a,b,c,d⟩ := ih mid hi (by omega) (by dsimp [mid] at *; omega) hmid he
        exact ⟨by omega,b,c,d⟩
      · rename_i hmid
        have hn : o ((mid-1)+1) = false := by
          have : (mid-1)+1 = mid := by omega
          rw [this]; simpa using hmid
        obtain ⟨a,b,c,d⟩ := ih lo (mid-1) (by omega) (by dsimp [mid] at *; omega) ht hn
        exact ⟨a,by omega,c,d⟩

lemma minSearch (o : Nat → Bool) (fuel lo hi : Nat)
    (mono : ∀ a b, a ≤ b → o a = true → o b = true)
    (hl : lo ≤ hi) (hf : hi < lo + 2^fuel) (ht : o hi = true) (he : ∀ x, x < lo → o x = false) :
    let m := binSearchMinStep o fuel lo hi
    lo ≤ m ∧ m ≤ hi ∧ o m = true ∧ (∀ x, x < m → o x = false) := by
  induction fuel generalizing lo hi with
  | zero => have : hi = lo := by simp at hf; omega
            subst hi; exact ⟨le_rfl, le_rfl, ht, he⟩
  | succ fuel ih =>
    simp only [binSearchMinStep]
    split
    · rename_i h; have : hi = lo := by omega
      subst hi; exact ⟨le_rfl, le_rfl, ht, he⟩
    · rename_i h
      rw [pow_succ] at hf
      let mid := (lo+hi)/2
      change (let m := if o mid then binSearchMinStep o fuel lo mid else binSearchMinStep o fuel (mid+1) hi; lo ≤ m ∧ m ≤ hi ∧ o m = true ∧ (∀ x, x < m → o x = false))
      have hm : lo ≤ mid ∧ mid < hi := by dsimp [mid]; omega
      split
      · rename_i hmid
        obtain ⟨a,b,c,d⟩ := ih lo mid (by omega) (by dsimp [mid] at *; omega) hmid he
        exact ⟨a,by omega,c,d⟩
      · rename_i hmid
        have hn : ∀ x, x < mid+1 → o x = false := by
          intro x hx
          cases e : o x
          · rfl
          · have htrue := mono x mid (by omega) e
            rw [htrue] at hmid; contradiction
        obtain ⟨a,b,c,d⟩ := ih (mid+1) hi (by omega) (by dsimp [mid] at *; omega) ht hn
        exact ⟨by omega,b,c,d⟩

end OMA.P_mo_57828
open OMA.P_mo_57828

theorem OMA.solution : type_of% @OMA.S_mo_57828.main := by
  refine ⟨ttLeft, ttRight, shannon, maxSearch, minSearch, ?_, ?_⟩
  · intro n U fuel comp oh ol hu hf hh hl
    let s := binSearchMaxStep oh fuel 0 U
    let b := 2^(2^n)-1
    let i := binSearchMinStep (ol s) (2^n) 0 b
    have hp : 0 < 2^(2^n) := by positivity
    have hm := maxSearch oh fuel 0 U (by intro a b hab e; obtain ⟨g,hg⟩ := (hh b).mp e; exact (hh a).mpr ⟨g,by omega⟩) (by omega) (by omega) ((hh 0).mpr ⟨fun _ => false, Nat.zero_le _⟩) (by cases e : oh (U+1); rfl; obtain ⟨g,hg⟩ := (hh _).mp e; have := hu g; omega)
    change 0 ≤ s ∧ s ≤ U ∧ oh s = true ∧ oh (s+1) = false at hm
    obtain ⟨g,hg⟩ := (hh s).mp hm.2.2.1
    have hall (g : TruthTable n) : comp g ≤ s := by
      by_contra! hc
      have := (hh (s+1)).mpr ⟨g,by omega⟩
      simp_all
    have hi := minSearch (ol s) (2^n) 0 b (by intro a b hab e; obtain ⟨g,h1,h2⟩ := (hl s a).mp e; exact (hl s b).mpr ⟨g,by omega,h2⟩) (by omega) (by dsimp [b]; omega) ((hl s b).mpr ⟨g,by have := (ttLeft n g).1; dsimp [b]; omega,hg⟩) (by omega)
    change 0 ≤ i ∧ i ≤ b ∧ ol s i = true ∧ (∀ x, x < i → ol s x = false) at hi
    obtain ⟨w,hw,hws⟩ := (hl s i).mp hi.2.2.1
    have hmin (g : TruthTable n) (hg : comp g = s) : i ≤ encodeTruthTable g := by
      by_contra! h
      have := (hl s (encodeTruthTable g)).mpr ⟨g,le_rfl,by omega⟩
      rw [hi.2.2.2 _ h] at this; contradiction
    have he : encodeTruthTable w = i := by have := hmin w (by have := hall w; omega); omega
    have hd : decodeTruthTable i = w := by rw [← he, (ttLeft n w).2]
    change comp (decodeTruthTable i) = s ∧ _ ∧ _ ∧ _
    rw [hd]
    refine ⟨by have := hall w; omega, hall, ?_, ?_⟩
    · intro g hg; rw [he]; exact hmin g hg
    · intro t ht hb hc
      obtain ⟨g,hg⟩ := shannon n t hb
      exact hg ((ht g).mp (by have := hall g; have := (ht w).mpr hc; omega))
  · constructor
    · rintro ⟨c,hc⟩
      have h := hc (fun i => decide (i ≠ c.out))
      change (decide (c.out ≠ c.out)) = xor2 (fun i => decide (i ≠ c.out)) at h
      have ho : c.out = 0 ∨ c.out = 1 := by
        generalize c.out = j
        fin_cases j <;> simp
      rcases ho with ho | ho <;> rw [ho] at h <;> revert h <;> decide
    · intro x
      have hx : x = Fin.cons (x 0) (Fin.cons (x 1) Fin.elim0) := by funext i; fin_cases i <;> rfl
      rw [hx]
      cases x 0 <;> cases x 1 <;> decide
