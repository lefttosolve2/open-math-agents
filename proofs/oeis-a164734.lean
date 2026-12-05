import OMAStatements.S_oeis_a164734
import Mathlib

/-! Decimal Kaprekar two-cycles, OEIS A164734.
The three families are described by Mayne, Shapiro and Van Cott, who credit Stan
Dolan for classification. The generating functions are due to Chai Wah Wu and
Yukihiro Kimura. The proof checks numerical certificates for pairs of nested
digit layouts and counts unordered numerical cycles by their smaller members.
Sudharsan Rajendiran contributed the registered statement. Formalization by
bdolan02 with Codex (gpt-6.2-astra). Sources include OEIS A164734
(https://oeis.org/A164734) and https://arxiv.org/abs/2608.22564. -/
namespace KaprekarPacked
/-- Each token emits a literal or copies an earlier string of base-256 digits. -/
def expand : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | n+1, z, a =>
    let h := z &&& 255
    let rest := z >>> 8
    if h<128 then
      let bits := 8*(h+1)
      expand n (rest >>> bits) ((a <<< bits) + (rest &&& ((1 <<< bits)-1)))
    else
      let len := h-125
      let dist := rest &&& 65535
      let suffix := if len<dist then
          (a >>> (8*(dist-len))) &&& ((1 <<< (8*len))-1)
        else
          let span := (1 <<< (8*dist))-1
          let tail := len%dist
          (((a &&& span)*(((1 <<< (8*(len-tail)))-1)/span)) <<< (8*tail)) +
            ((a &&& span) >>> (8*(dist-tail)))
      expand n (rest >>> 16) ((a <<< (8*len))+suffix)

end KaprekarPacked

/-! Run-length words for the decimal Kaprekar map. Digits are little endian.
The second component of a run is its multiplicity. -/

namespace KaprekarRuns
open OMA.S_oeis_a164734

abbrev Runs := List (ℕ × ℕ)

def expand : Runs → List ℕ
  | [] => []
  | (d, n) :: r => List.replicate n d ++ expand r

theorem expand_append (a b : Runs) : expand (a ++ b) = expand a ++ expand b := by
  induction a with
  | nil => simp [expand]
  | cons v t ih => simp [expand, ih, List.append_assoc]

theorem expand_reverse (a : Runs) : expand a.reverse = (expand a).reverse := by
  induction a with
  | nil => rfl
  | cons v t ih => simp [List.reverse_cons, expand_append, expand, ih]

theorem mem_expand {d : ℕ} {a : Runs} (h : d ∈ expand a) :
    ∃ v ∈ a, v.1 = d := by
  induction a with
  | nil => simp [expand] at h
  | cons v t ih =>
    rcases List.mem_append.mp h with h | h
    · exact ⟨v, .head _, (List.mem_replicate.mp h).2.symm⟩
    · obtain ⟨w, hw, rfl⟩ := ih h
      exact ⟨w, .tail _ hw, rfl⟩

theorem sorted_expand (r : Runs) (h : r.Pairwise (fun a b => a.1 ≤ b.1)) :
    (expand r).Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [expand]
  | cons v t ih =>
    have ⟨hv, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨by simp, ih ht, ?_⟩
    intro a ha b hb
    obtain ⟨w, hw, he⟩ := mem_expand hb
    exact (List.mem_replicate.mp ha).2 ▸ he ▸ hv w hw

def value (r : Runs) : ℕ := Nat.ofDigits 10 (expand r)

def weight : Runs → ℤ
  | [] => 0
  | (d, n) :: r => (10:ℤ)^n * (weight r + d) - d

theorem nine_replicate (n d : ℕ) :
    9 * ((Nat.ofDigits (10 : ℕ) (List.replicate n d) : ℕ) : ℤ) = (10:ℤ)^n * d - d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, pow_succ]
    simp only [Nat.cast_ofNat]
    linear_combination 10 * ih

theorem weight_eq (r : Runs) : weight r = 9 * (value r : ℤ) := by
  induction r with
  | nil => rfl
  | cons v t ih =>
    rcases v with ⟨d,n⟩
    simp only [weight, value, expand, Nat.ofDigits_append, List.length_replicate, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ih ⊢
    rw [ih, mul_add 9, nine_replicate]
    ring

theorem difference {x : ℕ} {r w : Runs}
    (p : (Nat.digits 10 x).Perm (expand r))
    (hs : r.Pairwise (fun a b => a.1 ≤ b.1))
    (hw : weight r = weight r.reverse + weight w) : kap x = value w := by
  have h := sorted_expand r hs
  have ha := ((List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)).trans p).eq_of_pairwise'
    (List.pairwise_insertionSort _ _) h
  have hd := ((List.perm_insertionSort (· ≥ ·) (Nat.digits 10 x)).trans
    (p.trans (List.reverse_perm _).symm)).eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_reverse.mpr h : (expand r).reverse.Pairwise (· ≥ ·))
  rw [weight_eq, weight_eq, weight_eq] at hw
  unfold kap
  rw [ha, hd, ← expand_reverse]
  change value r - value r.reverse = value w
  omega

theorem digits_value {r : Runs} {last : ℕ}
    (hr : ∀ v ∈ r, v.1 < 10) (hl : 0 < last) (hb : last < 10) :
    Nat.digits 10 (value (r ++ [(last,1)])) = expand (r ++ [(last,1)]) := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_expand hd
    rcases List.mem_append.mp hv with h | h
    · exact hr _ h
    · simp only [List.mem_singleton] at h
      simpa [h] using hb
  · simp [expand_append, expand, hl.ne']

theorem count_expand (d : ℕ) (r : Runs) :
    (expand r).count d = (r.map fun v => if v.1 = d then v.2 else 0).sum := by
  induction r with
  | nil => simp [expand]
  | cons v r ih =>
    simp only [expand, List.count_append, List.count_replicate, beq_iff_eq, List.map_cons, List.sum_cons, ih]


end KaprekarRuns

/-! The column formula of Mayne, Shapiro and Van Cott, equation (1), for an
arbitrary number of decimal digits. A pair stores its low digit first. -/
namespace KaprekarColumns
open OMA.S_oeis_a164734

abbrev Pair := ℕ × ℕ
def gap (p : Pair) := p.2 - p.1
def comp (p : Pair) := 9 - gap p
def good (p : Pair) : Prop := p.1 < p.2 ∧ p.2 < 10
abbrev V := Nat.ofDigits (10 : ℕ)

def input (ps : List Pair) (m k : ℕ) :=
  ps.map Prod.fst ++ List.replicate k m ++ ps.reverse.map Prod.snd

def lowered : List ℕ → List ℕ
  | [] => []
  | x :: t => (x-1) :: t

def output (p : Pair) (ps : List Pair) (k : ℕ) :=
  ((10-gap p) :: ps.map comp) ++ List.replicate k 9 ++ lowered ((p::ps).reverse.map gap)

theorem gaps_below (ps : List Pair) (h : ∀ p ∈ ps, good p) :
    V (ps.map Prod.snd) = V (ps.map Prod.fst) + V (ps.map gap) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := (h _ (.head _)).1
    have ht := ih (fun v hv => h v (.tail _ hv))
    simp only [V, List.map_cons, Nat.ofDigits_cons, gap] at *
    omega

theorem borrowed_lower (ps : List Pair) (h : ∀ p ∈ ps, good p) :
    V (ps.map Prod.fst) + 10^ps.length = V (ps.map Prod.snd) + V (ps.map comp) + 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ⟨ha,hb⟩ := h _ (.head _)
    have ht := ih (fun v hv => h v (.tail _ hv))
    simp only [V, List.map_cons, List.length_cons, Nat.ofDigits_cons, pow_succ, comp, gap] at *
    omega

theorem lower_start (p : Pair) (ps : List Pair) (h : ∀ v ∈ p::ps, good v) :
    V ((p::ps).map Prod.fst) + 10^(p::ps).length =
      V ((p::ps).map Prod.snd) + V ((10-gap p)::ps.map comp) := by
  have hh := borrowed_lower (p::ps) h
  have ⟨ha,hb⟩ := h p (.head _)
  simp only [V, List.map_cons, Nat.ofDigits_cons, comp, gap] at *
  omega

theorem lowered_one (ds : List ℕ) (ne : ds ≠ []) (h : ∀ d ∈ ds, 0 < d) :
    V ds = V (lowered ds) + 1 := by
  cases ds with
  | nil => contradiction
  | cons d t =>
    have hp := h d (.head _)
    simp only [lowered, Nat.ofDigits_cons]
    omega

theorem nines (k : ℕ) : V (List.replicate k 9) + 1 = 10^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [V, List.replicate_succ, Nat.ofDigits_cons, pow_succ] at *; omega

theorem assemble (l r b mid e u v a c d : ℕ) (hl : l+b=r+a)
    (hh : u=v+d+1) (hn : c+1=e) :
    l + b*mid + b*e*u = r + b*mid + b*e*v + (a + b*c + b*e*d) := by
  nlinarith only [hl, congrArg (fun x : ℕ => b*e*x) hh, congrArg (fun x : ℕ => b*x) hn]

theorem digit_subtraction (p : Pair) (ps : List Pair) (m k : ℕ)
    (h : ∀ q ∈ p::ps, good q) :
    V (input (p::ps) m k) - V (input (p::ps) m k).reverse = V (output p ps k) := by
  let P := p::ps
  have hr : ∀ q ∈ P.reverse, good q := fun q hq => h q (List.mem_reverse.mp hq)
  have hl := lower_start p ps h
  have hh := gaps_below P.reverse hr
  have hd := lowered_one (P.reverse.map gap) (by simp [P]) (by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
    have hq := (hr q hq).1
    simp [gap]; omega)
  have hh' : V (P.reverse.map Prod.snd) =
      V (P.reverse.map Prod.fst) + V (lowered (P.reverse.map gap)) + 1 := by
    rw [hh,hd]; omega
  have eq := assemble _ _ _ (V (List.replicate k m)) _ _ _ _ _ _ hl hh' (nines k)
  have rev : (input P m k).reverse =
      P.map Prod.snd ++ List.replicate k m ++ P.reverse.map Prod.fst := by
    simp [input, List.map_reverse, List.append_assoc]
  change V (input P m k) - V (input P m k).reverse = _
  rw [rev]
  apply Nat.sub_eq_of_eq_add
  simp only [P, input, output, V, Nat.ofDigits_append, List.length_append, List.length_map,
    List.length_reverse, List.length_replicate, List.length_cons, pow_add] at eq ⊢
  ring_nf at eq ⊢
  omega

theorem kap_columns {x : ℕ} {p : Pair} {ps : List Pair} {m k : ℕ}
    (ha : (Nat.digits 10 x).insertionSort (· ≤ ·) = input (p::ps) m k)
    (hgood : ∀ q ∈ p::ps, good q) :
    kap x = V (output p ps k) := by
  have sorted := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
  have perm := List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [ha] at sorted perm
  have hd := ((List.perm_insertionSort (· ≥ ·) (Nat.digits 10 x)).trans
    (perm.symm.trans (List.reverse_perm _).symm)).eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_reverse.mpr sorted : (input (p::ps) m k).reverse.Pairwise (· ≥ ·))
  rw [kap, ha, hd]
  exact digit_subtraction _ _ _ _ hgood

/-- Peeling the two ends of a sorted decimal word finds positive pairs until
the middle is constant. This includes empty words and repdigits. -/
theorem sorted_decomposition (l : List ℕ) (hs : l.Pairwise (· ≤ ·))
    (hd : ∀ d ∈ l, d < 10) :
    ∃ ps m k, l = input ps m k ∧ ∀ q ∈ ps, good q := by
  induction l using List.bidirectionalRecOn with
  | H0 => exact ⟨[],0,0,rfl,by simp⟩
  | H1 a => exact ⟨[],a,1,rfl,by simp⟩
  | Hn a t b ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    obtain ⟨hst,_,hb⟩ := List.pairwise_append.mp ht
    have hab : a ≤ b := ha b (by simp)
    by_cases eq : a = b
    · subst b
      refine ⟨[], a, (a::(t++[a])).length, ?_, by simp⟩
      simp only [input, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil]
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, ?_⟩
      intro d h
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      rcases List.mem_append.mp h with ht | ht
      · exact le_antisymm (hb d ht a (by simp)) (ha d (List.mem_append_left _ ht))
      · simpa using ht
    · obtain ⟨ps,m,k,hh,hgood⟩ := ih hst (fun d h => hd d (by simp [h]))
      refine ⟨(a,b)::ps,m,k,?_,?_⟩
      · rw [hh]
        simp [input, List.reverse_cons, List.append_assoc]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨lt_of_le_of_ne hab eq, hd b (by simp)⟩
        · exact hgood q hq

theorem sorted_input (x : ℕ) :
    ∃ ps m k, (Nat.digits 10 x).insertionSort (· ≤ ·) = input ps m k ∧
      ∀ q ∈ ps, good q := by
  apply sorted_decomposition _ (List.pairwise_insertionSort _ _)
  intro d hd
  exact Nat.digits_lt_base (by decide) ((List.perm_insertionSort _ _).mem_iff.mp hd)

/-- A nontrivial orbit never begins at a repdigit. -/
theorem nontrivial_columns {x : ℕ} (hcycle : kap (kap x) = x) (hproper : x ≠ kap x) :
    ∃ p ps m k, (Nat.digits 10 x).insertionSort (· ≤ ·) = input (p::ps) m k ∧
      (∀ q ∈ p::ps, good q) ∧ kap x = V (output p ps k) := by
  obtain ⟨ps,m,k,h,g⟩ := sorted_input x
  cases ps with
  | nil =>
    have perm := List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)
    rw [h] at perm
    have hp : (Nat.digits 10 x).Perm (List.replicate k m) := by simpa [input] using perm.symm
    have hg := ((List.perm_insertionSort (· ≥ ·) (Nat.digits 10 x)).trans hp).eq_of_pairwise'
      (List.pairwise_insertionSort _ _) (by simp : (List.replicate k m).Pairwise (· ≥ ·))
    have hz : kap x = 0 := by simp [kap, h, input, hg]
    rw [hz] at hcycle
    have hzero : kap 0 = 0 := by decide
    rw [hzero] at hcycle
    exact False.elim (hproper (hcycle.symm.trans hz.symm))
  | cons p ps => exact ⟨p,ps,m,k,h,g,kap_columns h g⟩

theorem kap_length_le (x : ℕ) : (Nat.digits 10 (kap x)).length ≤ (Nat.digits 10 x).length := by
  apply (Nat.digits_length_le_iff (by decide) _).mpr
  let a := (Nat.digits 10 x).insertionSort (· ≤ ·)
  have perm : a.Perm (Nat.digits 10 x) := List.perm_insertionSort _ _
  have hb : ∀ d ∈ a, d < 10 := fun d hd => Nat.digits_lt_base (by decide) (perm.mem_iff.mp hd)
  have h := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hb
  rw [perm.length_eq] at h
  exact lt_of_le_of_lt (Nat.sub_le (V a) _) h

theorem cycle_length {x : ℕ} (h : kap (kap x) = x) :
    (Nat.digits 10 (kap x)).length = (Nat.digits 10 x).length := by
  have h' := kap_length_le (kap x)
  rw [h] at h'
  exact le_antisymm (kap_length_le _) h'

theorem lowered_length (ds : List ℕ) : (lowered ds).length = ds.length := by
  cases ds <;> rfl

theorem same_length (p : Pair) (ps : List Pair) (m k : ℕ) :
    (input (p::ps) m k).length = (output p ps k).length := by
  simp [input, output, lowered_length] <;> omega

theorem output_bounds (p : Pair) (ps : List Pair) (k : ℕ) (h : ∀ q ∈ p::ps, good q) :
    ∀ d ∈ output p ps k, d < 10 := by
  have hp := (h p (.head _)).1
  have hlist : ∀ d ∈ (p::ps).reverse.map gap, d < 10 := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
    have ⟨_,h₉⟩ := h q (List.mem_reverse.mp hq)
    unfold gap
    omega
  have hl : ∀ d ∈ lowered ((p::ps).reverse.map gap), d < 10 := by
    cases hh : (p::ps).reverse.map gap with
    | nil => simp [lowered]
    | cons e t =>
      rw [hh] at hlist
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (hlist e (.head _))
      · exact hlist d (.tail _ hd)
  intro d hd
  simp only [output, List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate] at hd
  rcases hd with ((rfl | ⟨q,_,rfl⟩) | ⟨_,rfl⟩) | hlast
  · unfold gap
    omega
  · unfold comp
    omega
  · decide
  · exact hl d hlast

/-- The decimal word from the column rule is the full, unpadded digit list
on every genuine numerical two-cycle. -/
theorem cycle_digits {x : ℕ} (hc : kap (kap x) = x) (hne : x ≠ kap x) :
    ∃ p ps m k, (Nat.digits 10 x).insertionSort (· ≤ ·) = input (p::ps) m k ∧
      (∀ q ∈ p::ps, good q) ∧ Nat.digits 10 (kap x) = output p ps k := by
  obtain ⟨p,ps,m,k,hi,hg,ho⟩ := nontrivial_columns hc hne
  refine ⟨p,ps,m,k,hi,hg,?_⟩
  apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) _ (fun _ h => Nat.digits_lt_base (by decide) h)
    (output_bounds p ps k hg)
  · rw [Nat.ofDigits_digits]
    exact ho
  · rw [cycle_length hc, ← List.length_insertionSort (· ≤ ·) (Nat.digits 10 x), hi, same_length]

end KaprekarColumns

/-! A pair of linear digit-count equations for every genuine two-cycle. The
borrow changes only the two endpoint digits. Counts refer to the canonical
decimal digits of both actual integers. -/
namespace KaprekarColumns
open OMA.S_oeis_a164734

def hit (a d : ℕ) : ℕ := if a=d then 1 else 0

theorem count_head (a d : ℕ) (t : List ℕ) : (a::t).count d = t.count d + hit a d := by
  by_cases h : a=d <;> simp [List.count_cons, hit, h]

theorem balance {x : ℕ} (hc : kap (kap x) = x) (hp : x ≠ kap x) :
    ∃ (p : Pair) (ps : List Pair) (m k inner : ℕ),
      (Nat.digits 10 x).insertionSort (· ≤ ·) = input (p::ps) m k ∧
      (∀ q ∈ p::ps, good q) ∧
      (p::ps).Pairwise (fun a b => a.1 ≤ b.1 ∧ b.2 ≤ a.2) ∧
      inner ∈ ((p::ps).map gap) ∧
      (∀ q ∈ p::ps, inner ≤ gap q ∧ gap q ≤ gap p) ∧
      (∀ d, (Nat.digits 10 x).count d =
        ((p::ps).map Prod.fst).count d + ((p::ps).map Prod.snd).count d + (if m=d then k else 0)) ∧
      (∀ d, (Nat.digits 10 (kap x)).count d + hit (comp p) d + hit inner d =
        ((p::ps).map gap).count d + ((p::ps).map comp).count d +
         (if 9=d then k else 0) + hit (10-gap p) d + hit (inner-1) d) := by
  obtain ⟨p,ps,m,k,hi,hg,ho⟩ := cycle_digits hc hp
  let P := p::ps
  have hs := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [hi] at hs
  have hs' : (P.map Prod.fst).Pairwise (· ≤ ·) ∧
      (P.reverse.map Prod.snd).Pairwise (· ≤ ·) :=
    ⟨(List.pairwise_append.mp (List.pairwise_append.mp hs).1).1,(List.pairwise_append.mp hs).2.1⟩
  have hL : P.Pairwise (fun a b => a.1 ≤ b.1) := List.pairwise_map.mp hs'.1
  have hR : P.Pairwise (fun a b => b.2 ≤ a.2) := List.pairwise_reverse.mp (List.pairwise_map.mp hs'.2)
  have pairwiseBoth {l : List Pair} (a : l.Pairwise (fun u v => u.1≤v.1))
      (b : l.Pairwise (fun u v => v.2≤u.2)) :
      l.Pairwise (fun u v => u.1≤v.1 ∧ v.2≤u.2) := by
    induction l with
    | nil => simp
    | cons u t ih =>
      obtain ⟨a,at'⟩ := List.pairwise_cons.mp a
      obtain ⟨b,bt'⟩ := List.pairwise_cons.mp b
      exact List.pairwise_cons.mpr ⟨fun v h => ⟨a v h,b v h⟩, ih at' bt'⟩
  have both := pairwiseBoth hL hR
  obtain ⟨r,t,hr⟩ := List.exists_cons_of_ne_nil (show P.reverse ≠ [] by simp [P])
  have rev : P = t.reverse ++ [r] := by simpa using congrArg List.reverse hr
  have mem : r ∈ P := List.mem_reverse.mp (hr ▸ List.mem_cons_self)
  have hip := List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [hi] at hip
  refine ⟨p,ps,m,k,gap r,hi,hg,both,List.mem_map.mpr ⟨r,mem,rfl⟩,?_,?_,?_⟩
  · intro q hq
    constructor
    · have e := both
      change q ∈ P at hq
      rw [rev] at e hq
      rcases List.mem_append.mp hq with hq | hq
      · have ⟨ha,hb⟩ := (List.pairwise_append.mp e).2.2 q hq r (by simp)
        unfold gap
        omega
      · simpa [List.mem_singleton.mp hq]
    · rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · have ⟨ha,hb⟩ := (List.pairwise_cons.mp both).1 q hq
        unfold gap
        omega
  · intro d
    rw [← hip.count_eq d]
    simp only [input, List.count_append, List.count_replicate, beq_iff_eq, List.map_reverse, List.count_reverse]
    omega
  · intro d
    have raw : (P.map gap).count d = (t.map gap).count d + hit (gap r) d := by
      rw [← List.count_reverse, ← List.map_reverse, hr]
      exact count_head _ _ _
    rw [ho]
    change (output p ps k).count d + hit (comp p) d + hit (gap r) d =
      (P.map gap).count d + ((p::ps).map comp).count d + _ + _ + _
    rw [raw]
    simp only [output]
    change (((10 - gap p)::ps.map comp) ++ List.replicate k 9 ++ lowered (P.reverse.map gap)).count d +
       hit (comp p) d + hit (gap r) d = _
    rw [hr]
    simp only [List.map_cons, lowered, List.count_append, List.count_replicate, beq_iff_eq, count_head]
    omega

/-- Equal differences in nested pairs determine the same pair of digits. -/
theorem equal_gap_same_pair {a b : Pair} (ha : good a) (hb : good b)
    (l : a.1 ≤ b.1) (r : b.2 ≤ a.2) (e : gap a = gap b) : a=b := by
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  unfold gap at e
  exact Prod.ext (by omega) (by omega)

end KaprekarColumns

/-! Fill missing digit differences by nested intervals, including gaps whose
multiplicities are zero. An interval widens by exactly one endpoint at each
step. This constructs the shape used by the finite layout search. -/
namespace KaprekarColumns
open OMA.S_oeis_a164734

def lowerAt : List Pair → ℕ → ℕ
  | [], _ => 0
  | p::ps, d => max (p.1 - (d - gap p)) (lowerAt ps d)

theorem lowerAt_step (ps : List Pair) (d : ℕ) :
    lowerAt ps (d+1) ≤ lowerAt ps d ∧ lowerAt ps d ≤ lowerAt ps (d+1)+1 := by
  induction ps with
  | nil => simp [lowerAt]
  | cons q ps ih => simp only [lowerAt]; omega

theorem lowerAt_step_choice (ps : List Pair) (d : ℕ) :
    lowerAt ps (d+1) = lowerAt ps d ∨ lowerAt ps (d+1)+1 = lowerAt ps d := by
  have := lowerAt_step ps d
  omega

theorem lowerAt_le {ps : List Pair} (d b : ℕ)
    (h : ∀ q ∈ ps, q.1-(d-gap q) ≤ b) : lowerAt ps d ≤ b := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih => exact max_le (h p (.head _)) (ih (fun q hq => h q (.tail _ hq)))

theorem member_le_lowerAt {q : Pair} {ps : List Pair} (hq : q∈ps) (d : ℕ) :
    q.1-(d-gap q) ≤ lowerAt ps d := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_max_left _ _
    · exact le_trans (ih hq) (le_max_right _ _)

def within (a b : Pair) := b.1 ≤ a.1 ∧ a.2 ≤ b.2

theorem comparable {ps : List Pair}
    (h : ps.Pairwise (fun a b => a.1 ≤ b.1 ∧ b.2 ≤ a.2)) {p q : Pair}
    (hp : p∈ps) (hq : q∈ps) : within p q ∨ within q p := by
  induction ps with
  | nil => contradiction
  | cons r ps ih =>
    obtain ⟨hr,ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with hpr | hpt
    · rcases List.mem_cons.mp hq with hqr | hqt
      · rw [hpr,hqr]
        exact Or.inl ⟨le_rfl,le_rfl⟩
      · rw [hpr]
        exact Or.inr (hr _ hqt)
    · rcases List.mem_cons.mp hq with hqr | hqt
      · rw [hqr]
        exact Or.inl (hr _ hpt)
      · exact ih ht hpt hqt

theorem lowerAt_exact {ps : List Pair}
    (h : ps.Pairwise (fun a b => a.1 ≤ b.1 ∧ b.2 ≤ a.2)) (g : ∀ q∈ps, good q)
    {p : Pair} (hp : p∈ps) : lowerAt ps (gap p) = p.1 := by
  apply le_antisymm
  · apply lowerAt_le
    intro q hq
    obtain ⟨hl,_⟩ := g p hp
    obtain ⟨hl',_⟩ := g q hq
    rcases comparable h hp hq with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> unfold gap <;> omega
  · simpa using member_le_lowerAt hp (gap p)

/-- Every proper numerical two-cycle admits an interval layout whose
occupied widths agree with the actual pairs and whose intermediate widths
are obtainable by one left or one right endpoint move. -/
theorem cycle_layout {x : ℕ} (hc : kap (kap x) = x) (hp : x ≠ kap x) :
    ∃ (p : Pair) (ps : List Pair) (m k inner : ℕ) (L : ℕ → ℕ),
      1 ≤ inner ∧ inner ≤ gap p ∧ gap p ≤ 9 ∧
      (∀ d, L (d+1) = L d ∨ L (d+1)+1 = L d) ∧
      (∀ q∈p::ps, inner ≤ gap q ∧ gap q ≤ gap p ∧ q=(L (gap q),L (gap q)+gap q)) ∧
      (∀ d, (Nat.digits 10 x).count d =
        ((p::ps).map Prod.fst).count d + ((p::ps).map Prod.snd).count d + (if m=d then k else 0)) ∧
      (∀ d, (Nat.digits 10 (kap x)).count d + hit (comp p) d + hit inner d =
        ((p::ps).map gap).count d + ((p::ps).map comp).count d + (if 9=d then k else 0) +
        hit (10-gap p) d + hit (inner-1) d) := by
  obtain ⟨p,ps,m,k,i,_,g,sorted,hi,bounds,hx,hy⟩ := balance hc hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  have ⟨hlr,_⟩ := g r hr
  have ⟨hlp,hbp⟩ := g p (.head _)
  refine ⟨p,ps,m,k,gap r,lowerAt (p::ps),by unfold gap;omega,(bounds r hr).2,
    by unfold gap;omega,lowerAt_step_choice _,?_,hx,hy⟩
  intro q hq
  have h := lowerAt_exact sorted g hq
  have hq' := (g q hq).1
  refine ⟨(bounds _ hq).1,(bounds _ hq).2,Prod.ext h.symm ?_⟩
  change q.2 = lowerAt (p::ps) (gap q) + gap q
  rw [h]
  unfold gap
  omega

end KaprekarColumns

namespace KaprekarColumns
open OMA.S_oeis_a164734

def frequency (ps : List Pair) (d : Fin 10) := (ps.map gap).count d.val

theorem weighted_sum (ps : List Pair) (hg : ∀ q∈ps, gap q < 10) (f : ℕ → ℕ) :
    ∑ d : Fin 10, frequency ps d * f d = (ps.map (fun q => f (gap q))).sum := by
  induction ps with
  | nil => simp [frequency]
  | cons q ps ih =>
    let j : Fin 10 := ⟨gap q,hg q (.head _)⟩
    have he (d : Fin 10) : frequency (q::ps) d * f d =
        frequency ps d * f d + if d=j then f d else 0 := by
      unfold frequency
      simp only [List.map_cons,count_head]
      by_cases h : d=j
      · subst d; simp [j,hit,add_mul]
      · have hne : gap q ≠ d.val := fun e => h (Fin.ext e.symm)
        simp [h,hne,hit]
    simp_rw [he]
    rw [Finset.sum_add_distrib, ih (fun p h => hg p (.tail _ h))]
    simp [j,add_comm]

theorem count_weights {ps : List Pair} (hg : ∀ q∈ps, gap q < 10)
    (f : Pair → ℕ) (g : ℕ → ℕ) (agree : ∀ q∈ps, f q = g (gap q)) (d : ℕ) :
    (ps.map f).count d = ∑ j : Fin 10, frequency ps j * hit (g j) d := by
  rw [weighted_sum ps hg (fun i => hit (g i) d)]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,count_head]
    rw [ih (fun q h => hg q (.tail _ h)) (fun q h => agree q (.tail _ h)), agree p (.head _), add_comm]

/-- Necessary finite-dimensional linear equations for one arrow of every
genuine decimal two-cycle. The free multiplicities are ordinary naturals.
A second application gives the simultaneous equations with the roles swapped. -/
theorem cycle_weights {x : ℕ} (hc : kap (kap x) = x) (hne : x ≠ kap x) :
    ∃ (L : ℕ → ℕ) (w : Fin 10 → ℕ) (i M : Fin 10) (m k : ℕ),
      1 ≤ i.val ∧ i.val ≤ M.val ∧ 0 < w i ∧ 0 < w M ∧ L M + M.val < 10 ∧
      (∀ d, L (d+1) = L d ∨ L (d+1)+1 = L d) ∧
      (∀ d, 0 < w d → i.val ≤ d.val ∧ d.val ≤ M.val) ∧
      (0 < k → L i ≤ m ∧ m ≤ L i+i.val) ∧
      (∀ d, (Nat.digits 10 x).count d =
        (∑ j : Fin 10, w j * hit (L j) d) + (∑ j : Fin 10, w j * hit (L j+j.val) d) +
         (if m=d then k else 0)) ∧
      (∀ d, (Nat.digits 10 (kap x)).count d + hit (9-M.val) d + hit i.val d =
        (∑ j : Fin 10, w j * hit j.val d) + (∑ j : Fin 10, w j * hit (9-j.val) d) +
         (if 9=d then k else 0) + hit (10-M.val) d + hit (i.val-1) d) := by
  obtain ⟨p,ps,m,k,inner,sortEq,goodPairs,ord,hm,extremes,hx,hy⟩ := balance hc hne
  let P := p::ps
  let L := lowerAt P
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have hgap : ∀ q∈P, gap q < 10 := by
    intro q h
    have hq := (goodPairs q h).2
    unfold gap; omega
  let i : Fin 10 := ⟨gap r,hgap r hr⟩
  let M : Fin 10 := ⟨gap p,hgap p (.head _)⟩
  have pc {q : Pair} (hq : q∈P) : L (gap q) = q.1 := lowerAt_exact ord goodPairs hq
  have ph {q : Pair} (hq : q∈P) : L (gap q)+gap q = q.2 := by
    rw [pc hq]
    have g := (goodPairs q hq).1
    unfold gap; omega
  have pos {q : Pair} (hq : q∈P) : 0 < frequency P ⟨gap q,hgap q hq⟩ :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have gr := (goodPairs r hr).1
  refine ⟨L, frequency P,i,M,m,k,by change 1 ≤ gap r;unfold gap;omega,(extremes r hr).2,
    pos hr,pos (.head _),?_,lowerAt_step_choice P,?_,?_,?_,?_⟩
  · change L (gap p)+gap p < 10
    rw [ph (.head _)]
    exact (goodPairs p (.head _)).2
  · intro d hd
    obtain ⟨q,hq,he⟩ := List.mem_map.mp (List.count_pos_iff.mp hd)
    change gap r ≤ d.val ∧ d.val ≤ gap p
    rw [← he]
    exact extremes q hq
  · intro hk
    change L (gap r) ≤ m ∧ m ≤ L (gap r)+gap r
    rw [ph hr,pc hr]
    have sorted := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
    rw [sortEq] at sorted
    have hmem : m ∈ List.replicate k m := List.mem_replicate.mpr ⟨by omega,rfl⟩
    have lo : r.1 ∈ P.map Prod.fst := List.mem_map.mpr ⟨r,hr,rfl⟩
    have hi : r.2 ∈ P.reverse.map Prod.snd := List.mem_map.mpr ⟨r,List.mem_reverse.mpr hr,rfl⟩
    exact ⟨(List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2 _ lo _ hmem,
      (List.pairwise_append.mp sorted).2.2 _ (List.mem_append_right _ hmem) _ hi⟩
  · intro d
    rw [hx]
    change (P.map Prod.fst).count d + (P.map Prod.snd).count d + _ = _
    rw [count_weights hgap Prod.fst L (fun q h => (pc h).symm),
      count_weights hgap Prod.snd (fun n => L n+n) (fun q h => (ph h).symm)]
  · intro d
    change (Nat.digits 10 (kap x)).count d + hit (comp p) d + hit (gap r) d = _
    rw [hy]
    rw [count_weights hgap gap id (fun _ _ => rfl),
      count_weights hgap comp (fun n => 9-n) (fun _ _ => rfl)]
    rfl

end KaprekarColumns

namespace KaprekarColumns

structure Layout where
  lower : ℕ
  outerWidth : ℕ
  innerWidth : ℕ
  moves : List Bool
  center : ℕ
  deriving DecidableEq, Repr

def allPaths : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (allPaths n).flatMap fun t => [false::t,true::t]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem path_mem {p : List Bool} {n : ℕ} (hp : p.length=n) : p∈allPaths n := by
  subst n
  induction p with
  | nil => simp [allPaths]
  | cons b t ih =>
    apply List.mem_flatMap.mpr
    exact ⟨t,ih,by cases b <;> simp⟩

def path (L : ℕ → ℕ) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => decide (L (i+n) = L (i+n+1)+1) :: path L i n

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem path_length (L : ℕ → ℕ) (i n : ℕ) : (path L i n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [path,ih]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem path_end (L : ℕ → ℕ) (h : ∀ d, L (d+1)=L d ∨ L (d+1)+1=L d)
    (i n : ℕ) : L (i+n) + (path L i n).count true = L i := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    change L (i+n+1) + (decide (L (i+n) = L (i+n+1)+1) :: path L i n).count true = L i
    rcases h (i+n) with eq | eq
    · have hn : ¬ L (i+n) = L (i+n+1)+1 := by omega
      rw [decide_eq_false hn, List.count_cons_of_ne (by decide : false ≠ true), eq,ih]
    · rw [decide_eq_true eq.symm, List.count_cons_self]
      omega

def catalogue : List Layout :=
  (List.range 9).flatMap fun lo =>
  (List.range (9-lo)).flatMap fun outerPred =>
  (List.range (outerPred+1)).flatMap fun innerPred =>
  (allPaths ((outerPred+1)-(innerPred+1))).flatMap fun moves =>
  (List.range (innerPred+2)).map fun offset =>
    ⟨lo,outerPred+1,innerPred+1,moves,lo+moves.count true+offset⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem catalogue_size : catalogue.length = 5778 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem in_catalogue (L : ℕ → ℕ) (step : ∀ d, L (d+1)=L d ∨ L (d+1)+1=L d)
    (i M c : ℕ) (hi : 1 ≤ i) (hm : i ≤ M) (hdec : L M+M < 10)
    (hlo : L i ≤ c) (hhi : c ≤ L i+i) :
    ⟨L M,M,i,path L i (M-i),c⟩ ∈ catalogue := by
  have ends := path_end L step i (M-i)
  rw [show i+(M-i)=M by omega] at ends
  unfold catalogue
  apply List.mem_flatMap.mpr
  refine ⟨L M, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨M-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨i-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨path L i (M-i),path_mem (by rw [path_length];omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨c-L i,List.mem_range.mpr (by omega),?_⟩
  congr 1 <;> omega

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
/-- The catalogue used by the finite search covers all genuine decimal
two-cycles, with a harmless center choice when no central digits occur. -/
theorem cycle_catalogue {x : ℕ} (hc : OMA.S_oeis_a164734.kap (OMA.S_oeis_a164734.kap x) = x)
    (hne : x ≠ OMA.S_oeis_a164734.kap x) :
    ∃ (l : Layout) (L : ℕ → ℕ) (w : Fin 10 → ℕ) (i M : Fin 10) (k : ℕ),
      l∈catalogue ∧ l.lower=L M ∧ l.innerWidth=i.val ∧ l.outerWidth=M.val ∧
      l.moves=path L i (M.val-i.val) ∧
      (∀ d, L (d+1) = L d ∨ L (d+1)+1 = L d) ∧
      0 < w i ∧ 0 < w M ∧ (∀ j, 0 < w j → i.val ≤ j.val ∧ j.val ≤ M.val) ∧
      (∀ d, (Nat.digits 10 x).count d =
        (∑ j : Fin 10, w j * hit (L j) d) + (∑ j : Fin 10, w j * hit (L j+j.val) d) +
         (if l.center=d then k else 0)) ∧
      (∀ d, (Nat.digits 10 (OMA.S_oeis_a164734.kap x)).count d + hit (9-M.val) d + hit i.val d =
        (∑ j : Fin 10, w j * hit j.val d) + (∑ j : Fin 10, w j * hit (9-j.val) d) +
         (if 9=d then k else 0) + hit (10-M.val) d + hit (i.val-1) d) := by
  obtain ⟨L,w,i,M,m,k,hi,hm,wi,wM,hdec,step,occupied,center,hx,hy⟩ := cycle_weights hc hne
  let c := if k=0 then L i else m
  have hcenter : L i ≤ c ∧ c ≤ L i+i.val := by
    by_cases h : k=0
    · simp [c,h]
    · simpa [c,h] using center (by omega)
  let l : Layout := ⟨L M,M,i,path L i (M.val-i.val),c⟩
  refine ⟨l,L,w,i,M,k,in_catalogue L step _ _ c hi hm hdec hcenter.1 hcenter.2,
    rfl,rfl,rfl,rfl,step,wi,wM,occupied,?_,hy⟩
  intro d
  rw [hx]
  change _ = _ + (if c=d then k else 0)
  by_cases h : k=0 <;> simp [c,h]

end KaprekarColumns

namespace KaprekarColumns
open OMA.S_oeis_a164734

theorem path_join (L : ℕ → ℕ) (i a b : ℕ) :
    path L i (a+b) = path L (i+a) b ++ path L i a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (decide (L (i+(a+b)) = L (i+(a+b)+1)+1) :: path L i (a+b)) =
      (decide (L ((i+a)+b) = L ((i+a)+b+1)+1) :: (path L (i+a) b ++ path L i a))
    rw [ih,Nat.add_assoc i a b]

def Layout.leftAt (l : Layout) (j : ℕ) :=
  l.lower + (l.moves.take (l.outerWidth-j)).count true

theorem leftAt_exact (L : ℕ → ℕ) (step : ∀ d, L (d+1)=L d ∨ L (d+1)+1=L d)
    {i j M : ℕ} (hij : i≤j) (hjm : j≤M) (c : ℕ) :
    (Layout.mk (L M) M i (path L i (M-i)) c).leftAt j = L j := by
  unfold Layout.leftAt
  change L M + ((path L i (M-i)).take (M-j)).count true = L j
  rw [show M-i = (j-i)+(M-j) by omega,path_join, show i+(j-i)=j by omega,
      List.take_left' (path_length L j (M-j))]
  simpa only [show j+(M-j)=M by omega] using path_end L step j (M-j)

abbrev Counts := Fin 10 → ℕ

structure LinearHist where
  base : Counts
  col : Fin 10 → Counts

def LinearHist.value (h : LinearHist) (u : Counts) (d : Fin 10) :=
  h.base d + ∑ j : Fin 10, u j * h.col j d

def Layout.inputColumn (l : Layout) (j d : Fin 10) : ℕ :=
  if j=0 then hit l.center d else hit (l.leftAt j) d + hit (l.leftAt j + j.val) d

def outputColumn (j d : Fin 10) : ℕ :=
  if j=0 then hit 9 d else hit j.val d + hit (9-j.val) d

def Layout.input (l : Layout) : LinearHist :=
  ⟨fun d => hit (l.leftAt l.outerWidth) d + hit (l.leftAt l.outerWidth+l.outerWidth) d +
    (if l.innerWidth=l.outerWidth then 0 else hit (l.leftAt l.innerWidth) d + hit (l.leftAt l.innerWidth+l.innerWidth) d),
   l.inputColumn⟩

def Layout.output (l : Layout) : LinearHist :=
  ⟨fun d => hit (10-l.outerWidth) d + hit (l.innerWidth-1) d +
    (if l.innerWidth=l.outerWidth then 0 else hit l.outerWidth d + hit (9-l.innerWidth) d),
   outputColumn⟩

def Layout.enabled (l : Layout) (j : Fin 10) : Prop :=
  j=0 ∨ (l.innerWidth ≤ j.val ∧ j.val ≤ l.outerWidth)

def observed (x : ℕ) : Counts := fun d => (Nat.digits 10 x).count d.val

def Layout.models (l : Layout) (x y : ℕ) (u : Counts) : Prop :=
  (∀ j, 0 < u j → l.enabled j) ∧ (∀ d, observed x d = l.input.value u d) ∧
    (∀ d, observed y d = l.output.value u d)

/-- Redistribute the guaranteed outer and inner pair into the constant part
of a histogram. A single occupied width contributes only one guaranteed pair. -/
theorem split_widths (w : Counts) (i M : Fin 10) (hi : 0<w i) (hM : 0<w M)
    (f : Fin 10 → ℕ) :
    (∑ j, w j*f j) =
      (∑ j, (w j - (if j=M ∨ j=i then 1 else 0))*f j) +
      f M + (if i=M then 0 else f i) := by
  classical
  have extra (j : Fin 10) (hj : 0<w j) : w j*f j=(w j-1)*f j+f j := by
    calc w j*f j = (w j-1+1)*f j := by congr 1; omega
         _ = _ := by simp [Nat.add_mul]
  have split (j : Fin 10) : w j*f j =
      (w j-(if j=M ∨ j=i then 1 else 0))*f j +
        (if j=M then f j else 0) + (if j=i ∧ i≠M then f j else 0) := by
    by_cases hm : j=M
    · subst j
      simpa [show ¬ (M=i ∧ i≠M) by tauto] using extra M hM
    · by_cases h : j=i
      · subst j
        simpa [hm] using extra i hi
      · simp [h,hm]
  simp_rw [split,Finset.sum_add_distrib]
  by_cases h : i=M <;> simp [h]

theorem center_sum (u : Counts) (hu : u 0=0) (k : ℕ) (f : Fin 10 → ℕ) (v : ℕ) :
    (∑ j : Fin 10, (if j=0 then k else u j)*(if j=0 then v else f j)) =
      (∑ j : Fin 10, u j*f j) + k*v := by
  have eq (j : Fin 10) : (if j=0 then k else u j)*(if j=0 then v else f j) =
      u j*f j + (if j=0 then k*v else 0) := by
    by_cases h : j=0 <;> simp [h,hu]
  simp_rw [eq,Finset.sum_add_distrib]
  simp

theorem mul_hit (z m d : ℕ) : z*hit m d = (if m=d then z else 0) := by
  by_cases h : m=d <;> simp [hit,h]

theorem cycle_models {x : ℕ} (hc : kap (kap x)=x) (hp : x ≠ kap x) :
    ∃ l ∈ catalogue, ∃ u, l.models x (kap x) u := by
  obtain ⟨L,w,i,M,m,k,hi,hiM,wi,wM,dec,step,occ,ctr,hx,hy⟩ := cycle_weights hc hp
  let c := if k=0 then L i else m
  let l : Layout := ⟨L M,M.val,i.val,path L i (M.val-i.val),c⟩
  have center : L i ≤ c ∧ c ≤ L i+i.val := by
    by_cases h : k=0
    · simp [c,h]
    · simpa [c,h] using ctr (by omega)
  have lef {j : Fin 10} (hj : i.val ≤ j.val ∧ j.val ≤ M.val) : l.leftAt j = L j :=
    leftAt_exact L step hj.1 hj.2 c
  let rem : Counts := fun j => w j - if j=M ∨ j=i then 1 else 0
  let u : Counts := fun j => if j=0 then k else rem j
  have z : w 0=0 := by by_contra h; have hh := (occ 0 (by omega)).1; change i.val ≤ 0 at hh; omega
  have rz : rem 0=0 := by simp [rem,z]
  refine ⟨l,in_catalogue L step _ _ _ hi hiM dec center.1 center.2,u,?_,?_,?_⟩
  · intro j h
    by_cases hj : j=0
    · exact Or.inl hj
    · have pos : 0 < w j := by simp [u,rem,hj] at h; omega
      exact Or.inr (occ j pos)
  · intro d
    let f (j : Fin 10) := hit (l.leftAt j) d + hit (l.leftAt j+j.val) d
    have same (j : Fin 10) : w j*(hit (L j) d + hit (L j+j.val) d) = w j*f j := by
      by_cases h : 0<w j
      · simp [f,lef (occ j h)]
      · simp [show w j=0 by omega]
    have sumEq := split_widths w i M wi wM f
    have cc : (if m=d.val then k else 0) = k*hit c d := by
      rw [mul_hit]; by_cases h : k=0 <;> simp [c,h]
    change (Nat.digits 10 x).count d.val = l.input.base d + _
    rw [hx,← Finset.sum_add_distrib]
    simp_rw [← Nat.mul_add,same]
    rw [sumEq,cc]
    change _ = l.input.base d + ∑ j : Fin 10, (if j=0 then k else rem j)*(if j=0 then hit c d else f j)
    rw [center_sum rem rz]
    have fi : (i=M) ↔ i.val=M.val := Fin.ext_iff
    simp only [Layout.input,l,← fi]
    dsimp [f,l,rem]
    split <;> omega
  · intro d
    let f (j : Fin 10) := hit j.val d + hit (9-j.val) d
    have sumEq := split_widths w i M wi wM f
    have eq := hy d.val
    rw [← Finset.sum_add_distrib] at eq
    simp_rw [← Nat.mul_add] at eq
    change _ = (∑ j, w j*f j) + _ + _ + _ at eq
    rw [sumEq,← mul_hit] at eq
    change _ = l.output.base d + ∑ j : Fin 10, (if j=0 then k else rem j)*(if j=0 then hit 9 d else f j)
    rw [center_sum rem rz]
    change (Nat.digits 10 (kap x)).count d.val = _
    have fi : (i=M) ↔ i.val=M.val := Fin.ext_iff
    simp only [Layout.output,l,← fi]
    by_cases he : i=M
    · subst M; simp only [if_true,add_zero] at *
      dsimp [f,rem] at *; omega
    · simp only [he,if_false] at *
      dsimp [f,rem] at *; omega

end KaprekarColumns

namespace KaprekarColumns
abbrev Prices := Fin 10 → ℤ
def score (p : Prices) (h : Counts) : ℤ := ∑ d, p d * (h d : ℤ)

theorem score_value (p : Prices) (h : LinearHist) (u : Counts) :
    score p (h.value u) = score p h.base + ∑ j, (u j : ℤ)*score p (h.col j) := by
  simp only [score,LinearHist.value,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  ring

def baseScore (a : Layout) (p q : Prices) := score p a.input.base - score q a.output.base
def colScore (a : Layout) (p q : Prices) (j : Fin 10) := score p (a.input.col j) - score q (a.output.col j)

theorem score_identity {a : Layout} {x y : ℕ} {u : Counts} (h : a.models x y u) (p q : Prices) :
    score p (observed x) - score q (observed y) =
      baseScore a p q + ∑ j, (u j : ℤ)*colScore a p q j := by
  rw [funext h.2.1,funext h.2.2,score_value,score_value]
  simp only [baseScore,colScore,mul_sub,Finset.sum_sub_distrib]
  ring

def favorable (a : Layout) (p q : Prices) := ∀ j, a.enabled j → 0≤colScore a p q j

theorem score_bound {a : Layout} {x y : ℕ} {u : Counts} (h : a.models x y u)
    {p q : Prices} (hp : favorable a p q) :
    baseScore a p q ≤ score p (observed x) - score q (observed y) := by
  rw [score_identity h]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro j _
  by_cases pos : 0<u j
  · exact mul_nonneg (by positivity) (hp j (h.1 j pos))
  · simp [show u j=0 by omega]

/-- A single digit potential rules out the entire product of two compatible
sets of layouts, with no upper bound on either side's multiplicities. -/
theorem separated {a b : Layout} {x y : ℕ} {u w : Counts} (ha : a.models x y u)
    (hb : b.models y x w) (p q : Prices) (pa : favorable a p q) (pb : favorable b q p)
    (pos : 0<baseScore a p q+baseScore b q p) : False := by
  have := score_bound ha pa
  have := score_bound hb pb
  omega

theorem score_mod {a : Layout} {x y : ℕ} {u : Counts} (h : a.models x y u)
    (p q : Prices) (g : ℤ) (hd : ∀ j, a.enabled j → g ∣ colScore a p q j) :
    g ∣ score p (observed x) - score q (observed y) - baseScore a p q := by
  rw [score_identity h,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j _
  by_cases pos : 0<u j
  · exact dvd_mul_of_dvd_right (hd j (h.1 j pos)) _
  · simp [show u j=0 by omega]

theorem separated_modulo {a b : Layout} {x y : ℕ} {u w : Counts}
    (ha : a.models x y u) (hb : b.models y x w) (p q : Prices) (g : ℤ)
    (pa : ∀ j, a.enabled j → g ∣ colScore a p q j) (pb : ∀ j, b.enabled j → g ∣ colScore b q p j)
    (bad : ¬ g ∣ baseScore a p q+baseScore b q p) : False := by
  apply bad
  have hh := dvd_add (score_mod ha p q g pa) (score_mod hb q p g pb)
  have he : (score p (observed x)-score q (observed y)-baseScore a p q)+
      (score q (observed y)-score p (observed x)-baseScore b q p) = -(baseScore a p q+baseScore b q p) := by ring
  rwa [he,dvd_neg] at hh

end KaprekarColumns

namespace KaprekarColumns

def atDigit (p : Prices) (d : ℕ) : ℤ := if h : d<10 then p ⟨d,h⟩ else 0

@[simp] theorem score_hit (p : Prices) (k : ℕ) : score p (fun d => hit k d)= atDigit p k := by
  by_cases hk : k<10
  · let j : Fin 10 := ⟨k,hk⟩
    have eq (d : Fin 10) : hit k d = if d=j then 1 else 0 := by
      by_cases h : d=j
      · subst d; simp [hit,j]
      · simp [hit,h,show k ≠ d.val by intro he; exact h (Fin.ext he.symm)]
    simp [score,eq,atDigit,hk,j,mul_ite]
  · have vanish (d : Fin 10) : hit k d = 0 :=
      if_neg (by intro he; exact hk (he ▸ d.isLt))
    simp [score,vanish,atDigit,hk]

@[simp] theorem score_add (p : Prices) (f g : Counts) :
    score p (fun d=> f d+g d) = score p f + score p g := by
  simp [score,Nat.cast_add,mul_add,Finset.sum_add_distrib]

@[simp] theorem score_zero (p : Prices) : score p (fun _=>0)=0 := by simp [score]

def rawBase (a : Layout) (p q : Prices) : ℤ :=
  atDigit p a.lower + atDigit p (a.lower+a.outerWidth) -
    (atDigit q (10-a.outerWidth) + atDigit q (a.innerWidth-1)) +
      (if a.innerWidth=a.outerWidth then 0 else
        atDigit p (a.leftAt a.innerWidth) + atDigit p (a.leftAt a.innerWidth+a.innerWidth) -
          (atDigit q a.outerWidth + atDigit q (9-a.innerWidth)))

theorem base_formula (a : Layout) (p q : Prices) : baseScore a p q = rawBase a p q := by
  have ao : a.leftAt a.outerWidth=a.lower := by simp [Layout.leftAt]
  by_cases h : a.innerWidth=a.outerWidth
  · simp only [baseScore,Layout.input,Layout.output,if_pos h,rawBase,ao,score_add,score_hit,add_zero]
  · simp only [baseScore,Layout.input,Layout.output,if_neg h,rawBase,ao,score_add,score_hit]
    ring

def rawColumn (a : Layout) (p q : Prices) (j : Fin 10) : ℤ :=
  if j=0 then atDigit p a.center - atDigit q 9 else
    atDigit p (a.leftAt j) + atDigit p (a.leftAt j+j.val) - (atDigit q j.val + atDigit q (9-j.val))

theorem col_formula (a : Layout) (p q : Prices) (j : Fin 10) :
    colScore a p q j = rawColumn a p q j := by
  change score p (fun d => if j=0 then hit a.center d else hit (a.leftAt j) d + hit (a.leftAt j+j.val) d) -
    score q (fun d => if j=0 then hit 9 d else hit j.val d + hit (9-j.val) d) = _
  by_cases h : j=0 <;> simp only [rawColumn,h,if_true,if_false,score_add,score_hit]

/-- The finite check performed on each side of a price certificate.
The base and all ten columns are computed directly from the nested endpoints. -/
def priceSide (a : Layout) (p q : Prices) (g : ℕ) : Bool :=
  (List.finRange 10).all fun j => decide (j ≠ 0 ∧ (j.val<a.innerWidth ∨ a.outerWidth<j.val)) ||
    (if g=0 then decide (0≤rawColumn a p q j) else decide ((g : ℤ) ∣ rawColumn a p q j))

theorem side_sound {a : Layout} {p q : Prices} {g : ℕ} (h : priceSide a p q g=true)
    {j} (hj : a.enabled j) :
    (if g=0 then 0≤colScore a p q j else (g : ℤ) ∣ colScore a p q j) := by
  have r := List.all_eq_true.mp h j (List.mem_finRange j)
  have no : ¬(j≠0 ∧ (j.val<a.innerWidth ∨ a.outerWidth<j.val)) := by
    rcases hj with hj | ⟨ha,hb⟩
    · simp [hj]
    · omega
  rw [col_formula]
  by_cases hg : g=0 <;> simpa [no,hg] using r

def priceExcludes (a b : Layout) (p q : Prices) (g : ℕ) : Bool :=
  priceSide a p q g && priceSide b q p g &&
    (if g=0 then decide (0<rawBase a p q+rawBase b q p)
     else decide (¬ (g : ℤ) ∣ rawBase a p q+rawBase b q p))

theorem price_excludes_sound {a b : Layout} {p q : Prices} {g : ℕ} {x y : ℕ} {u v : Counts}
    (h : priceExcludes a b p q g=true) (ha : a.models x y u) (hb : b.models y x v) : False := by
  simp only [priceExcludes,Bool.and_eq_true] at h
  obtain ⟨⟨aok,bok⟩,sign⟩ := h
  by_cases hz : g=0
  · apply separated ha hb p q
    · intro j hj; simpa [hz] using side_sound aok hj
    · intro j hj; simpa [hz] using side_sound bok hj
    · simpa [hz,base_formula] using sign
  · apply separated_modulo ha hb p q (g : ℤ)
    · intro j hj; simpa [hz] using side_sound aok hj
    · intro j hj; simpa [hz] using side_sound bok hj
    · simpa [hz,base_formula] using sign

end KaprekarColumns

namespace KaprekarAtoms
open KaprekarColumns

structure Base where
  lo : ℕ
  outer : ℕ
  inner : ℕ
  bottom : ℕ
  deriving DecidableEq, Inhabited, Repr

abbrev Tag := ℕ × ℕ

def baseOf (a : Layout) : Base := ⟨a.lower,a.outerWidth,a.innerWidth,a.leftAt a.innerWidth⟩
def tagOf (a : Layout) (j : Fin 10) : Tag :=
  if j=0 then (a.center,a.center) else (a.leftAt j,a.leftAt j+j.val)

def baseCost (a : Base) (p q : Prices) : ℤ :=
  atDigit p a.lo + atDigit p (a.lo+a.outer) - (atDigit q (10-a.outer)+atDigit q (a.inner-1)) +
  (if a.inner=a.outer then 0 else atDigit p a.bottom+atDigit p (a.bottom+a.inner) -
    (atDigit q a.outer + atDigit q (9-a.inner)))

def tagCost (t : Tag) (p q : Prices) : ℤ :=
  if t.1=t.2 then atDigit p t.1-atDigit q 9 else
    atDigit p t.1+atDigit p t.2-(atDigit q (t.2-t.1)+atDigit q (9-(t.2-t.1)))

def baseDigit (a : Base) (d : Fin 10) : ℕ :=
  hit a.lo d+hit (a.lo+a.outer) d +
    (if a.inner=a.outer then 0 else hit a.bottom d + hit (a.bottom+a.inner) d)

def tagDigit (t : Tag) (d : Fin 10) : ℕ :=
  if t.1=t.2 then hit t.1 d else hit t.1 d+hit t.2 d

theorem base_cost (a : Layout) (p q : Prices) : baseScore a p q = baseCost (baseOf a) p q :=
  base_formula a p q

theorem tag_cost (a : Layout) (p q : Prices) (j : Fin 10) :
    colScore a p q j = tagCost (tagOf a j) p q := by
  rw [col_formula]
  by_cases h : j=0
  · simp [rawColumn,tagOf,tagCost,h]
  · have ne : a.leftAt j ≠ a.leftAt j + j.val := by
      have : j.val ≠ 0 := fun e => h (Fin.ext e)
      omega
    simp [rawColumn,tagOf,tagCost,h,ne]

theorem base_digit (a : Layout) (d : Fin 10) : a.input.base d = baseDigit (baseOf a) d := by
  by_cases h : a.innerWidth=a.outerWidth <;> simp [Layout.input,baseDigit,baseOf,Layout.leftAt,h]

theorem tag_digit (a : Layout) (j d : Fin 10) : a.input.col j d = tagDigit (tagOf a j) d := by
  by_cases h : j=0
  · simp [Layout.input,Layout.inputColumn,tagDigit,tagOf,h]
  · have ne : a.leftAt j ≠ a.leftAt j + j.val := by
      have : j.val ≠ 0 := fun e => h (Fin.ext e)
      omega
    simp [Layout.input,Layout.inputColumn,tagDigit,tagOf,h,ne]

def active (a : Layout) (j : Fin 10) : Bool :=
  decide (j=0 ∨ (a.innerWidth≤j.val ∧ j.val≤a.outerWidth))

theorem active_iff (a : Layout) (j : Fin 10) : active a j=true ↔ a.enabled j := by
  simp [active,Layout.enabled]

end KaprekarAtoms

namespace KaprekarPlanes
open KaprekarColumns KaprekarAtoms

structure Atlas where
  bases : Array (Base × ℕ)
  tags : Array (Tag × ℕ)

def baseRank (c : Base) := c.lo + (c.bottom+1)*c.bottom/2 +
  (c.bottom+c.inner+1)*(c.bottom+c.inner)*(c.bottom+c.inner-1)/6 +
  (c.lo+c.outer+2)*(c.lo+c.outer+1)*(c.lo+c.outer)*(c.lo+c.outer-1)/24
def tagRank (t : Tag) := t.1+(t.2+1)*t.2/2

def found {α : Type} [DecidableEq α] (data : Array (α × ℕ)) (k i : ℕ) (t : α) :=
  (data[k]?).any (fun v => decide (v.1=t) && v.2.testBit i)

theorem found_sound {α : Type} [DecidableEq α] {data : Array (α × ℕ)} {k i} {t : α}
    (h : found data k i t=true) : ∃ m, (t,m)∈data ∧ m.testBit i=true := by
  unfold found at h
  cases e : data[k]? with
  | none => simp [e] at h
  | some v =>
    obtain ⟨b,m⟩ := v
    simp [e] at h
    obtain ⟨rfl,hm⟩ := h
    exact ⟨m,Array.mem_of_getElem? e,hm⟩

def checked (s : Atlas) (a : Layout) (i : ℕ) :=
  found s.bases (baseRank (baseOf a)) i (baseOf a) &&
    (List.finRange 10).all fun j => !active a j || found s.tags (tagRank (tagOf a j)) i (tagOf a j)

def sideCheck {α} (tab : Array (α × ℕ)) (mask : ℕ) (p : α → Bool) :=
  tab.all fun v => decide (mask &&& v.2 = 0) || p v.1

theorem side_sound {α} {tab : Array (α × ℕ)} {mask i : ℕ} {p : α → Bool} {t : α}
    (ok : sideCheck tab mask p=true) (occ : ∃ m, (t,m)∈tab ∧ m.testBit i=true)
    (hi : mask.testBit i=true) : p t=true := by
  obtain ⟨m,hm,hbit⟩ := occ
  have h := Array.all_eq_true_iff_forall_mem.mp ok (t,m) hm
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with hh | yes
  · have := congrArg (fun n : ℕ => n.testBit i) hh
    simp [Nat.testBit_and,hbit,hi] at this
  · exact yes

def colOK (g : ℕ) (p q : Prices) (t : Tag) : Bool :=
  if g=0 then decide (0≤tagCost t p q) else decide ((g : ℤ) ∣ tagCost t p q)

def baseOK (left : Bool) (g : ℕ) (p q : Prices) (level : ℤ) (c : Base) : Bool :=
  if left then
    if g=0 then decide (level≤baseCost c p q) else decide ((g : ℤ) ∣ baseCost c p q-level)
  else
    if g=0 then decide (0<baseCost c p q+level) else decide (¬(g : ℤ) ∣ baseCost c p q+level)

structure Rect where
  modulus : ℕ
  p : Prices
  q : Prices
  level : ℤ
  left : ℕ
  right : ℕ
  deriving Inhabited

def side (s : Atlas) (mask : ℕ) (left : Bool) (g : ℕ) (p q : Prices) (level : ℤ) :=
  sideCheck s.bases mask (baseOK left g p q level) && sideCheck s.tags mask (colOK g p q)
def valid (s : Atlas) (r : Rect) := side s r.left true r.modulus r.p r.q r.level &&
  side s r.right false r.modulus r.q r.p r.level

theorem side_result {s : Atlas} {a : Layout} {i mask : ℕ} {left : Bool} {g} {p q} {level}
    (h : checked s a i=true) (ok : side s mask left g p q level=true) (hi : mask.testBit i=true) :
    baseOK left g p q level (baseOf a)=true ∧ ∀ j, a.enabled j → colOK g p q (tagOf a j)=true := by
  simp only [side,Bool.and_eq_true] at ok
  simp only [checked,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨side_sound ok.1 (found_sound h.1) hi,fun j hj => ?_⟩
  have cj := h.2 j (List.mem_finRange j)
  simp [(active_iff a j).2 hj] at cj
  exact side_sound ok.2 (found_sound cj) hi

theorem impossible {s : Atlas} {r : Rect} {i j : ℕ} {a b : Layout} {x y : ℕ} {u v : Counts}
    (ac : checked s a i=true) (bc : checked s b j=true) (good : valid s r=true)
    (left : r.left.testBit i=true) (right : r.right.testBit j=true)
    (ha : a.models x y u) (hb : b.models y x v) : False := by
  simp only [valid,Bool.and_eq_true] at good
  obtain ⟨ba,ca⟩ := side_result ac good.1 left
  obtain ⟨bb,cb⟩ := side_result bc good.2 right
  by_cases h : r.modulus=0
  · apply separated ha hb r.p r.q
    · intro k hk; rw [tag_cost]; simpa [colOK,h] using ca k hk
    · intro k hk; rw [tag_cost]; simpa [colOK,h] using cb k hk
    · simp [baseOK,h] at ba bb
      rw [base_cost,base_cost]; omega
  · apply separated_modulo ha hb r.p r.q r.modulus
    · intro k hk; rw [tag_cost]; simpa [colOK,h] using ca k hk
    · intro k hk; rw [tag_cost]; simpa [colOK,h] using cb k hk
    · simp [baseOK,h] at ba bb
      rw [base_cost,base_cost]
      intro bad
      apply bb
      have eq : (baseCost (baseOf a) r.p r.q + baseCost (baseOf b) r.q r.p) -
          (baseCost (baseOf a) r.p r.q - r.level) = baseCost (baseOf b) r.q r.p + r.level := by ring
      simpa only [eq] using dvd_sub bad ba

end KaprekarPlanes

namespace KaprekarPlanes

/-- Visit each table cell once during kernel reduction. -/
def streamCheck {α} (tab : Array (α × ℕ)) (mask : ℕ) (p : α → Bool) :=
  tab.toList.all fun v => decide (mask &&& v.2 = 0) || p v.1

theorem checked_of_stream {α} {tab : Array (α × ℕ)} {mask : ℕ} {p : α → Bool}
    (h : streamCheck tab mask p=true) : sideCheck tab mask p=true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro x hx
  exact List.all_eq_true.mp h x (Array.mem_toList_iff.mpr hx)

def streamSide (s : Atlas) (m : ℕ) (l : Bool) (g : ℕ) (p q : KaprekarColumns.Prices) (v : ℤ) :=
  streamCheck s.bases m (baseOK l g p q v) && streamCheck s.tags m (colOK g p q)

def streamValid (s : Atlas) (r : Rect) :=
  streamSide s r.left true r.modulus r.p r.q r.level &&
  streamSide s r.right false r.modulus r.q r.p r.level

theorem valid_of_stream {s : Atlas} {r : Rect} (h : streamValid s r=true) : valid s r=true := by
  simp only [streamValid,streamSide,Bool.and_eq_true] at h
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨checked_of_stream h.1.1,checked_of_stream h.1.2⟩,
    Bool.and_eq_true_iff.mpr ⟨checked_of_stream h.2.1,checked_of_stream h.2.2⟩⟩

end KaprekarPlanes

namespace KaprekarColumns
open OMA.S_oeis_a164734

structure Block where
  lo : ℕ
  M : ℕ
  i : ℕ
  deriving DecidableEq, Repr

def Layout.block (l : Layout) : Block := ⟨l.lower,l.outerWidth,l.innerWidth⟩

def Block.inside (b : Block) (d : ℕ) : Bool := decide (b.lo≤d ∧ d≤b.lo+b.M)
def Block.mayEmit (b : Block) (d : ℕ) : Bool :=
  decide (d=9 ∨ d=10-b.M ∨ d=b.i-1 ∨ (b.i≤d ∧ d≤b.M) ∨ (9-b.M≤d ∧ d≤9-b.i))

/-- Check the mandatory output digits of b against the input interval of a,
and the two mandatory outer input digits of a against possible outputs of b. -/
def Block.edge (a b : Block) : Bool :=
  b.mayEmit a.lo && b.mayEmit (a.lo+a.M) && a.inside (10-b.M) && a.inside (b.i-1) &&
    (b.i==b.M || (a.inside b.M && a.inside (9-b.i)))

def blocks : List (Block × ℕ) :=
  (List.range 9).flatMap fun lo => (List.range (9-lo)).flatMap fun m =>
  (List.range (m+1)).map fun i => (⟨lo,m+1,i+1⟩,2^(m-i)*(i+2))

def survivingOrdered : ℕ := (blocks.map (fun (a,k) =>
  k * (blocks.map fun (b,j) => if a.edge b && b.edge a then j else 0).sum)).sum

def survivingDiagonal : ℕ := (blocks.map fun (a,k) => if a.edge a then k else 0).sum


set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem blocks_match_catalogue :
    catalogue.map Layout.block = blocks.flatMap (fun (b,k) => List.replicate k b) := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem block_tallies : blocks.length=165 ∧ survivingOrdered=3907602 ∧ survivingDiagonal=2532 ∧
    5778*5779/2 - (survivingOrdered+survivingDiagonal)/2 = 14740464 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
/-- All geometric bounds used by the block sieve depend only on the catalogue entry. -/
theorem catalogue_geometry : ∀ l ∈ catalogue,
    0<l.innerWidth ∧ l.innerWidth≤l.outerWidth ∧ l.lower+l.outerWidth<10 ∧
    l.lower≤l.center ∧ l.center≤l.lower+l.outerWidth := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem boundsAt (l : Layout) {j : ℕ} (hj : j≤l.outerWidth) :
    l.lower ≤ l.leftAt j ∧ l.leftAt j+j≤l.lower+l.outerWidth := by
  have h : (l.moves.take (l.outerWidth-j)).count true ≤ l.outerWidth-j := by
    apply List.count_le_length.trans
    simp [List.length_take]
  unfold Layout.leftAt
  omega

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem hit_zero {a d : ℕ} (h : a≠d) : hit a d=0 := if_neg h

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem input_inside {l : Layout} (hl : l∈catalogue) {x y} {u : Counts}
    (mod : l.models x y u) {d : Fin 10} (hd : 0<observed x d) : l.block.inside d=true := by
  apply decide_eq_true
  change l.lower≤d.val ∧ d.val≤l.lower+l.outerWidth
  by_contra hn
  have vanish {j : ℕ} (hj : j≤l.outerWidth) : hit (l.leftAt j) d=0 ∧ hit (l.leftAt j+j) d=0 := by
    obtain ⟨ha,hb⟩ := boundsAt l hj
    exact ⟨hit_zero (by intro h; apply hn; omega),hit_zero (by intro h; apply hn; omega)⟩
  obtain ⟨_,hi,_,c₁,c₂⟩ := catalogue_geometry l hl
  have hc : hit l.center d=0 := hit_zero (by intro he; apply hn; omega)
  have ho := vanish (j:=l.outerWidth) le_rfl
  have hm := vanish hi
  have base : l.input.base d=0 := by simp [Layout.input,ho.1,ho.2,hm.1,hm.2]
  have zero : ∑ j, u j*l.input.col j d=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : 0<u j
    · rcases mod.1 j h with rfl | ⟨_,hj⟩
      · simp [Layout.input,Layout.inputColumn,hc]
      · have hv := vanish hj
        simp [Layout.input,Layout.inputColumn,hc,hv.1,hv.2]
    · simp [show u j=0 by omega]
  rw [mod.2.1,LinearHist.value,base,zero] at hd
  omega

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem output_possible {l : Layout} (hl : l∈catalogue) {x y} {u : Counts}
    (mod : l.models x y u) {d : Fin 10} (hd : 0<observed y d) : l.block.mayEmit d=true := by
  apply decide_eq_true
  change d.val=9 ∨ d.val=10-l.outerWidth ∨ d.val=l.innerWidth-1 ∨
    (l.innerWidth≤d.val ∧ d.val≤l.outerWidth) ∨ (9-l.outerWidth≤d.val ∧ d.val≤9-l.innerWidth)
  by_contra hn
  obtain ⟨hi,him,hm,_,_⟩ := catalogue_geometry l hl
  have h₁ : hit 9 d=0 := hit_zero (by omega)
  have h₂ : hit (10-l.outerWidth) d=0 := hit_zero (by omega)
  have h₃ : hit (l.innerWidth-1) d=0 := hit_zero (by omega)
  have h₄ : hit l.outerWidth d=0 := hit_zero (by omega)
  have h₅ : hit (9-l.innerWidth) d=0 := hit_zero (by omega)
  have base : l.output.base d=0 := by simp [Layout.output,h₂,h₃,h₄,h₅]
  have zero : ∑ j, u j*l.output.col j d=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : 0<u j
    · rcases mod.1 j h with rfl | ⟨ha,hb⟩
      · simp [Layout.output,outputColumn,h₁]
      · have j₁ : hit j.val d=0 := hit_zero (by omega)
        have j₂ : hit (9-j.val) d=0 := hit_zero (by omega)
        simp [Layout.output,outputColumn,h₁,j₁,j₂]
    · simp [show u j=0 by omega]
  rw [mod.2.2,LinearHist.value,base,zero] at hd
  omega

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem block_edge_sound {a b : Layout} (ha : a∈catalogue) (hb : b∈catalogue)
    {x y : ℕ} {u v : Counts} (ax : a.models x y u) (by' : b.models y x v) :
    a.block.edge b.block=true := by
  obtain ⟨ai,aiM,aM,_,_⟩ := catalogue_geometry a ha
  obtain ⟨bi,biM,bM,_,_⟩ := catalogue_geometry b hb
  have ao : a.leftAt a.outerWidth=a.lower := by simp [Layout.leftAt]
  have inp (d : Fin 10) (h : d.val=a.lower ∨ d.val=a.lower+a.outerWidth) : 0<observed x d := by
    rw [ax.2.1,LinearHist.value]
    have hbase : 0<a.input.base d := by
      rcases h with h|h <;> simp [Layout.input,ao,hit,←h] <;> omega
    omega
  have out (d : Fin 10) (h : d.val=10-b.outerWidth ∨ d.val=b.innerWidth-1 ∨
      (b.innerWidth≠b.outerWidth ∧ (d.val=b.outerWidth ∨ d.val=9-b.innerWidth))) : 0<observed x d := by
    rw [by'.2.2,LinearHist.value]
    have hbase : 0<b.output.base d := by
      rcases h with h|h|⟨he,h|h⟩
      · simp [Layout.output,hit,←h]
      · simp [Layout.output,hit,←h]
      · simp only [Layout.output,if_neg he]
        simp [hit,←h]
      · simp only [Layout.output,if_neg he]
        simp [hit,←h]
    omega
  have ea := output_possible hb by' (inp ⟨a.lower,by omega⟩ (Or.inl rfl))
  have eb := output_possible hb by' (inp ⟨a.lower+a.outerWidth,aM⟩ (Or.inr rfl))
  have ec := input_inside ha ax (out ⟨10-b.outerWidth,by omega⟩ (Or.inl rfl))
  have ed := input_inside ha ax (out ⟨b.innerWidth-1,by omega⟩ (Or.inr (Or.inl rfl)))
  simp only [Block.edge,Bool.and_eq_true]
  refine ⟨⟨⟨⟨ea,eb⟩,ec⟩,ed⟩,?_⟩
  by_cases he : b.innerWidth=b.outerWidth
  · simp [Layout.block,he]
  · have ee := input_inside ha ax (out ⟨b.outerWidth,by omega⟩ (Or.inr (Or.inr ⟨he,Or.inl rfl⟩)))
    have ef := input_inside ha ax (out ⟨9-b.innerWidth,by omega⟩ (Or.inr (Or.inr ⟨he,Or.inr rfl⟩)))
    simpa [Layout.block,he] using And.intro ee ef

end KaprekarColumns

namespace KaprekarCompact
open KaprekarPacked
open KaprekarPlanes KaprekarColumns KaprekarAtoms
def baseListZ0 : List (Base × ℕ) := [(⟨0,1,1,0⟩,0x3),(⟨0,2,1,0⟩,0xc),(⟨0,2,2,0⟩,0x1c0),(⟨0,2,1,1⟩,0x30),(⟨1,1,1,1⟩,(0x3 <<< 2994)),(⟨0,3,1,0⟩,0x600),(⟨0,3,2,0⟩,0xe0000),(⟨0,3,1,1⟩,0x7800),(⟨1,2,1,1⟩,(0x3 <<< 2996)),(⟨0,3,3,0⟩,0x7800000),(⟨0,3,2,1⟩,0x700000),(⟨1,2,2,1⟩,(0x7 <<< 3000)),(⟨0,3,1,2⟩,0x18000),(⟨1,2,1,2⟩,(0x3 <<< 2998)),(⟨2,1,1,2⟩,(0x3 <<< 4464)),(⟨0,4,1,0⟩,0x18000000)]
def baseListZ1 : List (Base × ℕ) := [(⟨0,4,2,0⟩,(0x7 <<< 43)),(⟨0,4,1,1⟩,0x19e0000000),(⟨1,3,1,1⟩,(0x3 <<< 3003)),(⟨0,4,3,0⟩,(0xf <<< 55)),(⟨0,4,2,1⟩,(0x3f <<< 46)),(⟨1,3,2,1⟩,(0x7 <<< 3011)),(⟨0,4,1,2⟩,0x1e600000000),(⟨1,3,1,2⟩,(0xf <<< 3005)),(⟨2,2,1,2⟩,(0x3 <<< 4466)),(⟨0,4,4,0⟩,(0x1f <<< 63)),(⟨0,4,3,1⟩,(0xf <<< 59)),(⟨1,3,3,1⟩,(0xf <<< 3017)),(⟨0,4,2,2⟩,(0x7 <<< 52)),(⟨1,3,2,2⟩,(0x7 <<< 3014)),(⟨2,2,2,2⟩,(0x7 <<< 4470)),(⟨0,4,1,3⟩,(0x3 <<< 41))]
def baseListZ2 : List (Base × ℕ) := [(⟨1,3,1,3⟩,(0x3 <<< 3009)),(⟨2,2,1,3⟩,(0x3 <<< 4468)),(⟨3,1,1,3⟩,(0x3 <<< 5177)),(⟨0,5,1,0⟩,(0x3 <<< 68)),(⟨0,5,2,0⟩,(0x7 <<< 100)),(⟨0,5,1,1⟩,(0xc0cf <<< 70)),(⟨1,4,1,1⟩,(0x3 <<< 3021)),(⟨0,5,3,0⟩,(0xf <<< 124)),(⟨0,5,2,1⟩,(0xe3f <<< 103)),(⟨1,4,2,1⟩,(0x7 <<< 3037)),(⟨0,5,1,2⟩,(0xcf0f3 <<< 74)),(⟨1,4,1,2⟩,(0xcf <<< 3023)),(⟨2,3,1,2⟩,(0x3 <<< 4473)),(⟨0,5,4,0⟩,(0x1f <<< 140)),(⟨0,5,3,1⟩,(0xff <<< 128)),(⟨1,4,3,1⟩,(0xf <<< 3049))]
def baseListZ3 : List (Base × ℕ) := [(⟨0,5,2,2⟩,(0xfc7 <<< 109)),(⟨1,4,2,2⟩,(0x3f <<< 3040)),(⟨2,3,2,2⟩,(0x7 <<< 4481)),(⟨0,5,1,3⟩,(0xf303 <<< 82)),(⟨1,4,1,3⟩,(0xf3 <<< 3027)),(⟨2,3,1,3⟩,(0xf <<< 4475)),(⟨3,2,1,3⟩,(0x3 <<< 5179)),(⟨0,5,5,0⟩,(0x3f <<< 150)),(⟨0,5,4,1⟩,(0x1f <<< 145)),(⟨1,4,4,1⟩,(0x1f <<< 3057)),(⟨0,5,3,2⟩,(0xf <<< 136)),(⟨1,4,3,2⟩,(0xf <<< 3053)),(⟨2,3,3,2⟩,(0xf <<< 4487)),(⟨0,5,2,3⟩,(0x7 <<< 121)),(⟨1,4,2,3⟩,(0x7 <<< 3046)),(⟨2,3,2,3⟩,(0x7 <<< 4484))]
def baseListZ4 : List (Base × ℕ) := [(⟨3,2,2,3⟩,(0x7 <<< 5183)),(⟨0,5,1,4⟩,(0x3 <<< 98)),(⟨1,4,1,4⟩,(0x3 <<< 3035)),(⟨2,3,1,4⟩,(0x3 <<< 4479)),(⟨3,2,1,4⟩,(0x3 <<< 5181)),(⟨4,1,1,4⟩,(0x3 <<< 5516)),(⟨0,6,1,0⟩,(0x3 <<< 156)),(⟨0,6,2,0⟩,(0x7 <<< 220)),(⟨0,6,1,1⟩,(0xc000c0cf <<< 158)),(⟨1,5,1,1⟩,(0x3 <<< 3062)),(⟨0,6,3,0⟩,(0xf <<< 268)),(⟨0,6,2,1⟩,(0xe00e3f <<< 223)),(⟨1,5,2,1⟩,(0x7 <<< 3094)),(⟨0,6,1,2⟩,(0xc0cf00cf0f3 <<< 162)),(⟨1,5,1,2⟩,(0xc0cf <<< 3064)),(⟨2,4,1,2⟩,(0x3 <<< 4491))]
def baseListZ5 : List (Base × ℕ) := [(⟨0,6,4,0⟩,(0x1f <<< 300)),(⟨0,6,3,1⟩,(0xf0ff <<< 272)),(⟨1,5,3,1⟩,(0xf <<< 3118)),(⟨0,6,2,2⟩,(0x38fc0fc7 <<< 229)),(⟨1,5,2,2⟩,(0xe3f <<< 3097)),(⟨2,4,2,2⟩,(0x7 <<< 4507)),(⟨0,6,1,3⟩,(0xcf0f300f303 <<< 170)),(⟨1,5,1,3⟩,(0xcf0f3 <<< 3068)),(⟨2,4,1,3⟩,(0xcf <<< 4493)),(⟨3,3,1,3⟩,(0x3 <<< 5186)),(⟨0,6,5,0⟩,(0x3f <<< 320)),(⟨0,6,4,1⟩,(0x3ff <<< 305)),(⟨1,5,4,1⟩,(0x1f <<< 3134)),(⟨0,6,3,2⟩,(0xff0f <<< 280)),(⟨1,5,3,2⟩,(0xff <<< 3122)),(⟨2,4,3,2⟩,(0xf <<< 4519))]
def baseListZ6 : List (Base × ℕ) := [(⟨0,6,2,3⟩,(0xfc7007 <<< 241)),(⟨1,5,2,3⟩,(0xfc7 <<< 3103)),(⟨2,4,2,3⟩,(0x3f <<< 4510)),(⟨3,3,2,3⟩,(0x7 <<< 5194)),(⟨0,6,1,4⟩,(0xf3030003 <<< 186)),(⟨1,5,1,4⟩,(0xf303 <<< 3076)),(⟨2,4,1,4⟩,(0xf3 <<< 4497)),(⟨3,3,1,4⟩,(0xf <<< 5188)),(⟨4,2,1,4⟩,(0x3 <<< 5518)),(⟨0,6,6,0⟩,(0x7f <<< 332)),(⟨0,6,5,1⟩,(0x3f <<< 326)),(⟨1,5,5,1⟩,(0x3f <<< 3144)),(⟨0,6,4,2⟩,(0x1f <<< 315)),(⟨1,5,4,2⟩,(0x1f <<< 3139)),(⟨2,4,4,2⟩,(0x1f <<< 4527)),(⟨0,6,3,3⟩,(0xf <<< 296))]
def baseListZ7 : List (Base × ℕ) := [(⟨1,5,3,3⟩,(0xf <<< 3130)),(⟨2,4,3,3⟩,(0xf <<< 4523)),(⟨3,3,3,3⟩,(0xf <<< 5200)),(⟨0,6,2,4⟩,(0x7 <<< 265)),(⟨1,5,2,4⟩,(0x7 <<< 3115)),(⟨2,4,2,4⟩,(0x7 <<< 4516)),(⟨3,3,2,4⟩,(0x7 <<< 5197)),(⟨4,2,2,4⟩,(0x7 <<< 5522)),(⟨0,6,1,5⟩,(0x3 <<< 218)),(⟨1,5,1,5⟩,(0x3 <<< 3092)),(⟨2,4,1,5⟩,(0x3 <<< 4505)),(⟨3,3,1,5⟩,(0x3 <<< 5192)),(⟨4,2,1,5⟩,(0x3 <<< 5520)),(⟨5,1,1,5⟩,(0x3 <<< 5672)),(⟨0,7,1,0⟩,(0x3 <<< 339)),(⟨0,7,2,0⟩,(0x7 <<< 467))]
def baseListZ8 : List (Base × ℕ) := [(⟨0,7,1,1⟩,(0xc0000000c000c0cf <<< 341)),(⟨1,6,1,1⟩,(0x3 <<< 3150)),(⟨0,7,3,0⟩,(0xf <<< 563)),(⟨0,7,2,1⟩,(0xe00000e00e3f <<< 470)),(⟨1,6,2,1⟩,(0x7 <<< 3214)),(⟨0,7,1,2⟩,(0xc000c0cf0000c0cf00cf0f3 <<< 345)),(⟨1,6,1,2⟩,(0xc000c0cf <<< 3152)),(⟨2,5,1,2⟩,(0x3 <<< 4532)),(⟨0,7,4,0⟩,(0x1f <<< 627)),(⟨0,7,3,1⟩,(0xf000f0ff <<< 567)),(⟨1,6,3,1⟩,(0xf <<< 3262)),(⟨0,7,2,2⟩,(0x38038fc0038fc0fc7 <<< 476)),(⟨1,6,2,2⟩,(0xe00e3f <<< 3217)),(⟨2,5,2,2⟩,(0x7 <<< 4564)),(⟨0,7,1,3⟩,(0xc0cf00cf0f3000cf0f300f303 <<< 353)),(⟨1,6,1,3⟩,(0xc0cf00cf0f3 <<< 3156))]
def baseListZ9 : List (Base × ℕ) := [(⟨2,5,1,3⟩,(0xc0cf <<< 4534)),(⟨3,4,1,3⟩,(0x3 <<< 5204)),(⟨0,7,5,0⟩,(0x3f <<< 667)),(⟨0,7,4,1⟩,(0xf83ff <<< 632)),(⟨1,6,4,1⟩,(0x1f <<< 3294)),(⟨0,7,3,2⟩,(0xf0ff00ff0f <<< 575)),(⟨1,6,3,2⟩,(0xf0ff <<< 3266)),(⟨2,5,3,2⟩,(0xf <<< 4588)),(⟨0,7,2,3⟩,(0x38fc0fc7000fc7007 <<< 488)),(⟨1,6,2,3⟩,(0x38fc0fc7 <<< 3223)),(⟨2,5,2,3⟩,(0xe3f <<< 4567)),(⟨3,4,2,3⟩,(0x7 <<< 5220)),(⟨0,7,1,4⟩,(0xcf0f300f3030000f3030003 <<< 369)),(⟨1,6,1,4⟩,(0xcf0f300f303 <<< 3164)),(⟨2,5,1,4⟩,(0xcf0f3 <<< 4538)),(⟨3,4,1,4⟩,(0xcf <<< 5206))]
def baseListZ10 : List (Base × ℕ) := [(⟨4,3,1,4⟩,(0x3 <<< 5525)),(⟨0,7,6,0⟩,(0x7f <<< 691)),(⟨0,7,5,1⟩,(0xfff <<< 673)),(⟨1,6,5,1⟩,(0x3f <<< 3314)),(⟨0,7,4,2⟩,(0xffc1f <<< 642)),(⟨1,6,4,2⟩,(0x3ff <<< 3299)),(⟨2,5,4,2⟩,(0x1f <<< 4604)),(⟨0,7,3,3⟩,(0xff0f000f <<< 591)),(⟨1,6,3,3⟩,(0xff0f <<< 3274)),(⟨2,5,3,3⟩,(0xff <<< 4592)),(⟨3,4,3,3⟩,(0xf <<< 5232)),(⟨0,7,2,4⟩,(0xfc7007000007 <<< 512)),(⟨1,6,2,4⟩,(0xfc7007 <<< 3235)),(⟨2,5,2,4⟩,(0xfc7 <<< 4573)),(⟨3,4,2,4⟩,(0x3f <<< 5223)),(⟨4,3,2,4⟩,(0x7 <<< 5533))]
def baseListZ11 : List (Base × ℕ) := [(⟨0,7,1,5⟩,(0xf303000300000003 <<< 401)),(⟨1,6,1,5⟩,(0xf3030003 <<< 3180)),(⟨2,5,1,5⟩,(0xf303 <<< 4546)),(⟨3,4,1,5⟩,(0xf3 <<< 5210)),(⟨4,3,1,5⟩,(0xf <<< 5527)),(⟨5,2,1,5⟩,(0x3 <<< 5674)),(⟨0,7,7,0⟩,(0xff <<< 705)),(⟨0,7,6,1⟩,(0x7f <<< 698)),(⟨1,6,6,1⟩,(0x7f <<< 3326)),(⟨0,7,5,2⟩,(0x3f <<< 685)),(⟨1,6,5,2⟩,(0x3f <<< 3320)),(⟨2,5,5,2⟩,(0x3f <<< 4614)),(⟨0,7,4,3⟩,(0x1f <<< 662)),(⟨1,6,4,3⟩,(0x1f <<< 3309)),(⟨2,5,4,3⟩,(0x1f <<< 4609)),(⟨3,4,4,3⟩,(0x1f <<< 5240))]
def baseListZ12 : List (Base × ℕ) := [(⟨0,7,3,4⟩,(0xf <<< 623)),(⟨1,6,3,4⟩,(0xf <<< 3290)),(⟨2,5,3,4⟩,(0xf <<< 4600)),(⟨3,4,3,4⟩,(0xf <<< 5236)),(⟨4,3,3,4⟩,(0xf <<< 5539)),(⟨0,7,2,5⟩,(0x7 <<< 560)),(⟨1,6,2,5⟩,(0x7 <<< 3259)),(⟨2,5,2,5⟩,(0x7 <<< 4585)),(⟨3,4,2,5⟩,(0x7 <<< 5229)),(⟨4,3,2,5⟩,(0x7 <<< 5536)),(⟨5,2,2,5⟩,(0x7 <<< 5678)),(⟨0,7,1,6⟩,(0x3 <<< 465)),(⟨1,6,1,6⟩,(0x3 <<< 3212)),(⟨2,5,1,6⟩,(0x3 <<< 4562)),(⟨3,4,1,6⟩,(0x3 <<< 5218)),(⟨4,3,1,6⟩,(0x3 <<< 5531))]
def baseListZ13 : List (Base × ℕ) := [(⟨5,2,1,6⟩,(0x3 <<< 5676)),(⟨6,1,1,6⟩,(0x3 <<< 5740)),(⟨0,8,1,0⟩,(0x3 <<< 713)),(⟨0,8,2,0⟩,(0x7 <<< 969)),(⟨0,8,1,1⟩,(0xc000000000000000c0000000c000c0cf <<< 715)),(⟨1,7,1,1⟩,(0x3 <<< 3333)),(⟨0,8,3,0⟩,(0xf <<< 1161)),(⟨0,8,2,1⟩,(0xe00000000000e00000e00e3f <<< 972)),(⟨1,7,2,1⟩,(0x7 <<< 3461)),(⟨0,8,1,2⟩,(0xc0000000c000c0cf00000000c000c0cf0000c0cf00cf0f3 <<< 719)),(⟨1,7,1,2⟩,(0xc0000000c000c0cf <<< 3335)),(⟨2,6,1,2⟩,(0x3 <<< 4620)),(⟨0,8,4,0⟩,(0x1f <<< 1289)),(⟨0,8,3,1⟩,(0xf0000000f000f0ff <<< 1165)),(⟨1,7,3,1⟩,(0xf <<< 3557)),(⟨0,8,2,2⟩,(0x38000038038fc0000038038fc0038fc0fc7 <<< 978))]
def baseListZ14 : List (Base × ℕ) := [(⟨1,7,2,2⟩,(0xe00000e00e3f <<< 3464)),(⟨2,6,2,2⟩,(0x7 <<< 4684)),(⟨0,8,1,3⟩,(0xc000c0cf0000c0cf00cf0f300000c0cf00cf0f3000cf0f300f303 <<< 727)),(⟨1,7,1,3⟩,(0xc000c0cf0000c0cf00cf0f3 <<< 3339)),(⟨2,6,1,3⟩,(0xc000c0cf <<< 4622)),(⟨3,5,1,3⟩,(0x3 <<< 5245)),(⟨0,8,5,0⟩,(0x3f <<< 1369)),(⟨0,8,4,1⟩,(0xf8000f83ff <<< 1294)),(⟨1,7,4,1⟩,(0x1f <<< 3621)),(⟨0,8,3,2⟩,(0xf000f0ff0000f0ff00ff0f <<< 1173)),(⟨1,7,3,2⟩,(0xf000f0ff <<< 3561)),(⟨2,6,3,2⟩,(0xf <<< 4732)),(⟨0,8,2,3⟩,(0x38038fc0038fc0fc7000038fc0fc7000fc7007 <<< 990)),(⟨1,7,2,3⟩,(0x38038fc0038fc0fc7 <<< 3470)),(⟨2,6,2,3⟩,(0xe00e3f <<< 4687)),(⟨3,5,2,3⟩,(0x7 <<< 5277))]
def baseListZ15 : List (Base × ℕ) := [(⟨0,8,1,4⟩,(0xc0cf00cf0f3000cf0f300f30300000cf0f300f3030000f3030003 <<< 743)),(⟨1,7,1,4⟩,(0xc0cf00cf0f3000cf0f300f303 <<< 3347)),(⟨2,6,1,4⟩,(0xc0cf00cf0f3 <<< 4626)),(⟨3,5,1,4⟩,(0xc0cf <<< 5247)),(⟨4,4,1,4⟩,(0x3 <<< 5543)),(⟨0,8,6,0⟩,(0x7f <<< 1417)),(⟨0,8,5,1⟩,(0xfc0fff <<< 1375)),(⟨1,7,5,1⟩,(0x3f <<< 3661)),(⟨0,8,4,2⟩,(0x3e0ffc00ffc1f <<< 1304)),(⟨1,7,4,2⟩,(0xf83ff <<< 3626)),(⟨2,6,4,2⟩,(0x1f <<< 4764)),(⟨0,8,3,3⟩,(0xf0ff00ff0f0000ff0f000f <<< 1189)),(⟨1,7,3,3⟩,(0xf0ff00ff0f <<< 3569)),(⟨2,6,3,3⟩,(0xf0ff <<< 4736)),(⟨3,5,3,3⟩,(0xf <<< 5301)),(⟨0,8,2,4⟩,(0x38fc0fc7000fc7007000000fc7007000007 <<< 1014))]
def baseListZ16 : List (Base × ℕ) := [(⟨1,7,2,4⟩,(0x38fc0fc7000fc7007 <<< 3482)),(⟨2,6,2,4⟩,(0x38fc0fc7 <<< 4693)),(⟨3,5,2,4⟩,(0xe3f <<< 5280)),(⟨4,4,2,4⟩,(0x7 <<< 5559)),(⟨0,8,1,5⟩,(0xcf0f300f3030000f303000300000000f303000300000003 <<< 775)),(⟨1,7,1,5⟩,(0xcf0f300f3030000f3030003 <<< 3363)),(⟨2,6,1,5⟩,(0xcf0f300f303 <<< 4634)),(⟨3,5,1,5⟩,(0xcf0f3 <<< 5251)),(⟨4,4,1,5⟩,(0xcf <<< 5545)),(⟨5,3,1,5⟩,(0x3 <<< 5681)),(⟨0,8,7,0⟩,(0xff <<< 1445)),(⟨0,8,6,1⟩,(0x3fff <<< 1424)),(⟨1,7,6,1⟩,(0x7f <<< 3685)),(⟨0,8,5,2⟩,(0xfff03f <<< 1387)),(⟨1,7,5,2⟩,(0xfff <<< 3667)),(⟨2,6,5,2⟩,(0x3f <<< 4784))]
def baseListZ17 : List (Base × ℕ) := [(⟨0,8,4,3⟩,(0xffc1f0001f <<< 1324)),(⟨1,7,4,3⟩,(0xffc1f <<< 3636)),(⟨2,6,4,3⟩,(0x3ff <<< 4769)),(⟨3,5,4,3⟩,(0x1f <<< 5317)),(⟨0,8,3,4⟩,(0xff0f000f0000000f <<< 1221)),(⟨1,7,3,4⟩,(0xff0f000f <<< 3585)),(⟨2,6,3,4⟩,(0xff0f <<< 4744)),(⟨3,5,3,4⟩,(0xff <<< 5305)),(⟨4,4,3,4⟩,(0xf <<< 5571)),(⟨0,8,2,5⟩,(0xfc7007000007000000000007 <<< 1062)),(⟨1,7,2,5⟩,(0xfc7007000007 <<< 3506)),(⟨2,6,2,5⟩,(0xfc7007 <<< 4705)),(⟨3,5,2,5⟩,(0xfc7 <<< 5286)),(⟨4,4,2,5⟩,(0x3f <<< 5562)),(⟨5,3,2,5⟩,(0x7 <<< 5689)),(⟨0,8,1,6⟩,(0xf3030003000000030000000000000003 <<< 839))]
def baseListZ18 : List (Base × ℕ) := [(⟨1,7,1,6⟩,(0xf303000300000003 <<< 3395)),(⟨2,6,1,6⟩,(0xf3030003 <<< 4650)),(⟨3,5,1,6⟩,(0xf303 <<< 5259)),(⟨4,4,1,6⟩,(0xf3 <<< 5549)),(⟨5,3,1,6⟩,(0xf <<< 5683)),(⟨6,2,1,6⟩,(0x3 <<< 5742)),(⟨0,8,8,0⟩,(0x1ff <<< 1461)),(⟨0,8,7,1⟩,(0xff <<< 1453)),(⟨1,7,7,1⟩,(0xff <<< 3699)),(⟨0,8,6,2⟩,(0x7f <<< 1438)),(⟨1,7,6,2⟩,(0x7f <<< 3692)),(⟨2,6,6,2⟩,(0x7f <<< 4796)),(⟨0,8,5,3⟩,(0x3f <<< 1411)),(⟨1,7,5,3⟩,(0x3f <<< 3679)),(⟨2,6,5,3⟩,(0x3f <<< 4790)),(⟨3,5,5,3⟩,(0x3f <<< 5327))]
def baseListZ19 : List (Base × ℕ) := [(⟨0,8,4,4⟩,(0x1f <<< 1364)),(⟨1,7,4,4⟩,(0x1f <<< 3656)),(⟨2,6,4,4⟩,(0x1f <<< 4779)),(⟨3,5,4,4⟩,(0x1f <<< 5322)),(⟨4,4,4,4⟩,(0x1f <<< 5579)),(⟨0,8,3,5⟩,(0xf <<< 1285)),(⟨1,7,3,5⟩,(0xf <<< 3617)),(⟨2,6,3,5⟩,(0xf <<< 4760)),(⟨3,5,3,5⟩,(0xf <<< 5313)),(⟨4,4,3,5⟩,(0xf <<< 5575)),(⟨5,3,3,5⟩,(0xf <<< 5695)),(⟨0,8,2,6⟩,(0x7 <<< 1158)),(⟨1,7,2,6⟩,(0x7 <<< 3554)),(⟨2,6,2,6⟩,(0x7 <<< 4729)),(⟨3,5,2,6⟩,(0x7 <<< 5298)),(⟨4,4,2,6⟩,(0x7 <<< 5568))]
def baseListZ20 : List (Base × ℕ) := [(⟨5,3,2,6⟩,(0x7 <<< 5692)),(⟨6,2,2,6⟩,(0x7 <<< 5746)),(⟨0,8,1,7⟩,(0x3 <<< 967)),(⟨1,7,1,7⟩,(0x3 <<< 3459)),(⟨2,6,1,7⟩,(0x3 <<< 4682)),(⟨3,5,1,7⟩,(0x3 <<< 5275)),(⟨4,4,1,7⟩,(0x3 <<< 5557)),(⟨5,3,1,7⟩,(0x3 <<< 5687)),(⟨6,2,1,7⟩,(0x3 <<< 5744)),(⟨7,1,1,7⟩,(0x3 <<< 5767)),(⟨0,9,1,0⟩,(0x3 <<< 1470)),(⟨0,9,2,0⟩,(0x7 <<< 1982)),(⟨0,9,1,1⟩,(0xc0000000000000000000000000000000c000000000000000c0000000c000c0cf <<< 1472)),(⟨1,8,1,1⟩,(0x3 <<< 3707)),(⟨0,9,3,0⟩,(0xf <<< 2366)),(⟨0,9,2,1⟩,(0xe00000000000000000000000e00000000000e00000e00e3f <<< 1985))]
def baseListZ21 : List (Base × ℕ) := [(⟨1,8,2,1⟩,(0x7 <<< 3963)),(⟨0,9,1,2⟩,(0xc000000000000000c0000000c000c0cf0000000000000000c0000000c000c0cf00000000c000c0cf0000c0cf00cf0f3 <<< 1476)),(⟨1,8,1,2⟩,(0xc000000000000000c0000000c000c0cf <<< 3709)),(⟨2,7,1,2⟩,(0x3 <<< 4803)),(⟨0,9,4,0⟩,(0x1f <<< 2622)),(⟨0,9,3,1⟩,(0xf000000000000000f0000000f000f0ff <<< 2370)),(⟨1,8,3,1⟩,(0xf <<< 4155)),(⟨0,9,2,2⟩,(0x38000000000038000038038fc0000000000038000038038fc0000038038fc0038fc0fc7 <<< 1991)),(⟨1,8,2,2⟩,(0xe00000000000e00000e00e3f <<< 3966)),(⟨2,7,2,2⟩,(0x7 <<< 4931)),(⟨0,9,1,3⟩,((expand 7 0xf3030100048100088400108e0c0cf00cf0f300060008860c0000000c000c0cf008 0) <<< 1484)),(⟨1,8,1,3⟩,(0xc0000000c000c0cf00000000c000c0cf0000c0cf00cf0f3 <<< 3713)),(⟨2,7,1,3⟩,(0xc0000000c000c0cf <<< 4805)),(⟨3,6,1,3⟩,(0x3 <<< 5333)),(⟨0,9,5,0⟩,(0x3f <<< 2782)),(⟨0,9,4,1⟩,(0xf800000000f8000f83ff <<< 2627))]
def baseListZ22 : List (Base × ℕ) := [(⟨1,8,4,1⟩,(0x1f <<< 4283)),(⟨0,9,3,2⟩,(0xf0000000f000f0ff00000000f000f0ff0000f0ff00ff0f <<< 2378)),(⟨1,8,3,2⟩,(0xf0000000f000f0ff <<< 4159)),(⟨2,7,3,2⟩,(0xf <<< 5027)),(⟨0,9,2,3⟩,(0x38000038038fc0000038038fc0038fc0fc7000000038038fc0038fc0fc7000038fc0fc7000fc7007 <<< 2003)),(⟨1,8,2,3⟩,(0x38000038038fc0000038038fc0038fc0fc7 <<< 3972)),(⟨2,7,2,3⟩,(0xe00000e00e3f <<< 4934)),(⟨3,6,2,3⟩,(0x7 <<< 5397)),(⟨0,9,1,4⟩,((expand 9 0xf30300030300088500108ef30300020004810008850cf0f300030004810c000c0cf004 0) <<< 1500)),(⟨1,8,1,4⟩,(0xc000c0cf0000c0cf00cf0f300000c0cf00cf0f3000cf0f300f303 <<< 3721)),(⟨2,7,1,4⟩,(0xc000c0cf0000c0cf00cf0f3 <<< 4809)),(⟨3,6,1,4⟩,(0xc000c0cf <<< 5335)),(⟨4,5,1,4⟩,(0x3 <<< 5584)),(⟨0,9,6,0⟩,(0x7f <<< 2878)),(⟨0,9,5,1⟩,(0xfc0000fc0fff <<< 2788)),(⟨1,8,5,1⟩,(0x3f <<< 4363))]
def baseListZ23 : List (Base × ℕ) := [(⟨0,9,4,2⟩,(0x3e0003e0ffc00003e0ffc00ffc1f <<< 2637)),(⟨1,8,4,2⟩,(0xf8000f83ff <<< 4288)),(⟨2,7,4,2⟩,(0x1f <<< 5091)),(⟨0,9,3,3⟩,(0xf000f0ff0000f0ff00ff0f000000f0ff00ff0f0000ff0f000f <<< 2394)),(⟨1,8,3,3⟩,(0xf000f0ff0000f0ff00ff0f <<< 4167)),(⟨2,7,3,3⟩,(0xf000f0ff <<< 5031)),(⟨3,6,3,3⟩,(0xf <<< 5445)),(⟨0,9,2,4⟩,(0x38038fc0038fc0fc7000038fc0fc7000fc7007000000038fc0fc7000fc7007000000fc7007000007 <<< 2027)),(⟨1,8,2,4⟩,(0x38038fc0038fc0fc7000038fc0fc7000fc7007 <<< 3984)),(⟨2,7,2,4⟩,(0x38038fc0038fc0fc7 <<< 4940)),(⟨3,6,2,4⟩,(0xe00e3f <<< 5400)),(⟨4,5,2,4⟩,(0x7 <<< 5616)),(⟨0,9,1,5⟩,((expand 8 0x30000088400108ff3030003000005000886f30300020004810c0cf00cf0f30006 0) <<< 1532)),(⟨1,8,1,5⟩,(0xc0cf00cf0f3000cf0f300f30300000cf0f300f3030000f3030003 <<< 3737)),(⟨2,7,1,5⟩,(0xc0cf00cf0f3000cf0f300f303 <<< 4817)),(⟨3,6,1,5⟩,(0xc0cf00cf0f3 <<< 5339))]
def baseListZ24 : List (Base × ℕ) := [(⟨4,5,1,5⟩,(0xc0cf <<< 5586)),(⟨5,4,1,5⟩,(0x3 <<< 5699)),(⟨0,9,7,0⟩,(0xff <<< 2934)),(⟨0,9,6,1⟩,(0xfe03fff <<< 2885)),(⟨1,8,6,1⟩,(0x7f <<< 4411)),(⟨0,9,5,2⟩,(0xfc0fff000fff03f <<< 2800)),(⟨1,8,5,2⟩,(0xfc0fff <<< 4369)),(⟨2,7,5,2⟩,(0x3f <<< 5131)),(⟨0,9,4,3⟩,(0x3e0ffc00ffc1f00000ffc1f0001f <<< 2657)),(⟨1,8,4,3⟩,(0x3e0ffc00ffc1f <<< 4298)),(⟨2,7,4,3⟩,(0xf83ff <<< 5096)),(⟨3,6,4,3⟩,(0x1f <<< 5477)),(⟨0,9,3,4⟩,(0xf0ff00ff0f0000ff0f000f00000000ff0f000f0000000f <<< 2426)),(⟨1,8,3,4⟩,(0xf0ff00ff0f0000ff0f000f <<< 4183)),(⟨2,7,3,4⟩,(0xf0ff00ff0f <<< 5039)),(⟨3,6,3,4⟩,(0xf0ff <<< 5449))]
def baseListZ25 : List (Base × ℕ) := [(⟨4,5,3,4⟩,(0xf <<< 5640)),(⟨0,9,2,5⟩,(0x38fc0fc7000fc7007000000fc7007000007000000000000fc7007000007000000000007 <<< 2075)),(⟨1,8,2,5⟩,(0x38fc0fc7000fc7007000000fc7007000007 <<< 4008)),(⟨2,7,2,5⟩,(0x38fc0fc7000fc7007 <<< 4952)),(⟨3,6,2,5⟩,(0x38fc0fc7 <<< 5406)),(⟨4,5,2,5⟩,(0xe3f <<< 5619)),(⟨5,4,2,5⟩,(0x7 <<< 5715)),(⟨0,9,1,6⟩,(0xcf0f300f3030000f303000300000000f3030003000000030000000000000000f3030003000000030000000000000003 <<< 1596)),(⟨1,8,1,6⟩,(0xcf0f300f3030000f303000300000000f303000300000003 <<< 3769)),(⟨2,7,1,6⟩,(0xcf0f300f3030000f3030003 <<< 4833)),(⟨3,6,1,6⟩,(0xcf0f300f303 <<< 5347)),(⟨4,5,1,6⟩,(0xcf0f3 <<< 5590)),(⟨5,4,1,6⟩,(0xcf <<< 5701)),(⟨6,3,1,6⟩,(0x3 <<< 5749)),(⟨0,9,8,0⟩,(0x1ff <<< 2966)),(⟨0,9,7,1⟩,(0xffff <<< 2942))]
def baseListZ26 : List (Base × ℕ) := [(⟨1,8,7,1⟩,(0xff <<< 4439)),(⟨0,9,6,2⟩,(0xfffc07f <<< 2899)),(⟨1,8,6,2⟩,(0x3fff <<< 4418)),(⟨2,7,6,2⟩,(0x7f <<< 5155)),(⟨0,9,5,3⟩,(0xfff03f00003f <<< 2824)),(⟨1,8,5,3⟩,(0xfff03f <<< 4381)),(⟨2,7,5,3⟩,(0xfff <<< 5137)),(⟨3,6,5,3⟩,(0x3f <<< 5497)),(⟨0,9,4,4⟩,(0xffc1f0001f000000001f <<< 2697)),(⟨1,8,4,4⟩,(0xffc1f0001f <<< 4318)),(⟨2,7,4,4⟩,(0xffc1f <<< 5106)),(⟨3,6,4,4⟩,(0x3ff <<< 5482)),(⟨4,5,4,4⟩,(0x1f <<< 5656)),(⟨0,9,3,5⟩,(0xff0f000f0000000f000000000000000f <<< 2490)),(⟨1,8,3,5⟩,(0xff0f000f0000000f <<< 4215)),(⟨2,7,3,5⟩,(0xff0f000f <<< 5055))]
def baseListZ27 : List (Base × ℕ) := [(⟨3,6,3,5⟩,(0xff0f <<< 5457)),(⟨4,5,3,5⟩,(0xff <<< 5644)),(⟨5,4,3,5⟩,(0xf <<< 5727)),(⟨0,9,2,6⟩,(0xfc7007000007000000000007000000000000000000000007 <<< 2171)),(⟨1,8,2,6⟩,(0xfc7007000007000000000007 <<< 4056)),(⟨2,7,2,6⟩,(0xfc7007000007 <<< 4976)),(⟨3,6,2,6⟩,(0xfc7007 <<< 5418)),(⟨4,5,2,6⟩,(0xfc7 <<< 5625)),(⟨5,4,2,6⟩,(0x3f <<< 5718)),(⟨6,3,2,6⟩,(0x7 <<< 5757)),(⟨0,9,1,7⟩,(0xf303000300000003000000000000000300000000000000000000000000000003 <<< 1724)),(⟨1,8,1,7⟩,(0xf3030003000000030000000000000003 <<< 3833)),(⟨2,7,1,7⟩,(0xf303000300000003 <<< 4865)),(⟨3,6,1,7⟩,(0xf3030003 <<< 5363)),(⟨4,5,1,7⟩,(0xf303 <<< 5598)),(⟨5,4,1,7⟩,(0xf3 <<< 5705))]
def baseListZ28 : List (Base × ℕ) := [(⟨6,3,1,7⟩,(0xf <<< 5751)),(⟨7,2,1,7⟩,(0x3 <<< 5769)),(⟨0,9,9,0⟩,(0x3ff <<< 2984)),(⟨0,9,8,1⟩,(0x1ff <<< 2975)),(⟨1,8,8,1⟩,(0x1ff <<< 4455)),(⟨0,9,7,2⟩,(0xff <<< 2958)),(⟨1,8,7,2⟩,(0xff <<< 4447)),(⟨2,7,7,2⟩,(0xff <<< 5169)),(⟨0,9,6,3⟩,(0x7f <<< 2927)),(⟨1,8,6,3⟩,(0x7f <<< 4432)),(⟨2,7,6,3⟩,(0x7f <<< 5162)),(⟨3,6,6,3⟩,(0x7f <<< 5509)),(⟨0,9,5,4⟩,(0x3f <<< 2872)),(⟨1,8,5,4⟩,(0x3f <<< 4405)),(⟨2,7,5,4⟩,(0x3f <<< 5149)),(⟨3,6,5,4⟩,(0x3f <<< 5503))]
def baseListZ29 : List (Base × ℕ) := [(⟨4,5,5,4⟩,(0x3f <<< 5666)),(⟨0,9,4,5⟩,(0x1f <<< 2777)),(⟨1,8,4,5⟩,(0x1f <<< 4358)),(⟨2,7,4,5⟩,(0x1f <<< 5126)),(⟨3,6,4,5⟩,(0x1f <<< 5492)),(⟨4,5,4,5⟩,(0x1f <<< 5661)),(⟨5,4,4,5⟩,(0x1f <<< 5735)),(⟨0,9,3,6⟩,(0xf <<< 2618)),(⟨1,8,3,6⟩,(0xf <<< 4279)),(⟨2,7,3,6⟩,(0xf <<< 5087)),(⟨3,6,3,6⟩,(0xf <<< 5473)),(⟨4,5,3,6⟩,(0xf <<< 5652)),(⟨5,4,3,6⟩,(0xf <<< 5731)),(⟨6,3,3,6⟩,(0xf <<< 5763)),(⟨0,9,2,7⟩,(0x7 <<< 2363)),(⟨1,8,2,7⟩,(0x7 <<< 4152))]
def baseListZ30 : List (Base × ℕ) := [(⟨2,7,2,7⟩,(0x7 <<< 5024)),(⟨3,6,2,7⟩,(0x7 <<< 5442)),(⟨4,5,2,7⟩,(0x7 <<< 5637)),(⟨5,4,2,7⟩,(0x7 <<< 5724)),(⟨6,3,2,7⟩,(0x7 <<< 5760)),(⟨7,2,2,7⟩,(0x7 <<< 5773)),(⟨0,9,1,8⟩,(0x3 <<< 1980)),(⟨1,8,1,8⟩,(0x3 <<< 3961)),(⟨2,7,1,8⟩,(0x3 <<< 4929)),(⟨3,6,1,8⟩,(0x3 <<< 5395)),(⟨4,5,1,8⟩,(0x3 <<< 5614)),(⟨5,4,1,8⟩,(0x3 <<< 5713)),(⟨6,3,1,8⟩,(0x3 <<< 5755)),(⟨7,2,1,8⟩,(0x3 <<< 5771)),(⟨8,1,1,8⟩,(0x3 <<< 5776))]
def baseList : List (Base × ℕ) := baseListZ0 ++ baseListZ1 ++ baseListZ2 ++ baseListZ3 ++ baseListZ4 ++ baseListZ5 ++ baseListZ6 ++ baseListZ7 ++ baseListZ8 ++ baseListZ9 ++ baseListZ10 ++ baseListZ11 ++ baseListZ12 ++ baseListZ13 ++ baseListZ14 ++ baseListZ15 ++ baseListZ16 ++ baseListZ17 ++ baseListZ18 ++ baseListZ19 ++ baseListZ20 ++ baseListZ21 ++ baseListZ22 ++ baseListZ23 ++ baseListZ24 ++ baseListZ25 ++ baseListZ26 ++ baseListZ27 ++ baseListZ28 ++ baseListZ29 ++ baseListZ30
def tagListZ0 : List (Tag × ℕ) := [((0,0),(expand 29 0x808008000882024507001982000c8100001040100400068500048310010000100005001082000c8d000888000584000381020008000300208600189d001093000a8b000683000c82402000200000020600018d0030ad00018d0020a9001499000c8e000787000483010000400004 0)),((0,1),(expand 10 0x1800060f03000b8c30000017931800000181002ba706000001d9c00001 0)),((1,1),((expand 67 0x808b084812804588a164d0a000f810808b04110089006000781581021002110000808900000080082500010001c8101bd81002f8441280100038104000021820404480201a581160202080041080000401088000c003887001c83005e8c0100104a0300068200148100428801011202000482010000268401000010042205001981c02010200040820000010010420c00708500108f002c8b0030950900006482000c8700288d00208d2000202203000884001a88001487200002008404004086000c832002080200308521010010001104048a01004040002020400000020008104017000f81000c8100002080200400068500048320020000200005001082000c8d000888000584000381040010000300208600189d001093000a8b0006830001814000400000040006 0 <<< 1))),((0,2),((expand 21 0xe06060399ff05000b810c00000f820004841c0000000c0400018400088c06000008840e0000018c00109c010000108b03800100019b0020bc300000019b700001 0 <<< 2))),((1,2),((expand 27 0x19e00078304000b82000d86030003033c04001b8f018001819e04019d810176a3600060670300088860000001b40038940c000c0cf00400088100108a00b2880001820001ff002b9306000183c004000b8c0c0000179306000001a901800002 0 <<< 4))),((2,2),((expand 88 0x8b0b341090a5059a1146890a000f8145859a02042044220089091200082502514a0000808b008b0b34082209121d000481019d82003b8104128128a50401af83448489000301bd8110116011616680404101082100108822110011000886600000308410000166850104a04a2904000683100000100104a006014e831121220200048110001011200401368102022c022c2cd0040204020810400104204208400001004220042208841c0008830010902c00006087003487003088209409452804000682000c8800828400068200248100c388020224022424480600088624000052840200006984844110880300058302000020084405005281840020840841080600308202022c21204a011622859340200808020404080008104041020819000f8102022c1044022406000781160408400844000202240000020020940010001c840100002e84104a010003810100002082458080820010420000100422000000010001011213003886001c87001889041201008f81006d87001085400040440300598100328540000401080400288284040040004410122808040800102080000040041014000f81000c8100008200800400068500048380080000800005001082000c8d0008880005840003811000400003 0 <<< 5))),((0,3),((expand 25 0x780380381818181803c71ccccfffff100002841800000381780000380300018200048c0c000006861c000006823c0000018800089c0300000c900700000c880f000001930010bc60000018a500019301e00002 0 <<< 9))),((1,3),((expand 46 0xe3f0067806780001f83c3c0e330c0001810004820e00e3f0000606780700018500088803033c0201998171f80002000381070000018d001095c000c0cf0300148100158501c00001c01c7e06007382010000019f0020ac1819e00200ae8400a28400288c38000038038fc006000c8b0082810001d5002a8b1c0c0c0733fe05000b811800000f8200048438000000180400018400088c0c000008841c0000018c00109c030000018b070001 0 <<< 11))),((2,3),((expand 43 0x3cc000303000b83000e8560678067879805001d8e3033c033c3cc05019d83003ba00c0cf00cf0f3050008860c0cf0020004820c000001b901898801819e019e1e0500088300108900b289000881008f8401000001f8002b8fcf0003c18004000b83000d86018001819e04001a8fc000c0cf030027810000010035a130003033c0040008810079850001b5002a9330000c1e03000b8c6000000192300001 0 <<< 15))),((3,3),((expand 82 0x4a2942945200116166816686880208824482945201668688042429034404411e019b81b3434400810811088108000481019d852514a14a29000501af83912122400301bd812cd0d10010104042084044220884400e000481000885022c2cd003000481020002022c04007681094528528a04000683244848900000020020940020940945280f0004810841081082100084411088110882211000020224022424481700ba8145859a059a1a200100810900088400108800708400b28300088300c981450000588100328100f7840128a50a514805000682000c88008284000683400000400412800600c683448489048909120600088500608100048140004044800400a48102211044220400058122c2cd0102102211004484890004128128a5000040458045859a041104890128a50045859a08485282cd08a3448008020200810102008204101040820004108108210108210210420000040108801088221100520004812022c00200f6820808b008b0b340202080841080084411088000202240224244800000200209400209409452802500088600798a005a818250251403000682006d86009b8308089008909105006583007c81021104420300608210116109025008b1142c9a0201020104082000821021042017000f81b02042004220001011200000100104a00000001000101160822011201b001c840800003a848250010003810800002c8221010010001104048a040410008210000080211000000008000808901b000f81000c8100002080200400068500048320020000200005 0 <<< 16))),((0,4),((expand 27 0x181003e1e1e38e38e66666667ff0b0001840000003e001e001e00e00e00e00e060e00028c030000038707000004831f0000000f0400018300049d000693010000088a030000088307c00100018b0008bc1800000ca83800001098780000018bf80001 0 <<< 27))),((1,4),((expand 52 0x7f80fc0fc1e1e1e1e03c38e33330f0002830787f80038fc0038fc019e0a00018100048bc0cf010006851c7e0101ac8103c003c3fc040001870008950106813000303303000c8c70000070071f8006000e83f000f0ff03005f810001940010b4060006067804009a8100189c0e00e3f0030006850e00001c881e001e1fe0040008881e000001aa00588fe00e0606060600f1c73333ffff0c00128100028406000003811e00000e0300018200048c030000068607000006820f0000018700089d000c91010000018603c00002 0 <<< 29))),((2,4),((expand 64 0xfc7001e601e600003803030a000181000482038fc0fc700019e1e6080001850008870cf0f30201998101c7e07e38000501af8100018f00108d008f81033c3c02000481030003033c0400168171f81f8e0300068471f80100038107000001a10020a56067806787980500088300a283000482600000a8860e3f03f103000681000c8a008284e00000d4830001c00058950000000e3f0067806780001f83c3c0e33010000482e00e3f00006067800700018500088870000070071f8000000030003033c00e00018e0010940c000c0cf0040071810014841c00001c01c7e006006d830001a1002a8b1c0c0c0733fe05000b811800000f8200048438000000180400018400088c0c000001831c0001 0 <<< 33))),((3,4),((expand 54 0x300000b84000e8519e1e601e60605014c8ff300000481019d84003d9e3cc0c002000481000885033c3cc003000481030003033c040175c167879807980400088400108b00b2870008866067800200048260000001f100499103cc000303000b83000e8560678067879805001d8e33c3cc0200048130003033c004003ba00c0cf00cf0f3050008830079890001b1002a8f0cf0003c1804000b82000d8618001819e004001b8f0c0cf0020004820c000001990013871800060f03000b82000186300001 0) <<< 41)),((4,4),((expand 75 0x210100103000b81d1010000408408844091212200a5148148200059a1a201a202000104412201482020000481019d85528a40a410000501af83489091000301bd813440400008082021042022110442200e0004810008850b3434400300048114a2902904000000808b008b0b340d0006831224244000082502514a02514a14a2900f000481890912091212240601db8206880800008040804102080420840841080442208844081600c38100088400108a00708100b284000885116166800300048100101160030031810294520520800006000682000c8900828300068382448488000000100104a00104a04a294010006c8100088400608181108822110000101120112122401121224111000581884411088004006e81b34344008108110881224244804a2942945200116166816686880208824482945201668688042429034404410000040101004080810041020808204100420840841080841081082100044900048108b0b3400300e3812cd0d100101040420840442208844008909120912122400082502514a02514a14a29002200048100088500798a00ce81094528528a04000682006d8900488124000004810065851108822110040060828485282cd08a34480100810082041008410810821014000b81022c2cd0102102211004484890004128128a5000040458045859a041104890128a502100048102022c02000d810808b084812804588a164d02020808410800844110880002022402242448000002002094002094094528002a000f810808b0411008900600078100420200200022080914102100211000080890000008008250001900038101004000400005 0) <<< 42)),((0,5),((expand 28 0x187ff000001848003f07c1f0f0f0f0f1c71c71c71c7330f00018c81000003863803010002840000001f8000f8000f80070a00029c600000039400048c010000058507e000000003050001850004bc0c000006aa1c0000089a3c00000a8e7c00000185fc0001 0) <<< 68))]
def tagListZ1 : List (Tag × ℕ) := [((1,5),((expand 55 0x1768100f83c3c38e38e0600018400001ff803fc03fc07e07e07e07e0f0e00028b6780010003870e3f010004823e0ffc0001e1fe0600018300049a1819e00200069038038fc00300088400e0817800787f03000981f8000f83ff0400018b0008b8030003033c04000ca471f80100038107000010920f0ff002000482000f0100c78401f07f020005831f000001a0002781000181001f0f0f1c71c733333333ff0b0001840000001f000f000f007007007007030e00028c010000038703000004830f800000070400018300049c600000069300088b010000018203e00002 0) <<< 70)),((2,5),((expand 67 0x3c00380380303030309000284f3000003813fc3c0007e380500288200048906787980030006841e1fe01fe1e00000e3f03f1c0b00018800089601819e019e1e6006000c8b038038fc0038fc0fc708013d8107800787f8000787f807f80a0001930010b133c3cc0200048130003033c004001893009084071f81f80300068370000070071f8006001e84f0ff00ff0f04000886006081f00000b0810001a700a68c0000ff01f81f83c3c3c3c07871c666600f000283f0ff00071f80071f8033c00a00018200048a1819e0020006847800787f80000038038fc00a000188000898060006067804000c8ce3f0010003810e00000e821e001e1fe004006581000193002a8500003c01c01c0c0c0c0c01e38e6667ffff80110002840c000003813c00001c0300018200048c06000006860e000001811e0001 0) <<< 74)),((3,5),((expand 66 0x3000303007f820004837e3803800000f30307000186000886798180020199813f1c01c000000501af8200019000108f1e6060020004810001819e019e1e600700a6810fc701000683038038fc0038fc0fc700090001a20020a233c3cc03cc0c0500088400a28200048130003033c004002e8301f8e00e03000682000c8900828300068370000070071f80060001c000559200000001f8e003cc03cc00007006060e000482071f81f8e00033c3cc0800018500088738038fc0038fc0fc7000001819e019e1e61000018f0010900606780678798006007183001681e3f03f1c03000682006d8600019200589500000001c7e00cf00cf00003f078781c66100004821c01c7e0000c0cf007000185000888e3f00000000600060678090003810e0000018f0013831c0c0c0733fe05000b8100000038001805000484380000001804 0) <<< 82)),((4,5),((expand 54 0x300000e87f30300030301a3907981800103019d8501d3a00004810008851e6060000300048101819e019e1e60060001b800d08600048100088400108c00b28600088533c3cc000300048130003033c0040001f300278f000b84000e8533c3cc03cc0c05001e8e1819e019e1e60019e1e601e6060c00018e00888e79810100048100088400798b0001ac004a917980006003000b83000e860c0cf00cf0f305001d8d067879800300048106000606780400018d002a8f0cf0003c1804000b82000d8618001819e00400018b000881c0000000006000183c08 0) <<< 98)),((5,5),((expand 76 0x10000088201040100078180000000408408840091010000a41001000000d1010015000481019d855208008000000501af83488080000301bd8108082021042022110442000a001f810004810008851a202000030004811482002000000045859a059a1a200d000683122020000128a50a51480a51481482000f00048180048909120912122008017b81804080410208042084084108044220884410003f8100c38200088400108e00b284000885b343440003000481000808b008b0b34007002f8102904002000683000c880082840006820122424402440400000082502514a02514a14a29001400088440912122412242440008007d838110882210000806000581884411088004006e820401010040808100410208082041004208408410808410810821001a000181042020020004000b8159a1a20059a1a201a20200008108110881224244014a2902904000b3434403440400020882440290402800e3816880800010104042084044220884404890912091212200128a50a51480a514814820002200048100088500798d29452052080005000683006d89244848800300048100658511088221100400608284852068808820000100810082041008410810821014000b81528a400200598124484890094528528a40022c2cd02cd0d1001100598216686880030004818485282cd08a34480202080841080884411088011212241224244800104a04a29404a29429452000010116011616682e000b811010010001104048a104402240020940002022c21204a01162285934102102211004484890004128128a5000040458045859a041104890128a5039 0) <<< 99)),((0,6),((expand 30 0x193ff0000018c99000003868e38e302000184003f81f81f83e0f83e0f870a00019c60000003930e000100028c01000005833e0003020003820fe00007030001810002bc0c000003ab1c0000049b3c0000058f7c0000068800018101fc0002 0) <<< 156)),((1,6),((expand 47 0x17685803f03e0f83c3c3c3c38e38e38e38e0e00018b07870100038603f03f020002830000007ff800ffc00ffc01fe0b00029b19e001000392038fc002000489787f800200058401f81ffe00000f83ff080001840004ba03033c020006a8070071f8030008970f000f0ff004000a8700ca810001f07f030073823f00003f03ffc006000195005081000187ff000001848003f07c1f0f0f0f0f1c71c71c71c7330f00018c81000003863803010002840000001f8000f8000f80070a00029c600000039400048c010000058507e00000000305 0) <<< 158)),((2,6),((expand 62 0x184000381c003c00380380501f58200028b7980010003873f1c010004820ffc1f00001fe1e007005683000499019e1e600300069038fc0fc703000887f83ff003ff07c000000787f807f8780e00018a0008b73033c033c3cc05000ca000f38170071f80071f81f807001091ff0f01000481f000f0ff00040014827fe0f80200058201f0001f07fe00060001a0009981c03e0f0f0e38e38ccccccc0a000183000007fe00ff00ff01f81f81f81f83c30f00028b19e001000386038fc0020004810f83ff0000787f800700018300049a060678020006900e00e3f0030008871e1fe0020061823e0003e0ffc00500018d002781007c3c3c71c71ccccccccffffffffffe0f0001840000007c003c003c01c01c01c01c0c0e00028c06000003870e000004833e0000001e04 0) <<< 162)),((3,6),((expand 66 0x28300038203c0000003800500018100048a798180020006853f1c01c00301bf811fe1e00103000188000896019e1e601e606006000c8b38fc0fc7000fc700700801c4820004810787f807f87800060001930010ad0096813033c033c3cc0033c3cc03cc0b00189901f8e00e0300068200000070071f80071f81f8e0000c000e81ff0f0002000883000e81ff0f01000481f000f0ff000400019e00af9700000f000e00e00c0c0c0c0a000283ff0f0001f8e001f8e003cc0a00018200048a19e1e602000684787f807f878000038fc0fc700b0001880008960606780678798006000c8be3f03f1c030067841e1fe01fe1e0000600659100578c00003fc07e07e0f0f0f0f01e1c7199980f0002833c3fc001c7e001c7e00cf00a00018200048a060678020006841e001e1fe000000e00e3f00a00018b0000780380381818181803c71ccccfffff001100028418000003817800003803 0) <<< 170)),((4,6),((expand 69 0x4810300000d820300000185000885019b810000798180010501b28201af820001900010906000000481019e1e601e60600007001782700000068438fc0fc7000fc7007000090001a300209d00a58300048100088400a2823033c033c3cc0033c3cc09000181001581000683000c8900828300068270071f80071f81f8e000090001d3000b83000c0002007f8300048201f8e00e000003cc0c08000185000887038fc0fc7000fc700700000019e1e601e6061100018f00108d00518179000004810079863f1c01c00004000682006d880001a00027877e3800f300f300001c01810a00018100048201c7e07e38000cf0f3080001850008860e00e3f000e3f03f1c00000606780678798011000188002988000000038fc019e019e00007e0f0f038cc1000048238038fc0001819e00700018700e06060399ff0000700028101c00002 0) <<< 186)),((5,6),((expand 51 0x30001a194019d840001a000048100088660000002000481019e1e601e6060000700c3c400088500108c00b28600088500a6813033c033c3cc0033c3cc090001ff000b88000f8703cc0c000c04001e8f060000048119e1e601e60600060060a17981800200088500798c0001b100278e0100000b83000f860cf0f300f30305001e8d79818002000481060678067879800600018e00298ef3000002000b84000e851819e019e1e605000185001386678001e003000681c0cf0100018406000183c00005 0) <<< 218)),((6,6),((expand 78 0x9c820096820000810010000106000e83019d8601f38201af8301898101bd81000010104042080044200800000c001e830008850012810004810000059a1a201a20200009001681000683000d81200000000a514814820014820b0004810841081082000884411080110802000009121220122020001700ba810100810200be8400ca8600108d00b28500088500a68108b0b340b3434400b343440a008584000683000c890082830006832514a14a29014a290290400a005782000481000885006081412242440122424407007d8102210040000400058181108822100105006e810802020081010200820410104082008410810821010821021040001a000186000b810008820102102210024404000290400400000344040004000000041018000f81000481a202000200e38120208084108088441108009121220122020000a514814820014820020000001e00608100048100088500798d0041825200000683006d8948808000030004810065852211044200040060820108080080000000000201020104082010821021042015000b8100a4100200598100528a40a410002cd0d100d101000d00598568808000030004810104048a21204a0116228593420882448094528022c2cd04242941668451a240204204422048909120128a50a51480045859a059a1a20082209120a5148059a1a201090a40d1011040000404101082101108822110122424482448488004a294294520294520520800011616681668688070 0) <<< 219)),((0,7),((expand 20 0x1abff0000019ccc00000392c71c710200018cc3000005820003fc07f01fc0fc0fc0fc0fc1f07c1f07100001bc18000003aa0380380200029b780000058e0f80000200038807f800003f800003f800010a 0) <<< 339)),((1,7),((expand 44 0x1768d00038638e38e02000184c00fe03f03f03e0f83e0f83c0b00019b83c30100039101f81f810300028bff000005837fe007fe0300038100000001fff8003ffc080002bb0678010003aae3f00100049a1e1fe00200058d03e0ffc0030006840fe03fff0000007e07ff800a000199fe0001000192ff0000018c33000003861c71c702000184007f03f03f07c1f07c1f0f0a00019d0003931c010100028c03000005837c0007020003821fc0000f03 0) <<< 341)),((2,7),((expand 56 0x18c000387803801000284000003f00003e0003e0003c00b00029b3cc0010003931f8e0100048a0ff0f00200058303ffc0fc000007fe0f80090001830004ba678798020006a80e3f03f1c00400089701e1fe01fe1e05000a86007c813e0ffc00ffc105002c8107e07ff8007ff81f0700018f00ad8e800000b884c01f81f07c1e1e1e1e1c71c71c71c7190f00018b83c30100038501f81f81030002830000003ffc007fe007fe00ff0b00029b0cf00100039201c7e0020004893c3fc002000583fc0fff000007c1ff800800018df800010001869fff01000183001f83e0f878787878e38e38e38e39990f00018c0c0000038601c01c02000283fc0007c0007c003c07 0) <<< 345)),((3,7),((expand 65 0x28b0003888000000484c00000058103e00100018200049a3cc0c0020006911f8e00e003000887020e810ff00101e58207fe0f8000040001890008b767879807981805000ca40e3f03f1c003f1c01c080010911e0000048101e1fe01fe1e00060013821f000005823e0ffc00ffc1f0000700019700ac93000184000001f0001e001e001c01c01c01c0180f00028b03cc0100038601f8e0020004827fe0f80000ff0f0600018300049a0cf0f30200069001c7e07e38040008863fc3c0020061811ff83e000004006081000189005487e01f0787871c71c6666666600b000183000003ff007f807f80fc0fc0fc0fc1e10f00028b0cf00100038601c7e00200048107c1ff80003c3fc00700018601f0f0f1c71c733333333ffffffffff8001000018401f000f000f0070070070070300c 0) <<< 353))]
def tagListZ2 : List (Tag × ℕ) := [((4,7),((expand 68 0x489000688800000088101bd820001870008950196813cc0c00003000c8c0003811f8e00e00004021a850216810ff0f000030001930010ad00a082000481678798079818000600189b1c000006830e3f03f1c003f1c01c00000a00018200048100088500608100048101e1fe01fe1e00060001c000028418000003821e0000001c0400018200048a03cc0c02000685f8e00e02004a81ff0f000f03000188000897f30301006d81000c8b7e380380030067843fc3c003c000000600658400018f00538c00000780070070060606060a0002837f878000fc7000fc7001e60a00018200048a0cf0f3020006843c3fc03fc3c00001c7e07e380b0001850028840000ff01f81f83c3c3c3c07871c666600f000283f0ff00071f80071f8033c00a0001830780380381818181803c71ccccfffff00010 0) <<< 369)),((5,7),((expand 64 0x885000c8301af8400018f00108d024285023e813cc0c0000300018300068500000003811f8e00e000040001a300209d00ae8600088500a2810004816787980798180006000184000683000c890082830006830e3f03f1c003f1c01c00000a0001e000048418000006821c0000018600088803cc0c000c04000c82f8e00e00000e05004a9000108d007782f30300020071870000000981000682006d890001970053950000060003006a82000482fc7007000001e6060700018600088701c7e07e38007e38038000000cf0f300f3031100018a00278700000001f8e003cc03cc00007006060e000482071f81f8e00033c3cc0800018200138238fc019e019e00007e0f0f038cc00d0001811c0c0c0733fe0006 0) <<< 401)),((6,7),((expand 43 0x3000001a30008850001810004823cc0c000c000000600cacc00108d00b28500088500a681000481678798079818000600018e0001ff013485000182010b8f00e58100e38100019100859000088400798d0001a40052a200478901e60602001e8f03000004810cf0f300f303000600019000278e0600000b8400178633c3cc03cc04000187001284019e1e600000000f30000c0a00018330780000000cf0003c18000a 0) <<< 465)),((7,7),((expand 82 0xc8101918601898501a2854000001082001c8900288c3400000181001485000e830020820000002903000d8200098200002440400400088104020402081000210400400000221004001000ca8d00108d002485000885001881000481016686880688080007008e89000c89001a8300068300408202945205208005060062850008850011810004810244848804880800070045820005822008080204040802081040410200021042042080042080080000022110442004420080002300018c00a989009c83009681000004080080000807000e85000000e382000001000a82904004000300858100cf81000080820210400221004000020c001e8400088400798f001682000682006d8900518491000065868840100003006082080408041020804208408410000c00018400528300088202080100478101a202000300408101220200014805005982000f8100048110104042084044220884004890910091010000528a40a41000a410010000002cd0d100d1010025000181042020020004000b8108a450b2688485282cd08a3448082209120a5148059a1a201090a40d10110400008108110881224244014a2902904000b3434403440400020882440290403d 0) <<< 466)),((0,8),((expand 12 0x1da7fff010001bbe666010003aae38e380200019ce10000058cf83e0f83030003873fe01fe01fe03f80fe03f80fe07e070e 0) <<< 713)),((1,8),((expand 31 0x1769d00039238e38e0200018c3c0000058203f03e0f83e0f806017481e003fc03f80fe0060001bbc1e1010003a9fc0fc00200029b7f800100058d3ff003ff0300038707fff8000fffc000fffc001ffe0c0001aafc00010001aaff0000019c33000003921c71c70200018c0f000005820ff01fc07f03f03f03f03f07c1f07c1f0f 0) <<< 715)),((2,8),((expand 49 0x19c00039380380100028cc000000584e0003e020003820000003f800003f0070002bb1e60010003ab0fc70100049a07f8780200058d03ff07c003000685e07e0100c381fffc07f00300019a00a093330000b78c00038638e38e02000184c00fe03f03f03e0f83e0f83c0b00019b83c30100039101f81f810300028bff000005837fe007fe0300038101fff8003ffc05000192e000010001923fff0100018b733301000385f1c71c710300018407f03f03f07c1f07c1f009 0) <<< 719)),((3,8),((expand 57 0x29b000394800000048cc000000586e00000068203f0010001830004ba1e6060020006a90fc700700300089807f878007804000a8b03ff07c0007c05000c8201ffe07e00007e0600019c00a09700018c30000003863803800200028400003e0003e0003c07005a8100029b03cc0100039201f8e00200048aff0f010005843ffc0fc000007fe0f80800018c004e888000000183c7199902005882c01f81f07c1e1e1e1e08000188004581830000038501f81f81030002833ffc007fe007fe00ff08000187c00001000187ff00000184fc1f07c3c3c3c3c71c71c71c71cc0d 0) <<< 727)),((4,8),((expand 58 0x499000690018b8200088cc000000a8603e0010001890008b81e6060006004000ca40003810fc70070000400109100048207f8780078000006000182000582000a8103ff07c0007c050001c200028c300000038838000004843c000005813e0000018300049a03cc0c0200069101f8e00e03000888ff0f000f03000a810f800100608100018f004e8c000184000001f0001e001e001c01c01c01c0180f00028b03cc0100038601f8e0020004827fe0f80000ff0f0600018600258300f83c3c38e38e333333330a0001841ff803fc03fc07e07e07e07e0f0c00018200000001813e1e1e38e38e66666667ff0a 0) <<< 743)),((5,8),((expand 53 0x895000c94800000108c03c0010001930010b10004821e6060006000000600189b00068500000003810fc70070000400018500088500018100048207f87800780000060001d600048900e08100068838000008843c00000188000895006f81006d81000c8e0e000067830001810004810065840001a800028418000003821e0000001c0400018200048a03cc0c02000685ff0f000f00000001f8e00e0a00018900258500003c00380380303030300a00028303fc3c0007e38007e3800f300b0001840f1c73333ffffc0000001fe03f03f0787878780f0e38cccc0018 0) <<< 775)),((6,8),((expand 49 0x108d0018940380010001a30020a50008850001810004821e60600060000006000189000c8900018300068500000003810fc7007000040001e100e99a00e185000c88380000019000108d007585007185000183000683006d890001b700048418000006821c0000018600088803cc0c000c04000c8201f8e00e00000e06000194000b8338000030000400018100048207e3803800000f3030080001840011823f1c0079807980000e00c0c00b00018101ccff80001f83c3c0e330000b 0) <<< 839)),((7,8),((expand 31 0x3000001cb00108d0001850008850001810004821e606000600000060001890001ff00e3a800019500819400798d0001c0001793180000019000048203cc0c000c00000600019d000b88000f870f3030003004000187001186c000000781798180020001850f000f0600000003cc0003000b 0) <<< 967)),((8,8),((expand 60 0x1886001093000a8b000683000c82010001e28200208600389500509c1a0000018500288d001c890040881400000183001a87001285000e8212202002000181001083000b84000000110802050003810100404010202000104080020000001082002000130001aa00e38a00d78900cf8500ca86040401005e8c00798e000181001485006d89005185006585004482006082004d8140204020810002100700019300068500048200800008000005005981000e8300148400000302000a82808202104002210040000244040004000000029040040016000186000b8100088200104002000781014d228d12042429034404410000411048805208006880800084040040000000000408408840091010000a41001000000d101032 0) <<< 968)),((0,9),(((1 <<< 1524)-1) <<< 1470)),((1,9),((expand 14 0x1bc33000003aa38e38e0200019c3c0000058c3e0f83e0f804000386ff803fc03fc03f80fe03f80fe03f03f00f0001d6f800010001daff00 0) <<< 1472)),((2,9),((expand 23 0x1bc0003ab80380100029cc00000058ee0003e0200038803fc000003f800003f800003f00c0001af0088a700019c660000039271c71c0200018c780000058207f807f01fc07e07e07e07e07c1f07c1f0100001a68000010001aa1fff01 0) <<< 1476))]
def tagListZ3 : List (Tag × ℕ) := [((3,9),((expand 35 0x2bb0003ac800000049cc000000590e000000688f00000078303f8010001b30086a700019c600000039370070100028c78000005837c0007c00300038207f000007e0400019600429100018c660000038671c71c020001841fc07e07e07c1f07c1f0780a000190fe0001000192ff00 0) <<< 1484)),((4,9),((expand 37 0x4b90006ac800000089cc000000a90000003e00301538603000001e400029c6000000394700000048c78000005867c000006827e0000019800429300018c60000003877007010002847e00007c0007c000780800018b001f85980000018301f81f07c1e1e1e1e1c71c71c71c71990f000184f000010001860fff01 0) <<< 1500)),((5,9),((expand 35 0x8b5000ca201748800109201738800149003e0010001f0000499006b8100069470000008890061810001820060820001b400028c6000000388700000048478000005817c00000193002d8100018381000003811f0001e001e001c01c08000186800000003e0f0f0e38e38cccccccc0000f000181ff00 0) <<< 1532)),((6,9),((expand 31 0x10ad00189601759400209c03c0010001820001ff000895006d85000c8f0067830001850065850001be00048c60000006887000000884780000018f001f8a000283800000038201e0000001c005000185000e820f000e00e00c0c0c0c0800018107fffe0007871c66660009 0) <<< 1596)),((7,9),((expand 25 0x209d03000001820177a703000001db0081d600718d000189006d890001ce000885006185000c8870000001a4000483800000068201c001000188000d840e00000c000c050001830fe07198000007006060000a 0) <<< 1724)),((8,9),((expand 13 0x3000001fb0079f60001ea0062890001b2002d8300018c000c880c0000018400058131800180000000006008 0) <<< 1980)),((9,9),((expand 29 0x10000018d0020a9001499000c8e000787000482100400010000050001bc0079b700619500518d0047870041850402000200040001ab000c8d00088800058200498200468108080100019200068500048340800800008000060001870003811482208000420200200000000004100400040012 0) <<< 1981))]
def tagList : List (Tag × ℕ) := tagListZ0 ++ tagListZ1 ++ tagListZ2 ++ tagListZ3
def geo : Atlas := ⟨baseList.toArray,tagList.toArray⟩
def balance (p : ℕ) (i : Fin 10) : ℤ := (((p >>> (6*i.val)) &&& 63 : ℕ) : ℤ)-32
def plane0 : Rect := ⟨0,balance 0x820820820820821,balance 0x820820820820821,0,(expand 42 0x1d50001ff0001ff0055971ff80703030035813f00000f873f00001784c00000018500fa8400018500f28500018d00898c00018d00798d0001b400978d000f81007084001784f000001f8b0700000185003a84f80000018d002a8b1ffffff0000ffc038108000f870000001f03001c81e000000189001c8300000000ffffff800008000183e07fe01c0ffffff80007fe01c0ff0d 0),((expand 22 0x7ff81f3030035810f00000f870f00001784fc00001f8b0700002f8cfe00003e9b0100005e9b8000000191006ba73f000001bbf000010001faff00 0 <<< 2))⟩
def plane1 : Rect := ⟨0,balance 0x81f820820820861,balance 0x820820820820820,1,(expand 44 0x1ad0147a7060006060300088806000001810018890e00e3020006850e000001810010851e1f010004820000001e03000a8300003e0003e005000681001fe03ffffe00007e07090002bccf000003aae81c7fc003000498ec03c3ffc00400058bee007c1fffc005000682feffbfbfefdfdfffef8001fc07ffffef000fc0ffffc0150001a57fff01000181000c890001820008840000000103000581000fe00007e0000000030900019c18000003927d03803803000289bfdfbfdf0003fde001f80001fdc00f8000f8000f8000fd80780019 0),((expand 43 0x22ec40001e200da890001b40001ff00d9848007ffff8104000f8300128b0f00001f82f00000018a00f28900018300ec830001ea009788000f8300128b0300001f82fc00000184001e8e0100000183003482fe00000183001c88c003ffffc0fffe7f07000f83001283000f850700000181f80001000184001c81fffe001ffffe050007813f9e07fff3ffe001ffffe07fff3fffffffc0000013 0 <<< 2))⟩
def plane2 : Rect := ⟨0,balance 0x860820821861861,balance 0x820820821861862,1,((expand 98 0x16a8a014983000184021f827c003c3ffc01c70600018a022e8c01f0813e0000001e001e1ffe080001a200188338ff8fff03000684038000038038ff060010820787ff020004810780010008830f800100018b00408833f3fff30300088400108e00a7823033010008830010813033010004823000006c84004084000683000c88002883f100000683071ff1ffff04007083fe00000185000885000f8400438100f0fff003000182001b8c0f0000018600a08400ab87f033f3fff0078ff80007fffffc0c00a583000182012c81f0000070071f0500018e00f28a3800000682780000018800208506067e067e7f05000883007991003982000682006d8a000181006982006589006083007c82ff000054820ffffffc7ffffc000c0cfc00000e000003807f3f130009851c0000018300378506067e020004820600002684e01e1ffe1fffffffc0000e00e3fe00e3fe3ffffe13000181007ffffff80001ff070013841800000f83181ff87ff80400178403ffe07fffff80787fff000038038ff80f0001833ffffc03f80001f0000000c0000c 0 <<< 2)),(expand 68 0x186000b81000882bbfbfffbfffffff9f3df3bdff377f7fff2df7ff7fffff177f7fff7fffffff7df1f019d86f96fbffbffff0501af82018981fffffffe3e3cf8e79ef8ce779deff899b9bbf9120004810008862efeff020004815beffefffffe0002022e022e2efe0d0006836efefffe0020960965be0965be5beffe0f000481dfffffffc3e1e3e1c78f3e18e39e39e7be118ce339de339de77bfe0226266e266e6efe2200048100088400108e00b28400088645c5df020004810040004045c005003081cb7dffdfff04000683000c88008284000683cddfdfffc00000400412c00412c12cb70f000481000885006081000481c673bcef7fc0004044c044c4cd0c00058207c0108c2319c2319c673b0a00018100c083defeffeffffffffffc1f0787c1c3c3c7c1870e3c38f1e7c017000b81e2efefffe3c000673bc4cdcddfc12cb7cb7dffc045c5dfc5dfdfffcf3bcddfcb7dff21000481bbfbfff87871e000000118ce339de0226266e266e6efe0020960965be0965be5beffe0002022e022e2ef2900048100088500798e2596f96fbf04000682006d8a99b9bbf80300048100658546338ce7780400608200018208b8bbf8700008c670113133700104b04b2df000101170117177f1c67133704b2df0117177f39b96f8bbfbbeffff078387830e1c7800350004810808b802000d812022e31304b011732c5dbe0e0c38000000021184633800080898089899b80000080082580082582596f8002a000f81000108080080008820244060000084600020226000002002096000000020002022e18460226025000381040100010004 0)⟩
def plane3 : Rect := ⟨0,balance 0x820820821861861,balance 0x820820821861861,0,(expand 103 0x193022883000187022e81020186019d84000c8401af83004b890700019982ff0001ae840008867fffff0200048106067e067e7ffe06001885000683019682e3fe3ffffe04002089012982fe0000b08cfe0000c38b00088400108e00b284000886cfcfff020004820000c000c0cf05003085000683000c8800828400068301c01c7fc01c7fc7ffff0900408700088500018100048203c3ffc3ffff05002091010000018200c083c00000018d000b89ff00009385c0cfcfffcf04000682c700002583c00301001181e7000004816067e067e7ff05001c84e00e3fe3ffffe306005b84e100000881e000001f0300608519f901000886007989003886000683006d870020867f00006584001084006084004181000183001082f900000b83000f81ff000046813033f033f304000e8119f9fffff000fffff0fffffff0071ff10f00048118001819f804001c8338038ff8038ff806001082787ff87f030008821ff033fffcfffffffff80000003f0d000b81000f82fc1f000f00000700000003f878038001f8e07cffe0000fffe001e1ffe00000e00e3fe000000060006067ffffe1ff2d 0),(expand 97 0x18d022e81f3ffffff03021f84000001f000f0fff0071f0900108119f9fff9ff04019d86038ff8ffff0401af837800787ff8040181810001840020827fff01000481000885067e7ffe03000481060006067e04001881e3fe3fff03000684e3fe010003810e00000e821e001e1ffe0401ee810008843e0000018400908b00c783cfcf0100088400108e00b28400088600a6820008810030861c7fc7ff03000682000c890082850100000c82010000208803c003c3ff04000881001084030000108b07c00100019900598efc00000c81cfffffffc01e3fe707000182000003c00001c01c7fc000c0cfc0cfcfffc0ff12001c836067e067e7ff0500e7820000600200e38200e000000300d382000000010300898c1819f819f9ff0500088300798900698538000038038f05006d83000c88780000018c0052943033f03ffffff1fffff033f3fff000003819f80e7fff15004581700001001f8b1819f8020004821800000884380000329b30000c1e03001081607fe1ffe00e3fe0006067e00b00019b1f000f00000700000003000a 0)⟩
def plane4 : Rect := ⟨0,balance 0x820820860820821,balance 0x81f7e0820821861,1,((expand 76 0x2c585001e96fc3fc3c03f040001d400249207800787f8000787f807f8780b0100940c0000003ff8070600048100088500108c00b28600088401f8e00e000070003033f033f3ffc033f3ffc3ffcfcc0016009483000c8801000009827e071f8e0300098271f8e07e0300708200019300208801f0001f07ff05004a8200d486000301000b8700070100ae860ff87ffffff87ffe00ffc01f0b000b8101f8e0020014820e071f81f8e003ffcfcc0fcc0c0c00858201238100b8988000007800787f87070095877ff9f981f981800001080008857ff9f98003000481000006067e067e7ff8080009820fc0e3f103000981e3f03f1c0e3f1c0fc0080001820017893e00000a8500000001f004002a8603f1f981ffff8006000b8281c7e002006a820000007e381f81c7e00cfcfff0fff3f30f005683fe00000190001185fffe1fe1e001e000001f09004784381cfff03ffffe007f08000b82fc703802001281038fc0fc7038001819f819f9ffe00d00018200f80000001c7e0000c0cfc0003f0067e1fff8f000007c001700018301fff803e1ff05 0 <<< 2)),(expand 72 0x1386c00ffff1fffff00030330900018d01548519f9f90200048119f801019d81000001000387ff8f01000284fe03f81ffff83fff83fff87f0b00028106067e0200088606067e020004820600000183000394e30000048b1e1f01000585cfe7efe00000fe00007e07fffe0003e00f0004b9c0cf010006a7006182010000089803c003c303000a8b07c0007c1f04000c82000fc0000fc0ff06001b81fe7f9f9fe7cfcfdfe79f3efcfbf7ff0e00b785000f8160606000fc1f07c3c3c3c3c71c71c71c71c0000000c000c0ccff0003ffc01c7f1f0004826000008e840003870e000100028407e0003e0003e00107004981190000029a1800000393380000048b78000005860006820100005d829fcf9fcf3e7d050001840fff010001a3002ea40ffc03813f3cf806000187001e9a1c00000199480001 0)⟩
def plane5 : Rect := ⟨0,balance 0x820820860861861,balance 0x820820820861861,1,(expand 102 0x984f07f01000188000484f300000682f100013a871819f819f904019d83010e81fc703f038f0401af837f8780780301bd810f83ff000301ce8106067e067e7ffe0000070900088606067e0200048200000006030032823f1c0e3f1c0fc0e3070009811fe1e01e00000e00e3f000e3f03f1c0e0004811e001e1fe004001682003e0003e00401128100b0820100001e8200d682c0cf01000883001091c000c0cf0300088100108501718dc7e381f81c7f05000682000c830012841c7e001c7e07e38107000981000001c00001c01c7e0800188103c3fc03fc3c05000883003e8103c30100048103c00100cf8507c0007c1f04000a810700010d8600018200198300798cffe039fffc04000b83c7ffffcfff04000181000482ffc3ffffffc01c7fc7ffffc0cfcf0d008581606701000482600000018100f28403e0000001e001e1fe000000e00e3f000e3f1100d981005a8218001819f80400088100e98500798c038fc0fc703805000681006d8b7800787f8004006581000a85006088ff000032871fffff07ffff00f0fff000007e071ff0003033f0003c33fffff0fff0071ff033f033f07f8ff9f9fffffe0f2a00598c38000038038fc00600068278000001860006810ffffff003e1fe1e01e0000003f1c0e0000000600007987f83fe01e001c0e0006018600f007030301c03f80000001fff2f00019207803800180005 0),(expand 107 0x186000f81f0071f0200e584f033f3fff304000682fff101013988f900000481019d84000c8301af84ffff0101e282019c85fe00070201d381000481000885067e7ffe03000481060006067e040032853f000006840e00e3fe00e3fe3fff08001a840004811e1ffe1fffff0500a588fe00000982010001088300c481cfcfff0200088400108f00b28300088600a68200088100648ac700000682000c8800828400068401c00001c01c7f0600348600048100088400608200048103c003c3ff0400018c00139000d285000183002784ffffff02000f81004083ffffc3ffffffc01c7fc7ffffc000c0cfc0cfcfffff1400848167e70100048160006067e004001983e00e3fe00e3fe306000d8201e1ffe1ff0400d9831fffff020021811819f819f904000883001081007985003287038ff802000681006d86001a85787ff87f030065880060860009811f00006f813fff8ff819fffe7fffffffff0b0059861819ffffff07fff000f0fff0000070071ff000000030003033ffc01a000482180000198538000038038f05000d837800787f0300178500001f0f0070003f1c0f9ffe00001ffff81000098400007f80030006830001810fe07e0003e0000001e0000a 0)⟩
def plane6 : Rect := ⟨0,balance 0x82082081f7df7e0,balance 0x81f7df7e0820820,1,((expand 87 0x10001988101958140000000e1021c4201c8808001d20800800001e88080008000000186011c000481100000003c3c30800010f318862100f664644064404000fda690690400690400400000ff747440744040002a0004810008851d101000030004811a41001000003fffdfdd1fdd1d100d000683191010003ffdf69f69a41f69a41a41000f000481043ee731cc621cc62188403fdd9d991d99191012000c81c3e1c3e3870c200600408500088500108e00b28400088500a68100048103fffffff3fff3f3030800a188000c89008283000684ffe3fe3803fe380380000900208700088400108200048103ffc3c003c0000007000189006984003c840007830054833e10078400000384070022870c432203482003a2020800098103f303000304000d820300000185009381000481f9f981f981800106000c83ff1c01c00001c00600088401e00100608b00048100088500798b0018847000000682006d89001082000481006585000182006082000188002784f0000000ff8e00e00000fffcfcc0fcc0c0000398ecc8fb4d20fee8e8800000001f002e837e606002000481fffe7ffe7e6005000c81fffc7fc7007fc70070080008817ff8780078040005817c00000183ffe0787fc7ffe071f83000001f0001ffe1e001fffff1ff1c01fffffff9fff9f98007b9fdd9ffdf69fffdfdd0000e00fcc000300033000381c03fefffefff050001840fe7fffffcff05 0) <<< 68),(expand 74 0x1810173810f00023d81f9fffffff9f3df3bdff377f7fff2df7ff7fffff033f3fff3fffffff7c1f0fff1ffff21000481f96fbffbfffff8001819f819f9ff0d01af820189817ffffffe3e3cf8e79ef8ce779deff899b9bbf912000481000885067e7ffe030004815beffefffffe000000060006067e0d0006836efefffe0020960965be0965be5beffe0f000481dfffffffc3e1e3e1c78f3e18e39e39e7be118ce339de339de77bfe0226266e266e6efe2200048100088400108e45c5dfc5dfdfff0600088645c5df0200048140004045c00400b982cb7dffdfff04000683000c88008284000683400412c00412c12cb708008981cddfdf02000481000885006081000481c673bcef7fe0004044c044c4cd0c0005821efeffe7fffffffffe1f8787e1c3c3c7e1870e3c38f1e7e10c31c31c73c31c73c73cf7e0108c2319c2319c673b2c00be8167e7ffe3c73c673bc4cdcddfc12cb7cb7dffc000c0cfc0cfcfffcf000003c01c7f20000481bbfbfff87871e18e39e118ce339de0226266e266e6efe0020960965be0965be5beffe000000060006067e02a00048100088500798e2596f96fbf04000683f800006d8899b9bbfc03000481b8000065843846338ce77c05006081039b96f819fbbe7fff87c387c30e1c7c218638638e7c1500688100558208b8bbf870c708c670113133700104b04b2df000000030003033f1c01b000481000808b803005581000000031304b000332c0d9f0f0c3c21863c021184633c00080898089899bc0000080082580082582596fc2a00328308080080000820040870870084700020227000002002097000000020002022e18020000b818601800180000106000182804400000840400007 0)⟩
def plane7 : Rect := ⟨0,balance 0x82082081f7df7e0,balance 0x81f7df7e0820820,0,((expand 78 0x420200200022080910900038100000003870871080722020007482002000007a20200020000000618060006001f000481019d85a410010000030501af83910100030301bd8140000000f0f0c3c61843cc621884030e0004810008857440400003000481690400400000ffff7f747f7474400d00068364404000fff7da7da6907da6906904000f0004810000001f0f870f8e1c30f9c718718610fb9cc731887318862100ff767664766464402100c38200088400108e00b284000885ee8e880f03000481ffefffefee8f050030810d2080080004000682000c890082830006830c8808001fffffeffefb4ffefb4fb4d20f10006c810008840060810e6310c4201fffefeecfeececc8feececc8e11000581021ffbdcf7398f7398e6310f0b000182001482f87e1e1f8f0f0e1f9e3c70f1c386100e00ac820840400403000b81440400070000e6310ecc8c880fb4d20d20800fee8e880e8808000c310c880d208020000481f74744070300e381d1010001e1e380000007b9cc731887f767664766464407ff7da7da6907da69069040072200048100088500798df69a41a4100105000682006d8ad991910103000481006585ee731cc62104006083000181191a41d1011040003e1f1e1f3c78e0000f000b81fdd1d101e0003dce63fbb3b323ffbed3ed3483fffbfba3fba3a2038e63b323ed348321000481fdfdd102000d81f7f7473b3ed3fba334e8907c7cf0000001ff7b9ee731fffdfdd9fdd9d991fffffdffdf69ffdf69f69a41ff2a000f81f7f7479ee7f76706000781ffbdfdffdfffddf7f6e3e0007fdee7fff7f767fffff7ff7da7ff19000381feffbfffbfff05000189ff00 0 <<< 2)),((expand 83 0x18403ff01004d8ff7c0007c003c3ffc01c7fc7ffffc0d00018701b585e3fe00e3fe3fff0601f0813e0000001e001e1ffe0802158239e70100019b00188338ff8fff03000684038000038038ff060010820787ff02000481078001000a840f0000dc850638e78e79ef800600408633f3fff3ff0400088400108b0020823033f033f3040008830010813033010004823000009a85f2df7ff7ffff05000682000c8a4b2df2df7f04000683f1337377f377f7fff80000100104b00104b04b2df014000884f19cef3bdff8001011301131337011313371337377f015000581000000078ff80007fffffc87e1e1f870f0f1f861c38f0e3c79f8430c70c71cf0c71cf1cf3df8042308c6708c6719cef02f001f8df0000070071ff00600088301cf0100948d38000038038ff806000d83007789638e780200208106067e067e7f0500088500798e0965be5beffe05000682006d8a266e6eff030004816e00006584ce118ce339df0500608100000e000003807f21f0e1f0c3871f08618e18e39f140051901c00003d8806067e0031c00500048206000026840043c30f08618f00846118cf000202260226266f0000020020960020960965be1f002a8f1800001784021c21c0211c0008089c0000080082580f00018e210001 0 <<< 2))⟩
def plane8 : Rect := ⟨0,balance 0x7df7df820820821,balance 0x82081f7e081f7e0,1,(expand 86 0x18f016786fffff3020004821bf03f7ffff7ffff0701728c013e8301af83013281fb0001bd81fe7e01f80001f8000f83ff0a005e837f000008867fffff02000481fe0006067e067e7ffe08003e82000684fffffffe0965be5beffe5beffeffff0e0004827e339de77bfe77bfeffffe266e6efe6efeff1100b182c7e3e7e3cf9f7e0600c38500088400108e00a782cfcf01000886cfcfff02000482c000c0cf03009a83002e81000683000c89001981cb7d01000683dfffffffc00412c12cb7c12cb7cb7dff0f000481000885006081000481cef7fdffffc044c4cdc4cdcddf0c00058200000fc2319c673bc673bcef7f0c002a86f807f03f0f8fc3c7c7cfc38f1e7c79f3ef100001857fdfffdfffffcfff0700148507cddfdfffc01c7fc7ffffc00b00019400e68601e001e1ff040001a5001884038ff8ff0300068338000038038ff806008083f8089899b899b9bbf899b9bbf9bbfbff0f00018800a1850ef377f2df7ff033f3fff03f8ff80007fe01fc00078f1500138501337377f0000070071ff00a00018b00138f7800000183003189f8000032810000000ce266e0965be0006067e037007010000683000982226266e00300018200138423011300104b0000000300980b000183800001 0),((expand 79 0x3fffffff987ffe1f070001c6005a840700001a83000e83000c83000181000881000282060000039400048c8000000585011c81000001e38700388100188900108d000c81000181000881001083c000010008823cc0c000fcc0c006000ca10006821f8e00e00000ff0600108d0008840012810ff0f000f004000a86ff00000a8107fe0f8000f805001e82c0fc0000fc040001860125847ff81c0f03000196000f8c00308b6000000387700701000284981fe0007e00007c0007c000780c005e8700558f0798180200068f03f1c01ff1c00500088601fe1e001ffe1e06000581c3fffffffc00001ffff81f800000ffc1f0001f12002a8300258a030000178307803f03e0f83c3c3c3c38e38e38e38e301000018500678207980100038603f1ff02000481e0000001fffffff0cffff03e7ffff01ffff800ffc1fffc01fe1ffe1a0001839f9e1e019e01819fff080003811ffe0703f07c3c3c71c71cc0000003fffffff987ffe1f03ffff83fff87ff87ff8ff8210001810ffffffe7c0005 0 <<< 6))⟩
def plane9 : Rect := ⟨0,balance 0x82082081f7df7e0,balance 0x82082081f7df7e0,0,((expand 69 0x4000000002020020000208010b0195820061800200078170871080722020007482002000007a20201002138110000004811a41001000003fdd1d101d1010000d01af820f0f0c3c61843cc62188403d991910191010003f1301208144040002000886440400020004810690400400000ffff7f747f74744070e00068380000001f0f870f8e1c30f9c718718610fb9cc731887318862100ff767664766464407664644064404000fff7da7da6907da690690403500048100088500108de880800003000481000885fee8e88003000481fefee802003181d20800800001ff06000683000c89008283000683c8808001fffffeffefb4ffefb4fb4d200f000481000885006081000481e6310c4201fffefeecfeececc80c0005820f87e1e1f8f0f0e1f9e3c70f1c3861fbcf38f38e30f38e30e30c21ffbdcf7398f7398e6310240008838404010001840004826000000070e30e6310ecc8c880fb4d20d20800fcc0c000c00000190004817e6060000300ee81981800180000001e1e3879c7187b9cc731887f767664766464407ff7da7da6907da6906904002500088600798d69a41a410004000683006d8add9d991d991910060065861ee731cc62040060820000003191a4180011000003e1f1e1f3c78e1f79e71e71c6170004829818001e3ce3dce63fbb3b323ffbed3ed3483fff3f303f3030003800001c00048173b3ed3f30334c0807c7cf1f79e71ff7b9ee731fffdfdd9fdd9d991fffffdffdf69ffdf69f69a41fffffff9fff9f981f2f000181ef83ffc3ffffe000000003dfdffdfff9df7e6c3e7de7fdee7fff7f767fffff7ff7da7ffffffe7ffe7e60780078007fc700300001890fff01 0 <<< 6)),((expand 77 0x2100019b870000187087108072202000748200200e019883019481070f0c3c61843cc62188403d991910191010003f69a41a41001a41001000003f98180022000181000481000886060000020004810690400400000fffe7e607e606000d000683f0f870f8e1c30f9c718718610fb9cc731887318862100ff767664766464407664644064404000fff7da7da6907da690690403100018100048100088500108ec0000002000481000885fcc0c00003000481d20800800001fffffffcfffcfcc00d000683000c89fb4d20d2080005000683c8808001fffffeffefb4ffefb4fb4d200f000481000885ecc8c88003000481e6310c4201fffefeecfeececc80c0005820f87e1e1f8f0f0e1f9e3c70f1c3861fbcf38f38e30f38e30e30c21ffbdcf7398f7398e631024000187001f93e000000884e3000001910003817fc700700004001084780000088279c71802000192007691000683006d880010820004810065840010830060821f79e71e71c60500018e001f903ce000003c0000003fe380380b00018d004981ffff1ff1c01ff1c007000881fe1e001e030008821f79e71f03000a850380010001870021881e1ff000001c0000007de7c0007ff878007ffffc7fc715000187f0000100018303f9ffffff3fff06 0) <<< 150)⟩
def plane10 : Rect := ⟨0,balance 0x820820860861861,balance 0x820820820861861,0,(expand 106 0x191000484f300000682f100000186000885019b8119f9ff02000c8301af8300088201bd81000188001083ff86010010877f0000048106067e067e7ffe0600188100098100068100000e00e3fe00e3fe3fffffc00c001a82000481e01e1ffe1fffff06000b86fe0f0100c58d000481cf30f0cff0cfcfff0700208d00a583cf0000088500a681000482c000c0cf03003086c700000683000c82c7e381f81c7ff80600828200068401c00001c01c7f0600df81c000000181000481000885006081000481c3fc3c03fc03c3ff07000182000582000a81fe007c1fffc10500019a010885c7ffffcfff040001810004821c7fc7ffffc0cfcf07008981c300002e83f867e7020008826067e067e704000c810000e00e3ffc0e3fe308000d81fe01e1ffe104000581e000006185f9e61e19fe19050010861819f819f904007983001883ff038ff803007382000038038ff805006d847fffff02006981ff0000658500968100608200018700568400f0fff000007e071ff0003033f0003c33fffff0fff0071ff033f033ffff8ff9f920002e8319e61e19030008811800181903000c81000038fc703f038f07004a81ffffffc00f83fff87f87807f80787f0e0029810f878038001f8e07cfffe00ff00001f80000003c07801c00060000003fffffffffe1fe1e01e0000003f1c0e0000000600007987ffffe01e001c0e00060187f0f0070303f1ccf45 0),(expand 85 0x15c847f00003f88000881f033f3fff3040090820ffffffff104022e811819f819f9fff806019d8300198138000038038f05000682780001ce8c06067e067e7ffe0000070900088302468106060100048206000032850e00e3020006850e00000c881e00000187004c8cfe0000b082010000d28900088300109000b68200088100108500308d01c00001c01c7f06000c82007a89010000349403000001a5002e8800018400bf81004a8c01ffffe7ffe039fffc0800328760006067e03ffc000003ffffffc01c7fc7ffffc000c0cfc0cfcfffc01b00f28900018e00d985005a8218001819f804000888180000108c38000001860060a71fffffff03000f847f8ff819f800060f07000185000881f0fff0000070071ff0000000300030330f000781180fff0200019a0019881ffff802000b830f00700030040001810008840000600200068300078201e0010001817e0001 0)⟩
def plane11 : Rect := ⟨0,balance 0x8218618207df7e0,balance 0x820820820820860,1,((expand 55 0x22e8401c78c7800478000000802018501fd81000001f9818005000a8178f8e3e71c63ee701c0023fdc1c001c0000001ff1c01c000170001810004810008866000000200048100007ffe7e607e60600009001681000683000d81700000007ffffc7fc7007fc70b0004810f8fc78fcf1e38fde79c79c718ffdee7b9c07b9c070008ffff7f707f7070001e00018500389400208d00108501508203330300030001fd000b88002e870fcc0c000c04001f860f000015850600000481ffe7e607e606000600198907ff878007800000070800768107000001e1001c82000101000b83004a81000a8103fff3f303f30306000c813e0003ffc3c00380070001980029951f07ff87000007ffe7e6003c0003f3000010000193ff9fffe0c00005000481c7fffffffc1fe3f1ffffffff8fc007ffffc7e3803fffffff17 0) <<< 218),(expand 50 0x3033fff80fc00007fe7fff0a022e8a021a8170071f02029c81f0000215811819ffffc0040004821800022e8501209c0600060603000888060001d88cfe000001dc0001ff00379be0007f0200168b00b884c0000001900001ff00978c0f00001981002e830f0000598e07f000fffff005000188005182000194003e840ffc0387030010811f00001981002a831f0000018a000d817fe01c3fe001ffffe00800058100000000f80400018303e1ffe01c3f8000000007fe01c3ff0e 0)⟩
def plane12 : Rect := ⟨0,balance 0x821820820820820,balance 0x820820820820820,1,((expand 62 0x1b10114a71f0000018d00108d0001850008850001810004821f98180018000006000189000c89000183000683000c8203f1c01c00001c0600018500088500018100048201fe1e001e000006000182000582000981ffc1f0001f04009a833fe01fffe0003fff01fc0000007ff81f80001f120001a000ef87000195008994005c8c00798d006984000682006d8900018100698200658300158203e0010060823fc07ffe000fff03f00009000189004e86f8000001890042870300002d8400088103f303000304001d817e38038000038006003d8101fc0fff001ff83e00003fc3c0030d000182002581f000000183001f81018fc07fcfe003c7e3f303ffff00000f87f80fc7007e6060007fffffffffc0000000003f07fe00ff0f0001f8e00e00000fcc0c000c0000000f38 0) <<< 713),((expand 45 0x22eb60001810172970001890001ff0001ff00f08d0f000035811f00000f871f00001784e00000018500fa8400018500f28500018d00898c0001db009786000f81007084001784f800001f8b0300000185003a84fc0000018d002a8b0ffffff80007fe000008000f870f00000183f00001000189001c83c00001000b828000010001823ff00007fffffc0003ff00007fff0d 0 <<< 17))⟩
def plane13 : Rect := ⟨0,balance 0x820820860861861,balance 0x820820821861860,1,(expand 94 0x983f0078f02000188000481000007fe00ff0f00f1f8e07e071ff3ffffff11000886f9ffffff03019981fc703f038f0401af837f8780780301bd810f83ff000300018300108f7fffff020004813f1c0e3f1c0fc0e3fe0006067e067e7ffe100009811fe1e01e00000e00e3f000e3f03f1c0e0004811e001e1fe0040016823e0003e00300018a0020a100a583cf0000088500a281000482c000c0cf03003081c7e381f81c7f05000682000c890082841c7e01000981000001c00001c01c7e0800188103c3fc03fc3c0500088500608100048103c00100878507c0007c1f04011781070000018a00b893e03ffffc03000182ffffffc7ffffcfffcfff09000482000007c003c3fc001c7e07e381c0cfcfff10000887e00e3f000e3f03f1c0e0006067e067e7ff1000ca8103e0000001e001e1070001830010870081871819f819f9ff05007186038fc0fc703805000681006d8b7800787f800400658100418500018100598f3ff0fff0071ff033f033f0078fc1f9fffffe3f12000481f0000070071f80003033f00a00018200088838000038038fc000000018001819f80e0006827800003d8f7030301ccffe05000f816000000f8103e001e003000481e00000006004000f8b300000018f1800060f0004 0),(expand 59 0x177850f000001dc0001ff0001ff014e88000185000f81000003c01c7f05000981c0cfcfffcf04000682c700000181008f85e700000481006067e067e7ff06000c83e00e3fe3ffffe306006e840000010200df81f8001fff0300608319f901000886007989003286000683006d8a0023837f000065890060840009820700006f81ff0000278470003033ffffff06004082071ff1fffff0003033f033f3ffffc00e000481f00000018219f9ff0200048118001819f80400198338038ff8038ff806000d82787ff87f030015837fff1ff033fffcfffffe0007fffff80e002a86f878038001f8e07cfffffe0fffe001e1ffe00000e00e3fe000000060006067ff8020000186fc0001 0)⟩
def plane14 : Rect := ⟨0,balance 0x82082081f7df820,balance 0x82082081f7df820,0,(expand 70 0x31898000001980060f0800b08438e23811030017841e3c63c4623c8818113d2080180104bc0f000181000481019d840e90400c00825f0601af8207c7c71f18e31f3188e2311f6646440e440c089f13005e83800000088680000002000481a41003002097fff9f981f98180010d00068391030227ffdf69f69a41f69a41a410030f000481fc7e3c7e38f1c7e71c63c638c7ee731cc623cc62388c47fdd9d991d99191031e00018100048100088400108e00b284000886303000020004823fffffff3fff3f3007000183000683000c89012782380000068372206044fffffe3fe3803fe3803800000f006c810008843b3232207f04000481798c471188ffffbfbb3fbb3b320c000581230300200002000003e3f8f8fe3c7c78fe78f1c7c71e38fef3ce3ce38c7ce38c78c718ffef73dce63dce6398c47d2d000b8278c798c47b3232207ed3483482007f3030003000000031c4722040001b00ef811800000481e6060006000000078f8e3e71c63ee731cc623fdd9d991d9919103ffdf69f69a41f69a41a41003fff9f981f9818002d00088500798dda690690400f050006836646440ffffff7ff7da7ff7da7da69070f000481006585b9cc73188f0400608200000c6400060004000000f8fc78fcf1e38fde79c79c718f17005785e60600078f38f7398feececc8ff8e00e00000fffcfcc0fcc0c000e1a000481001cece00fcc0c030001f1f3c7de79c7fdee7b9cc7fff7f767f7676647ffffc7fc7007fc7007000007ffffffe7ffe7e60730002984f7f7fc7ffe771f830f9f79ff7b9fffdfdd9fffff1ff1c01fffffff9fff9f981e001e21000183fbe0fff0000400018903ff01 0),((expand 70 0x1c71010017840600000f820f1e31e2311e440c089809001084019d86020d882206044f0301bd8103e3e38f8c718f98c471188f0b021784000885020b81000481fffcfcc0fcc0c000070001830006850000000381c8818113ff8e00e000080004811e3f1e3f1c78e3f38e31e31c63f7398e6311e6311c4623feececc8ecc8c8811e0001f1018e890186850182810220002208c41ffe1e00090036810200001f851e3e3c600000e2038f1c7f79e71e71c63e71c63c638c7f1600bc8811810100af851f981800180000001882200a001f820c0000000e3c63cc623d9919103c0d0004810fffcfcc0fcc0c0007007d82c7c71f38e31f7398e6311feececc8ecc8c881ff8e00e00000e18002081000481000886f303000200048103fffffff3fff3f30308005e82000684b3232207ffffe3fe3803fe380380000e0004817c7e3c7e78f1c7ef3ce3ce38c7fef73dce63dce6398c47fffbfbb3fbb3b3231e00018200259c079c0000078005000195004186ffc3c00200088103ef3ce3e004000197001b880fbcf8000fff0f0600098403c0010001871e00010001830f3ffff1e7ff05 0) <<< 145)⟩
def plane15 : Rect := ⟨0,balance 0x7e0820820820820,balance 0x81f7df7e186181f,1,(expand 50 0x22e9f002585f800000195027281022e900001b100ec810066a2c0000001bb0fcf010001e7008e9101ffffffe1fffffc07000b88c00000018100a987002585e00000018b00938a1f0000338f980000019b0199010001af00978cf800006581000b87f03f01000181004a860f0000019d002a94e000fffffff0fffffe080001857fff0100018f001c8307ffffff87ffff060001840008827fffff020001810180001ff00005 0),((expand 69 0xfe7fff9f0302288100019c0001ff00408c00018303000008830010910300030303000888030000918c000383000681000c8c380380020006853800005d8800028500088500028100048103c00100018300058a0000003e0003e00600038701ffffffc00ff803fc000003f800003f800003f0130001cf00108106066606666605000886660000bb840600000182000c8101c71c71030006841c00001c01c70500018100000001810004820000007800787806000581f807f01fc07e07e07e07e0001f07c1f07c10002784000b841fffff020016820fffffff0071ff1fffff0003033f033f3f10002e83819f9f0200048100018001819f05000c8100038038ff8038ff8f08000881800787ff87040005818300000183f1ff033fffcfff06000b81000f810fc1f000f00000700000003f878038001f8e07cfffffe0fffe001e1ffe00000e00e3fe000000060006067ffffe1ffe2e 0 <<< 4))⟩
def plane16 : Rect := ⟨0,balance 0x860820821861860,balance 0x8208208218618a1,0,((expand 71 0xfffffc7ffe7f1f83070001a30001ff00208630333033330400088300109130003033030008883000000192002ca703c0010001ba013584c0000003fc000003f808000d81e3fe7f02000b83009485fffc00001c01c7fc000c0cfc0cfc0d00a482067e7ffffc0005000481060006067e0400e3820003810e0000e683004a83fe1f01002a8101819f819f9ffffffffe0000010c00088600798d0018828f00000682006d8a00018100048100658500018a005888f803819ff8e705000b821fffff02003f81000000030003033f070051830fffffff03006f8101819fff03000481018001006485f80787ff87fffffff000038038ff8038ff8fff12000183002a8207fff0000003f000c108000f830007fffe1ffe05002983e01e1fffc0000e00e3fe09000181001c828780000003000b810fffff00fe0000700700018207800000ff800006 0 <<< 4)),(expand 80 0x186000b81000882bbfbfffbfffffff8000003dff000f0fff0071ff1fffff177f7fff7fffffff01f1f019d867800787ff8000038038ff8038ff8ffff0f01a1810781ef02003a82fffffffe003c050004810008862efeff02000481e3fe3ffffe0002022e022e2efe0c000684e3fe010003810e000010831e1f01000481000d861e0001e07bfe05006a88cfcfffcfffffffc001e000078f0c00088400108fc0cfc0cfcfff05000887c000c0cf0300148100158501c00001c01c7e06000c870028840100004e9503c003c30300088703c0010001a1010c96defeffeffffffffffc08000b81e2efefffe3c03c673bc4cdcddfc12cb7cb7dffc045c5dfc5dfdfffcf3bcddfcb7dff2100048122e2ef0200e381bbfbfff87871e00001e118ce339de0226266e266e6efe0020960965be0965be5beffe02200048100088400798b0069812596f96fbf04000683080082580082582596f80900518199b90100048178021184633846338ce77800080898089899b812002882000038bbf80effff078387830e1c780e000b817000101170117177f0067133704b2df00f001f8b08b8bbf8030004813800000008000808b808000189002a8f0000001170005c3e07000b8120002022e0046022600209600b00018a000982000080002040050004820003810100010003 0)⟩
def plane17 : Rect := ⟨0,balance 0x8218618207df7e0,balance 0x820820820820860,0,((expand 68 0x110000af851882200200ac8a0e3c63c0023c0000001c0902018501fd810fcc0c000300e7850ff8e00e0300dd8203c7c71f38e31f7380e0011fee0e0d005e8400088500108100048203fff3f303f303000700b88200068480000003ffffe3fe3803fe380380000e0004817c7e3c7e78f1c7ef3ce3ce38c7fef73dce03dce0380047fffbfb83fb8380031e00018500088500108c002082000481000884001081180000048119999998199818000700019a00338f0000000e0300318900108200048107878780078000000700288f03e001000183000783380000078278800100018c000b81000f81300000003c79c7b9c07f7070007fc7007000007e6060006000000071c0701d0004813f3030000300e3810f8f9e3ef3ce3fef73dce03fffbfb83fb838003ffffe3fe3803fe3803800001e0001b60050a79818001ce0e00c06000f810f9f79ff7b9fffdfdc1fffff1ff1c01fff9f981f9818001e7b9fdc1a0001960029943effbfffbffffe3fff3f303dfdff1f981dc611000193fcffff3e0004000581f90000019307ff01 0) <<< 63),(expand 56 0x70000302000181003a833ff0ff00071f05000189007b85070000bd9038000038038f050018827800787f8004022e8601fff81ffe0400018c01c68f0e00e3020006850e00011f891e1f010004821e00002684fe00005686c000c0cfc01fe01ffffffe00007e07ff811000088100108500208d000195009a850001bc00b9bcfe1e00e0001ff81f3c08000f81002e830000003f030006820100000e817fc0ffffffc0000003c00900e88d003f9b1f00008d9d0001b700538100138e3ff0010001b600088101fff8000007ffffff0800138e7fe0010001a503ff0002 0)⟩
def plane18 : Rect := ⟨0,balance 0x820820820820820,balance 0x8208207e1820820,0,(expand 42 0x22ed40001a70031a700010100cd8200019a0001ff002e9300388401218dfe000021873f0000b88ec003ffffc00400019b00d18be0000001a80060a800928200978b00018300498300018d000481f0000100019800478c0035850f00001081002b881f0000018a000d81f8000000007fffffffe001ffffe00d000186000a8280000000070400018103ff01 0),((expand 78 0x181ff0000198b013088010001b29b01af84000001bd830001910049992800000683145a05a28005a2802800000a0001820004820374340034000006000a863a000001c100978c000682000c8900828300068328028b40028b40b4500009000183000c82000884006082686e806e8680006e868009000184000582006a813bd074000704008b89070000348c03ffff02000f8900168bb4500502001881060000018d007b8437434003400000000145a05a28005a28021000298203000001a100cc82168a01000682006d8a006b81000481006584000b82e800006082000682f400000e833f80010006820a00000f8501a000020016871d00001ba1a00000a2d02d140b0001880039851a02d00000140000c00000f40000077a0e8000000d0dd00dd0d000000005005168005168168a25000f840e80374003000182001b811e83a001a00000a00000003d0d0050001d14068803d001de8000343740000014014521 0 <<< 27))⟩
def plane19 : Rect := ⟨0,balance 0x820820820820820,balance 0x8208218207e0820,0,(expand 49 0x22ea70001ca004097010000018800dd8200018801e2870001ec00628d00548f00019d001784002981011d84001081fe000021833fffc0003f0400b88ec003ffffc0040001df00c18300018800a28200018c008a828000009786004d860ffff00200018d000481f000010001a8000c840f00001081002b841fffe0001f0400018a000d81fffff8000000007fffffffe001ffffe00f000782000001000a8280000000070400018103ff01 0),((expand 71 0x1dfbdfbbddfb76f6ec38145a05a2803000000031301f98b7900000c873f1c01001187ee077d800ef41d06000188001790019e1e600300399038fc0fc7030175903b80001d81df600000e83bd003bd070e000195002ca33033c033c3cc0500019400928d70071f80071f81f80700018a00379477a0e802000581004a81d0001d02004082b00003b03bec05002f8207700100018c00c8870efbbeddbe05168c07002984002a82f8000033823b077a02002c8c19e00100cf87038f01000f8601d8000e83bd0500018a0016900606780200b091000e00e303004e8e3a0003a0ef4005000581760000328c700000c0000003bdbc0b81800b0014880c00003b82010000058100740100358e0600000b870e00000b873a00000d8838c0010001a31ffffffc1e03f0067e1c1f8fc0003c0007e381c0cfcfff0001c0e7ff803fe7f00020 0) <<< 186)⟩
def plane20 : Rect := ⟨0,balance 0x7df7df820820821,balance 0x82081f7e081f7e0,0,(expand 78 0x193000685000482fffffbf7ff7ffff7ffff09020183019d86ff00000a8101af83fbffffff0301bd81fe7e7df80001f9deffbfff0a005e84000885001081000482fe022e2efe2efeff07003e82000684fffffffe0965be5beffe5beffeffff0e000482c7e3e7e3cf9f7e39e7be7beffe339de77bfe77bfeffffe266e6efe6efeff1d00c38500088500108c005082000481000885c5dfdfff03000481c0004045c045c5df07008583000683000c89008283000683c00412c12cb7c12cb7cb7dff0b005781000481000885006081000481cef7fdffffc044c4cdc4cdcddf0c000582fc3f0f8fc3c7c7cfc38f1e7c79f3efc31c73c73cf7c73cf7cf7dffc2319c673bc673bcef7f2400018300b182df00000f8107c000ef7fcddfdfffcb7dffdfffffc0cfcfffcfffffffdf7fdf1900018a000c8103e266e6efe6efefffe00000e00e3fe00e3fe3ff13009a86f80000608119f9ff0200088619f9ff0200048118001819f804003881f96fbffbffff0500068399b9bbf9bbfbfff80082582596f82596f96fbf1200658546338ce778ce779deff8090041840f878f871e3c05000181f00019cef1337377f04b2df2df7ff0003033f033f3fff3cef377f2df7ff177f7fff7bfbff9ff25000188000c8338000038038f05000d82089899b899b9bbf80700018680800800008000400c23011300104b00010117189825800198000cf0e000118ce0226266e0020960965be000000060006067e38ce266e0965be022e2efe7372df033f71c03fe1e0047 0),((expand 57 0x7ffffff0003ff060001c5023f86c00001929b000394e000000489001481000586f8000011820000fc020202811f00003c810001a401978f07981802000ca100068203f1c01c00001f0600108d00088400128101fe1e001e04000a85001683ffc1f0001f0400f0831ffff81f80001f06009d8300018401ff0100019c002da70f000f020001a2006ba03fc3c003030065810001ad007f8b078701000199002c840000003fc03fc30600458a0ffffff8001805003284300000ff03001f837ffffff0003ff000000fff07fff0fff0fff1ff1ff1ff1ff3c018000f8407000001897f03800003 0 <<< 17))⟩
def plane21 : Rect := ⟨0,balance 0x820820820820820,balance 0x8208218207e0820,1,((expand 46 0x22ecb0052860001a0003aa300a787000a830108830001ff00408c00018a0013840020890039831f0000a08700108b7fe00101129500b8980f0000d4850053870001ae0041950053870031840006833fff0100108b1ff80100018d002485000197004086fc000001857ffe0000ff04001a8c3f0000018f001c86000184000c833fff0001ff800500018203fff00003 0 <<< 9)),(expand 67 0xff000031820bd850020022810df77dbb0168a006000481077ef7eef77eddbdbb0e05168168a00c00000012000884002784028b40b45001e60601af8101efefbfbdf7b83bddf77bb8776f6ed86ededd80fc701500108c000183013984a2d02d1400067879070006843eff7eff7dfbee07bef7ef7dee0003a0ef760ef77ddeee001c1dda1ddbdbb6001a1bb61bb7b76000e3f03f1c0a00000a00a2d03200209b000194015881145a05a2800000c0cf00cf0f0b000682000c8600968200828101400002008a8140034376c0034376c376f6ec000001c01c7e001c7e07e3814018001081c1deefbbddc0000003800383bb400383bb43bb7b7614000581074000741deec00600a6813beefb76f8145a3000300037b62d00001740000ff7fdfdff7efefdc07dfbefefbf7dc0000f40f7dec0f7defdefbd2d0004811efdec1deec3bb4376c7e00140145a0f0000001200088400288307dfdf607bef60003a0ef76001c1dda001a1bb600e3f000000a00000a00a2d0067802100108c000000ab8828028b40001819e007000684006d84686ed8000038038fc008006982700070776804000a810e83bd0200608350300000003000000f41d0e0d1c000530003000ef6f02e06068a0140fdfefd80fbf7d80001e81efbd828000f8107d03d0001d000e000d0070a000883000a8428001802002285700000006800003807000581000e810ee33001fa03e80001e8090001a2f0000100019c03ff01 0)⟩
def plane22 : Rect := ⟨0,balance 0x820820820820820,balance 0x82086082081f820,0,(expand 49 0x22ed60001d1007bc80001a70070830001bc001f8b00e181fe001ffffe04000f84c0000049883f00000f82c00001028600019300ec8300de8500a6870001d8009788000f85f0000059880f00000f82fff00100248500018f001286f8000022840700000181002282000fffff0003fffe07000f83001282001087000181e00001000184001c83f8007f020008820000000200018103fff8001fffff8007ffff8001ff0d 0),((expand 57 0x289fbfbefef7defe00741deefc0000037c034376f8000038000178000178145a300032000018e019d8c0066941f000001850124840f00009b8607000044840fb01f7e03000192002ca767800100018e001f9a0e3f0100019701818101e10100298d3e0ffc020001880064811f600000fa03ef0600018800268c0001830fbf7bf003be001e01bc01c01c01c0b81810002d8c0300004a8b00ef82000a8107d00000007c050001870017930c0000018b00198600228c3c0000138507c00100098401f40100188e1f078007000006060001c20028810ffffffffff805000b81ff01f8e0030014817fc383f1f800381cfff007fcfe00000007f038fc1ffe7e60003c7e3f303ffff00000000001f000f0ff0e071f81f8e003ffcfcc0fcc0c35 0) <<< 353)⟩
def plane23 : Rect := ⟨0,balance 0x820820860861861,balance 0x820820821861860,0,(expand 109 0x191000484f300000682fffff102005682fff001000885019b8119f9ff02000c8301af84ff00000f830008830100019981ff0000108f7f00000481fffe0006067e067e7ffe09019d810006840e00e3fe00e3fe3fff080020840004811e1ffe1fffff050010877e0f0100b182fe0000018300209d00a583cf0000088500a681000482c000c0cf03003086c700000682000c8900828300068401c00001c01c7f0600408600048100088400608200048103c003c3ff040020850005820016810fc0007c1fffc106015587c000000190000b83c7ffffcfff04000181000482ffc003ffffc3ffffffc01c7fc7ffffc0cfcf110008866067e067e704000c81e00e3fe00e3fe30600108301e1ffe10300088200d681ffffff0200108e1819f819f904007983001883038ff802000681006d86002085787ff87f030065830010843f00006083004d83000186fffff0fff0071ff033f033ffff8ff9f9ff10000481fff00007fff000f0fff0000070071ff0003033120008851800181903000c810038000038038f060010827800787f030008820f8301002381e00060007f0f0070303f1ccffffffff80f001281600000007f83e006000681000f823fe0000003e0000001e00900018f0f878038001f8e07cf0009 0),((expand 46 0x871f830201738107000001da0001ff0001ff005489ffffc00200a9821f00003f88000881fc0cfcfffc0400908206067e067e7ffe03ffc00003fffffffc0f00f28c0e000006821e0000018600d98101819f819f9fff800001ffff0b00088500798700328503800003803805006d83001a880007010060950001817fff0100018100288107ffff9fff80e70600338801819f80fff000000fffffff0071ff1fffff0003033f033f3fff190004810180010019840300000189001a880ff1ff033f0000c1e000007fffff800e000187078038001800000001ffe00000001e1ffe00000e00e3fe000000060006067e001f 0 <<< 4))⟩
def plane24 : Rect := ⟨0,balance 0x82081f7e081f7df,balance 0x8208208207df7df,0,((expand 71 0x441010001cd004e818001800131040004820008850000008003000481001082c00001800104000381000684004001000381010001001082006001000483006681018001009e81000581900000b0821f30300033199319a64c01980b00048100088500108e051010020001810008860021810b61801800000f3030003a2020000a2020100006820100000c8b21208008030006823482002000000406001f8106c301011e8224cc0c02000884033030003000000032642400240000000210000a8133398260002605000a81019c8320003205001e8219a7448398e66639b3332639e6cd3334c98039cf30330000331800019300a08e0008081803000481a203e6066669998000190001300018001200120006001801001000401000400400c0181010001000000829000482000885000000a2030004812410016c3001e60744014404000c00068401bae6736673cd9a6739e606600000339064000667304c0000660600064c8480004c84800499818000d86006904000904004241033000187000884c0000008840000000c03007c8109090103fff7dfdba0000000000669d120e4190c0918410132202001ce4e90f440cc30245e7ce60ce66199213263682422420967c5050025002022f9e679327a43097d103022f39384b811732c5dbfcdcf3739e600339066730066064c804c849980d869009042409042402416c1e7414401440000a1440000a000a0a3e00000c826007f 0 <<< 16)),((expand 98 0xc432203482003a202000010a0009813f3030003004000a823b323220380400018602289d000001010b89e606000603000886e6060002000481ffffe7ffe7e6070600288400068466464407ffffc7fc7007fc700700000e000481fff7f767f767664707000a820011820700010b877c00004181c00000048100088400108e00b284000886fcfcc00200048201b382005085e000000682000c890082830006848e0001000381f80000c582ecc8c88003000481000884006082000481fffffefffefeec06001483000582000a81fffe0f8000f80500018700bc87fcf8f802002985feececc8ff8e00e00000fffcfcc0fcc0c0000398ecc8fb4d20fee8e880064000602000018c00ac927ff8780078040092899f981f9818040008830010819f98010004829f00000181002883f1c01c02000684ffff1fffff1ff1c007001081dd9d9902000481ffdfffdfdd9f05006584c1f0001f03005b8801f9f00200298103e0003fffbfbb3ffffe3fe3803fffffff3fff3f3000f73fbb3ffbed3fffbfba01d9c01f98240001920011871ffffffe1ffe1e0600018603fbfe3fff000001800009000f81001281fffffe01ff7f05000682fffc01000481c00007fff07fffffff0800019c0fff01 0) <<< 62)⟩
def plane25 : Rect := ⟨0,balance 0x8208608618618a2,balance 0x8208618a08218a2,0,(expand 98 0x1758630330100f481001481ff00000184ffffff07fff0fff0fff1ff1ff1ff1ff30f000881000682fe000002811900000981000382038ff802000482c00f83ffff80787f07005f837f00001084000c8779860100048506067e020012840006873f1c0e00e3fe000007000886fe0ffc1f003e0003e0fffe1fe1e01e001e1f11018182fe0000c38300208c001893cf0f0100088ec000c0cf03000c8101c00001c01c7f06000c8301b68900018d00108d010984ffc003c3fc03fc0003c0000003c003c3ff10000f81070000ef81007c1ff801ff800007080003840fc0ffff03000781c00001fc0704000d8300018200b3813f0000b387ff000004817fffffe007fc03fc03f81c01c01f81c0c0c0f01200088100068160006000678005000982000381e3f000e000040004811fffffe07fffe0ffc00003e1fe00010e001084000c871980010004851800001286000684001c82038e00000038050008857800000881f800787803001a8207ffffffff807f80fe03f80001f81f81f8000f83e01400858c0f0000048103000010883f07c000f00400018c002a9e1fffe070303000cffe0800018e00148d7f0000300300018c01c00002 0),(expand 78 0x803819f8007fff06000b82071ffc02009c82f1f8e07e071ff3cc0c00300030330d000181002e8201bd8301b9813819e1e601e605003f880004847f00000581fff83f02005781060006067f0400088100188400000006030004810e0006067806787980080001930008891e1ffe1f03000a82fe0003e0fffe0f0600da81c000c0cfc01fffe03ffffe070b00088100108500508d0001ca001082006e81030000088300248103c30100048100000003c00400d98207c0007c1f04000a810700000181000c8400000fc0000fc006001e8201fc07020017813f00001881c0f8006000183c06000b81ffffffffc000000f30080017827ffffc1fffc3ffc3ffc01c7e07e001c0cf0f11000195000d811ff80fe00007e000000003e0000001e001e1ff1200018f000482180018198004000195000888780078787804000a81f8000f83e004001a810fff8001e00781800000007f800003f80001f81f81f815001295f00000018a002ba760000001b90fff803818180007ff0009 0)⟩
def plane26 : Rect := ⟨0,balance 0x820820820820821,balance 0x820820820820860,1,(expand 37 0x3fff8038001f8e060f08000f810012833f000017847000000f82f0000025851f00002f8c3800001f88f800004b8f07000001850018940e00003e94fe000001a2ff000001ce00209c03000001890014900700000185000c880f000001820007831f000001813fc00002 0),(expand 47 0xf819fffe7fff05000b82000f863000303303021f81001f8c1819010004821800022e85003f9b060006067f040008880600004e8cfe0000019000eaa73f000001aa0001ff00f28cfc000001ab0001ff00978d000f81007084001784f000001f8b0700000185003a84f80000018d002a8b1ffffff0000ffc038108000f870000001f03001c81e000000189001c8300000000ffffff800008000183e07fe01c0ffffff80007fe01c0ff0d 0)⟩
def plane27 : Rect := ⟨0,balance 0x8208618618218a2,balance 0x8208618a08218a2,0,(expand 96 0xfff819fffe7fff06000b8102b5831ff1fffffc0000003c003033fffff00e009082008d8319e600001800181907003783fc7038038ff8038ff8fffff9e60c0004847f00000581f83f01005e8206067f0200048206000010840600016689e3fe3ffffe06787907000684e3f03f1c0e00000e00e3fe0a0008891e1ffe1f03000a820003e0fffe0f05000682fe0701000182ff00001c8100088100608500208d000193009c8101c000c0cf00cf060001a9001082006e81030000088300108103c003c303004681003e84005481c10000058200000007c0007c1fff080003840fc0ffff030007813fffffc00001fc0707015081fffe3fe0007ff81f3f0800bb84000000ff07c0030600a9817ffffc1fffc3ffc3ffc7e001c01c7fcf0f000884002d840e3f000000e00000e00e3fe0670c0004831fffffe07fffe0003e0fffe001e10d00108b00798a38038e3800181980070006853800003b8338038e02000887780078787804000a81f8000f83e004001a810ffff03e06078e01c0ff807f80fe03f80001f81f81f8150020863000000fc004004081006284005e813f0001020001a8004584030000019400148d7ffffff00300018700088367ff01000182300001 0),(expand 91 0x80000019f80e7fff07000b811ffc0100a28373cc0c003000303307004682000481f000002e8201bd8301b981038fc0fc7038fc7038038ff819e1e601e6100004847f00000581fff83f02005781060006067f0400088100188400000006030004810e0006067806787980080001910010831f0000048100001e001e1ffe06000a820003e0fffe0f05000682c000c0cfc01ffffffffffe070b00088100108e0070840001cc000e8103c3fc0303000881000c8203c3fc0200048103c001002f83005482c10000058207c0007c1fff05000c830fc0000fc0040030833fc00001fc07ff06002183c0f8006000183c06000b810f3001001282ffff01000782cf0f010010837ffffc1fffc003c3ffc00900398760678067030001880008811fffffe07fffe0003e0fffe0000001e001e11100018f0004821800181980040001950008817878010004820000007803000a82f8000f83e004001a817f80fe03f80001f81f81f80a0083810f8780000007f106000a8301f000f003000199002ba760000001a4001a81010000018d0f80000000180e67ff0009 0)⟩
def plane28 : Rect := ⟨0,balance 0x8208618a08218a2,balance 0x8208618a08218a2,0,(expand 98 0x8ff819fffe7fff06000b82f000007c03001281fffffff1f8e07e071ff3cc0c003000303310008d8301bd8301b981038fc0fc7038fc7038038ff819e1e601e6100004847f00000581f83f01005e82060006067f04000881005e840000000603000481fe000606780678798008001281000681000981000e00e3f000e3f03f1c090008891e1ffe1f03000a820003e0fffe0f05000682fe0701000182ff0000388500108500508d00018300088500a682000481c000c0cf000400308101000001a9001082006e81030000088300108103c30100048103c00100f984005481c10000058200000007c0007c1fff080003840fc0ffff030007813fffffc00001fc0707015081ffffc0f8007e381f3f08002284ff07c3fc030017827ffffc1fffc3ffc3ffc01c7e07e001c0cf0f110039870000e00e3f000e3f000000e00060678067100004831fffffe07fffe0003e0fffe001e10d00018f00048200180018198005001283000682000981000038000038038e07000888780078787804000a81f8000f83e004001a810fff8fc1e007f18000ff807f80fe03f80001f81f81f8150020860fc001006b8230000001810004813f0001f000000006000185002aa5c3e00100019500148d071980300300018c3fff8038181f8e67ff0009 0),(expand 81 0xff803819f80e7fff07000b81017e83f1f8e07e071ff3cc0c0030003033fffe0f000181002e8201bd8301b981038fc0fc7038fc7038038ff819e1e601e6100004847f00000581fff83f02005781060006067f0400088100188400000006030004810e0006067806787980080001910010831f0000048100001e001e1ffe06000a82c000c0cfc01fffe03ffffe07fffffffffe0003e0fffe0f1600088100108c0084860001cc000e8103c3fc0303000881000c8203c3fc0200048103c00100cf8507c0007c1f04003682002c85000384c00001fc07ffffc0000fc0ffff0c000f843fffc0f8006000183c08002285ff07c0020017827ffffc1fffc3ffc3ffc01c7e07e001c0cf0f1100398760678067030001880008811ff80fe07fffe0003e0fffe0000001e001e11100018f0004821800181980040001950008817878010004820000007803000a82f8000f83e004001a817f800003f80001f81f81f80a0083810f878001e007f106002095f0000007833f00000183002ba7600000019600138e01800100018d0f87803818180e67ff0009 0)⟩
def plane29 : Rect := ⟨0,balance 0x82082081f7e0820,balance 0x82082081f7e0820,0,(expand 80 0x30003380003818180e67ff0a000f8339e6790200a881000681000f821e7ce7cce67c9939337009026885000884003e01003e87cfcf3f39e73f3399e6733f664e4c9e4c9c99bf1200108d0700000181000481f98180018000000600fd8400068200738213212001ff1c01c00001c00a000481e73ce7ce79cfee733cce67cce6799ccfe0000012001213201700ba81fcfe7c0200209d00018100048100088500a28100048101ffff3f303f30300008000182000683000c89006782380000068300024264026424003ffffe3fe3803fe38038000013000881000c81f99ccf3399fffc3c003c0000027c00000240024264140005810fe7f9f9fe7cfcf9fe79f3cfcf3e79fef3ce7ce79cfce79cf9cf39ffef73dce67dce6799ccfd2500088327260101118433ccc264030004843000001f821cf9cf99ccfb327264f8090008881f981800180400018100d9819f9e7e73ce7ee733cce67fdd9d993d9939327ff1c01c15001091e60600060300718600a082000683006d89b9ccf3399fff8780078000004f8000004800484c8714006082e480000004800000f9fcf9fcf3e79fde79cf9cf39f140002810e7990009e00000c070004829f39f7399feececc9ff8e00e00000fcc0c10000887001c00e00c0c00000001f3f3cfde79cffdee7b9ccffff7f767f767664fffffc7fc7007fc7007000007ffe7e607e6062e0029861e00000481f787fc7e7e0719800f9f79ff7b9ffe1e001fffff1ff1c01fff9f981a000185fbe0000200018903ff01 0),((expand 49 0x1cf3010176833800010023843e73e673384c84060008850f000008841f00001e87e7e79f9cf39f99ccf3399c002426402642400380130001bd00e6860f3cf9e7f39e73e73ce7000190673306733cce120001c900cfc5ce679902000582032000320ce66006016b813cf9e7e79f3cff79e73e73ce7e73ce7ce79c1100628c13900100518519e660020004841800001f820e7ce7cce6600121321c090008880fcc0c000c04001f8203cfcf3f39e73f7399e6733f000000900090990ff8e00e00000e190001a9008b9879f3cfef3ce7ce79cfe0000000640006419ccc12005d870642400200508520c801000483cf9cfb9ccf8000004ffc7007000007e60610000887f9f9e7ef3ce7fef73dce67ffc3c003c0000027ffffe3fe3803fe3803800003fff3f303f3032400018f0018920fbcf80200019103fff007fffffffffc3fff000b 0) <<< 145)⟩
def plane30 : Rect := ⟨0,balance 0x7e0820820820820,balance 0x81f7df7e186181f,0,(expand 42 0x22ea70001a3027583f8000001ab00f2a3010001d68300c5830001bccf000003a907fc7fc7030001a000bca4fdff007fc0040029a4c0030100019400d1929fffffe00300019b399901000391e38e38020052a400019d00648607f001000195002a93fe000001870020851f0000018f001c82000184ff00000184000881010180001ff00000000007ffffff0d 0),((expand 50 0x787fc7ffe071f830700019c0001ff00208d018981000881001094030000209c38000001c3003ba403f00100128201ffffffc0000003fc000003f80c0001bb003894660000cb8100088400b08200108c1c000001a900748803819f80e7fff007f807f000000c000b82000f8503033f020045820700000188001081819f9f0200048100018001819f05000c8100038038ff8038ff8f08000881800787ff870400058183000001820000c1ff03002781000f82001f8403ffffe0fffe001e1ffe00000e00e3fe000000060006067e170001830fc1f000f000007000000030000c 0 <<< 4))⟩
def plane31 : Rect := ⟨0,balance 0x81e7e08228618a3,balance 0x820820820862863,1,(expand 77 0x182000b83f1fffff3ff04001282fe071ff1fffff033f3fffc33f30c000182015f811819e019e1e618000000180018190d0014810000007800787ff8fc703f038fff038ff81001378106fefffbfffff83f0700019a000c81e38e3802000684e38e0100038100000e020008811e1e010004821e000008843e0000ff86fe00007e07e07e0600018100208600088500188300068100000003810000000183c000000887c000c0c003000881000183000c83001284000c8b0012820001010009830001c01c00001c00000800029a01c0030200058a7c00000e813c0000038507c0000f03000782cff0cffffe3fe7e7ffffff327f9f9fc000001fc00000fc16000f81ffffffff030017810fdffc1fffc0000003c7e381f81c7fc000c0cf120001e30037a4703818000e01f00600098201f8e070030001b3001a92002a811f0000018f001b810001870003000003800000e01c09f380000d0003819e6700070004 0),(expand 90 0x184022e8a0001833000022e820700022e841ff03f0200028a0618010003867038010004827c00f80007807806022e8187ffffffe00400049879860100068e0107813f1c010008881fe1e01e030009810ffc1f003e04005782fe07ff81f8007e0600b6830008b5cf0f3002000ca61c7e07e3810400109403c3fc03fc3c03060014867c1ff801ff83e007070156890f00014a8800018400b9871f0000018501098503000090840e000034823c0000e08400028b0780010003873f00000483fc000001fe04005483e7ffffe00300049819e00100068e00b081038f01000888787f800200098383ff010070851ffe01005d810001860070070070000000300030303fc1f0f0f1c71c733333333fff8ff819ff1c0002811ff0000001f0000600028a180000038738000004837800000581000e810ffffff9fffff80001f80900019d001c8500018900088301fc01000182fe00001fc00005 0)⟩
def plane32 : Rect := ⟨0,balance 0x860820820820820,balance 0x82082185f7e0821,1,((expand 50 0x22ea502688e01c18902548500a9860001a60030a7004d830001a400509cf8000001860047a400579d00018b009995e000001f03003f81fc00010200018b0048941ffe0100018600148b00ec83001284f00000398900609b006a95030000298bc0000042903f00007fffc03f06000189004d95fc07ff80030001a60021827e00000200018600228cfc000009820000000f0300018103f00007ff0400018b7c3ffff007fc3fff00003f00007e000e 0 <<< 17)),(expand 75 0x1080800800088202450a025a810e1c21c4201c8808001d20800800001e8808000800000018601800181b000181000481000009f74144014400000900038102c2c30b18610831886210086646440044040008da690090401800018400088500018100048102067c7dd00450510008000181000684001101000200c368369a40008240241000100146814c260c261830c2030c60c61842000300c6200c62188402001819901991911d00018b00108d0001850008874000c0cf80cf8fba0000808a008a0a200f000187000c8800c2816d00186d06d34800000100104800104804821101338102202000400400048102000202200401338103323202000481018c43108040000003000303320c0005820600006018c405008081611818460c0c18401830c0c3061840000600618c00618c18c3081900e384c432203482003a20200021010b007b810000000c18c018c40332022006d0480480000f8a0a000a1600048267c04500450000060020810181860030c60000300c620001819900010110000c368008240008241b0001830008850001810004821819f00010114006000182000685404400000030030da00000200209000e006982600060664004000a81c0000c031804009082060180c0818410032202000c6469074404410000180c18003061800000c00c311f002781000001801800018000c00080060040040000302020140004820000180010001000000800038260000000400000300000200a0005830003810cd3a2403000c0000700019100148f1b800100018e0820245189825808b9962edf000c 0)⟩
def plane33 : Rect := ⟨0,balance 0x7e082081f7df7e0,balance 0x82082081f7df820,1,((expand 36 0x21000017843000000f820000187087108072202000400b0198830194811f98180003020d8a0f0c3c61843cc62188403d99191019101010002082000481000884001081060000048107ffe7e607e6060007000183000683003282f0f870f8e1c30f9c718718610fb9cc731887318862100ff767664766464407664644064404000ffc70070000072c0001be0001ff0025a1e300002da1780000088279c718020001d9002fa73ce000003c040001db0013810001870f001e0000001ffff8f0000a 0) <<< 150),(expand 84 0x8ff8001ffe07cf06017683fe071f02001181f8e07e071fffcc0c003c0030330c002387e606001e00181906019d85fc703f038fff0501af8100018801478880060602000481000885f981800703000481f9fff9f981040016811c0fc0e3030006841c0f01000381f10000018e008098303000f000c0cf0600088400108b00b28700088600a6813f00002c8100a886e381f81c03000682000c89008284fe3f0100d482fe000001be005995e381f00000003fffc0f8007e38070f0e00a483fe3fe381ffff3f303f30300a0021879818007f0300048100f282000a811fffff1ff1c00500019200c08100898b008181000482e70000c285c7fc7002000682006d810001ab008c8300000fffffc60007f0080057818fffcfcc0fcc0c000fc000000e0c001f8be606000703000481c7ffffffe7ffe7e60708000189002a8f1fffffffcc0fff038108002a819fff9f981f801e001ff1c00a00018100218bfe7fff9f3f04000e81e0fff0fffff8000000000900018a03ff01 0)⟩
def plane34 : Rect := ⟨0,balance 0x82081f7e08207df,balance 0x7e082082081f7e0,0,((expand 73 0x7000001f3000c907007000007040036850006810780078003000181000581c0007c02000382000007e00300b98100308b000192017e8e0004813cc03cc0c0000500189a000381e00001000982e0000003818e0000538500048100088500de810004820ff0f002003485f80000058607fe0f8000ff050006830130810fe00000ffff0500e88100b9831f3f0100019b002ea778780078030001a7000c8a00c08203f1c003f104003c831e00000481006582fff01ffff81ffff800ffc1fffc1fffc1f00000000114005882009781000f863ff83c003803050017851ffffffff803fc3c0007e38007e3800e00018c000684e0fffffffc0001e1fe01fe1e00000e3f03f1c0120001810e7fff020007817fc38e02000f827fff87f80fc0050001840003810703f07c003c01c01c00000003e1e38e0001ff8070fffff83fff800787f80038fc200001820ffe00007cc00006 0 <<< 6)),((expand 71 0x1cf33d993c00001800180019c90c0004822073ee733fdd9d993ff1c01c00001f9818100008879fff0f000f0000009fffff8ff8e00ff8e00e00000fffcfcc0fcc0c1a00708103e4079000000f0600108c01c581000481ccccccc0ccc0c0000700198270000006840000002471c71c71c70071c70070000e000482643c3c3c003c0000070014851f00000b8300003e400001e40600209d0057840008830010828000000481800101000182018101003187000c8a001a82000684000001000385048038030300328a0068820004810000010002820c80070200568df8000001850007833c00000b82fc8000007c8005002b8301ee7f767fc7007e607e6000038030300f00048107c0007ff878007ffffc7fc7007ffe7e60100001e50050a79fff80f0ff8fcfc007000f819fffffff807fdfffdf0800068100418201fffc1ffffffe1f070001ace1fffffc000400018d000484cf000012820fffffe000001fffc3ffffffc70c0001820300003fe00f1ff3f3f0fffffe03fefffe3ffffe7ffe7fff17 0) <<< 55)⟩
def plane35 : Rect := ⟨0,balance 0x8208208208207e0,balance 0x8208208208207e0,0,((expand 46 0x3a1a00a0001a280507000f830000003d0740034007000682002b821f40f40007400000034009000181000c89000182000884000000010300058107e80fa00007a0000000030a000185001894000000280300fa916800000183000a87000182000682010000ca81c1fe807e800003e80700209cc20000019b05c0010003a90de00e000300029a1df0000200058b3df8000f8000050003850ff7fdfdff0000fdfe00000fe0007dfc0000110001d0003ea30003921c71c7020001a2fc000100019d0001ff0fff01 0 <<< 6)),((expand 48 0xa00000280504000f92014001001e9aa000000191002ba7280000019100e9a70001bc05c0010003a90de00e000300029a1df0000200058b3df8000f8000050003850ff7fdfdff0000fdfe00000fe0007dfc0000110001af0001ff009788000f8200128bc000001f823f00000182002090e0000001830034821f00000185001a8803ffc00003f00e06000f8200128200108680000001817fff01000185001c81001ffe00000400088103801f80700001ffe00001f8070000000003fffffc14 0 <<< 6))⟩
def plane36 : Rect := ⟨0,balance 0x820820820821861,balance 0x860821860821860,0,(expand 71 0xf38016f8bbfbbeffff08000b8100c5830104b04b2df000101170117177f10d00518108b8bbf870c708c67008000481019d8482582596f8000501af8402022e022e2efe0e0c38218638021184633800080898089899b81900088600020002022e05001a8720960965be04000684209601000381020000018200688d4045c045c5dfc0e0000041830e00208608618e000020084600846118ce1c00088300108900208500b28100088101598500648d01000001d900408400400410c00410c10c3109007a8c4045c600096022e658bb7c070b005f8540004045c304000a8140041202001483e0c10c0108c005001c82000e82000c830020020903000a8100088108000808b818106002086000020084600000002000202216000883001c92825801008f82006d83000194000a82802101004c848218010044818000080008820245018000000204180e001387104001000a85000f86100100001004001082000c8d0008880005840003810200080003 0),((expand 79 0x19e00078307000b81001281018682fcc3c33fc33f05000783fffffff0030177820001870001ff003c81001c8300088400108e000e8133030002000883000e813303010004813000303300040001a4001e8b03c003c303000881000f8403000001830014840f8000f83e0f83c007013e810f000140843f00003f03f03f03e008015381867e1f9f83c00ff803fc000003f80fe03f80fe0313000b83000e86f3f30ff30f0c05002187fc3f01001581f987867f03000481f9fff9f9870400ee81000189002781e01e1f02002b88fe7e61fe61e19f06008182000c8100798d0001810023948700000481f87807f80787ff0600018d002385fffe61fff86005000b83ffff010082823ffffffcfffcfcc307001f84f00f0f02001582e19f9fff9ffffffe1ffffffe7ffe7e610f000195002284067879800000003cc00fff000b000183867e7ffe7ffffff80008000983ffffe1e01f0400148107ff8600ffffffe19f87e7e0ffffffff0ffffffc33f3fff000000019e00078301f 0 <<< 4))⟩
def plane37 : Rect := ⟨0,balance 0x8208207e0820820,balance 0x81f7e0820821860,0,(expand 64 0xffff0102cc810000000f807f05001f92000a0101758205fbc00201b29301af8301bfbefef7de06ef705c0006dd8580058000001200019f000981000683a2d02d14002d14014000090028903be0001df7efbfdefbdfbdf781ddeefbbdc1bbdc17140001a60001ff003e8f001fffffffdf05000f882fb800000300178705a28028030009811bf7bf77b804002f8f02d14002d140140600da81077f7dfdefbdfddeefbbdc01bb7b761b76161100019b00cc82b45001000683006d89000000518dbf77bbeef70400608101fff780007befdf7fbdf7bf7bef780e0035820b8001000f830df770000104001785168168a003007082077ef7eef77005000185003a851b001680000ba00007efefbfbdf7b83bddf77bb800686ed86ededd80000028028b40028b40b45026000f830014811d00002a85a00a2d02001f83e80002800068a0140f7ef60ef7600d0005810500000681f41d0100018403fffffffff00006 0),(expand 67 0x20881fffffff0787ff9ff0702228707ffc0fffff0ffffff00071ff1fffff0003033f033140001f30038940300030333040008810010940300000185003094e38e010003810e00000c8e0e0000018d0010853c003c3c030008883c00000188000a820f83e002000583f800000b8500000003f02605004885fc009f8027c0000027803e00f8070d00018700ad8660006067efc0fc1fffc003c3ffc00001c01c7fc0000000c000c0cf1a00e781000001000c83000000e00000e00e3f0800088101f7e00007e0003e0fffe0000001e001e1100008971819f819f904000c8d038ff802006784787ff87fffff05006587f9deffbfff040060829fcf9fcf3e7dfce000f80fbf0b00018537dff0fff1ff1ff3f3f3f3ff0b00468400007002000481f9f0000001f000000008000489181901000685013f3cfce000fcce779deffc8000007800787ff8000038038f180012841de001e00e00e0606060600a00018100148d09e001300300018c9e67900003 0)⟩
def plane38 : Rect := ⟨0,balance 0x81f82081e79f821,balance 0x82082081f79f821,0,(expand 62 0x3181801800198606cf08000f81001281000038e23804000683000f821e3c63c4623c8818113009002f8c1800001f8807c7c71f18e3183188e2311866464408440c0898130001850018940600003e94dc6e3c6e38f1c6071c63c638c6000300c6220c62388c46001819901991910200101102110302262600018d0030ad0001a8015a82020002022040020220422060440c00608103323202000481418c471188c0000003000303320c0005810600006018c4400601218102e3b8b8ee1c5c78ee3871c5c71e38c0000e00e38c40e38c78c7181a00088323020100368531c4420200dd8b1c78c418c44332022008002f98038b8e2071c62000300c62200181990001011020130001a3004c8e4000404408040065816000606603000a81c0000c031804001a81b8dc38dc70e3880001c01c71880c0004810c04000000040014870e0000158e380001800300319a600000004004000581000b81017171c00001c00600019900118d070000018ca05d60600bdbd6f819fbbe7ffc000d 0),((expand 74 0xc62600602060181b70800b383388e044c0300f081000000060300f4838f18f1188f2206044f0800108101a181800000030301a9810700013d8201af83910302270301bd8140000001f1f1c7c638c7cc62388c470e000481ff747440744040000700128100048101fffe7e607e60600008003e8160000006841f8f1f8e3c71f9c718f18e31fb9cc73188f3188e2311ff76766476646440f6646440e440c089fff7d87d86007d860060003000408200048100088400108d003881cc0c000c03000886cc0c00020004813fffffffcfffcfcc0f08000183000683000c890066820e000006831e008088108818113fffff8ff8e00ff8e00e0000130008841e6311c4623fffefee0fee0e008fee0e008e0080881f15000581f8fe3e3f8f1f1e3f9e3c71f1c78e3fbcf38f38e31f38e31e31c63ffbdcf7398f7398e6311f2400c48408c00100b885d1010001e3e38f9c718fb9cc73188ff76766476646440fff7d87d86007d86006000007ffe7e607e6060007f7474407440400071e31e6311ecc8c881fb0c00c00000fcc0c000e8808000c71104b000481fffdfdd1fdd1d1010700798ff618018003000683d9919103fffffdffdf61ffdf61f618010f000481ee731cc623fffdfdd9fdd9d9910c0060823e3f1e3f3c78e3f79e71e71c630c000e820301000103006987f9818001e3ce3dce63fb838023fe3803800003fff3f303f30300031a0004817c7cf1f79e71ff7b9ee731fffdfdc1fdc1c011fffff1ff1c01ff1c01c00001fffffff9fff9f98126000196001a863dfdff1fff81c7e0c007de7fde07ff8780100001853ef800020001843f9ffffff3ff05 0 <<< 2))⟩
def plane39 : Rect := ⟨0,balance 0x81f8208207e0861,balance 0x82081f820820820,0,(expand 65 0x1819ff7ef7eef77eddbdbb7e0516b16badfc0000003c003033fdf77dbb716badf0003033fbdbd6f819fbbe7fff2c02308119e601003783028b58b5d6f9e60601af81060006067fefefbfbdf7b83bddf77bb8776f6ed86ededdb8fc70190172810010840600000182013984a2d62d75be06787907000684deef7ee03dfbee07bef7ef7dee0003a0ef760ef77ddeee001c1dda1ddbdbb6001a1bb61bb7b76e00e3f03f1c0a00000a00a2d632001c840000f002013a8300208d00118500018a015881145ac5aeb7c000c0cf00cf0f0b001283f800000c8400f28200828101400002008a81c1deefbbddec000003800383bb400383bb43bb7b76dc00000340034376c0034376c376f6ede80001c01c7e001c7e07e38140310005814000741deec0050114817efdec1deec3bb4376c7e00140145acf0000000f000000fbeefb76f8145af0003000f7b62d600077581b3ef7bdbdef5edefdef3d7bedefbf7def000f40f7dec0f7defdefbdee45000884002c831bd80f607bef60003a0ef76001c1dda001a1bb600e3f000000a00000a00a2d6067802100108c000000778100a4842f000028028b58001819e00a000181006d81001f81e8000e83bddd800000700070776b8000006800686edd000038038f1a00608150300000003000000f41d0e0d1c000530003000ef6f02e06068a0140bddebdde7af7dde001e81efbdd280022813d0001d000e000d00708000881003d8406000035820700002803001c82ed800000738000006d0000380b002381017a0005e001ed0600018d0004847ffffff01781700016000e001400000001c00000001815000181a05d00003bdbd03818180001ffbee0b070a00038000c000c0018 0),((expand 71 0x7f8f0100078203e001000a850ffc01006594000881000782078601000181007d89000283dfdf7f78007f7003e0003f601e000d001083000e889e61e002000286018001000193000483800000048206fdfefbf7dfef7de05e001feef705c00fdc0000000fedd85807d800001c00019c0001ff00279b01fe3c020042820f00000189010f90000888000001e603009490bfbefef7de06ef705c0006dd8580050e00108d067879810300018300798400018b006b8a0004810100006584c1bbdc170000050060817f8f001dfbfdf7efbfdefbdfbdf7810e00148d0b0000018a000c83780000377b040008840679010007820180010031891e77f7dfdefbdfddeefbbdc01bb7b761b761601200348405000014861b00000185000d870000777bb8040009853600000a85eec0010001840780000003a00006 0 <<< 2))⟩
def plane40 : Rect := ⟨0,balance 0x81f8208207e0861,balance 0x8208208207e0820,0,(expand 63 0x1819ff7ef7eef77eddbdbb7e0516b16badfc0000003c003033fdf77dbb716badf0003033fbdbd6f819fbbe7fff2c02308119e601003783028b58b5d6f9e60601af81060006067fefefbfbdf7b83bddf77bb8776f6ed86ededdb8fc70190172810010840600000182013984a2d62d75be067879070006841bb7b76e00e3f03f1c0a00000a00a2d60f0004811a001a1bb60400ba81deef7eef7dfbee07bef7ef7dee0003a0ef760ef77dde15001c840000f002013a8300208d00118500018600eb84145ac5aeb7c000c0cf00cf0f300c001283f800000c8400f28200828101400002008a81c1deefbbddec000003800383bb400383bb43bb7b76dc00000340034376c0034376c376f6ede80001c01c7e001c7e07e3814031000581000000fbeefb76f8145af0003000f7b62d600077581b3ef7bdbdef5edefdef3d7bedefbf7def000f40f7dec0f7defdefbdee000000074000741deec03b00b4817efdec1deec3bb4376c7e00140145acf0f000884002c831bdbdf607bef60003a0ef76001c1dda001a1bb600e3f000000a00000a00a2d6067802100108b007783005e842f000028028b58001819e00a000181006d81001f81e8000e83bddd800000700070776b8000006800686edd000038038f1a0060810f41d000d1c000530003000e86f02e06068a0140bddebdde7af7dde001e81efbdd2000488e000001d0030008860700002800180000000600000b001e82e330017b79ede001edc0000000ed800000738000006d0000381800019c000c827ffffff000017006000181a05d00003bd8503818180e67ffbee0b000a00038000c000c0018 0),((expand 70 0xf00019f8402000014860d0000018300218900003bbddc040008850600014583007901001f89fbfbefef7dee0ef77ddeee001a1bb61bb7b71100108c8100000f89019e1e6003000189012b8a86eded0200048107dfbfdf7efb81efbdfbdf7b8000e83bdd83bddf77bb80000006800686ed1d0001bd0001ff00db820d000014863b0000678f0000077bb004000886011e831900000186000881f7f7d81efbd8000e83bdd80000006800686e1100108c0002880180078679800106000181004c901a1bb6020004823bf003a0ef77e0000001e000001b0d0091811fbf7fbefdf7f8007a07bef70b000a8503a001001486004790740000158180000008830001830181878103001e881a000002827efefbf8007bf0001f003be0010c00019f00118507f8f0020006820000003e03000a827f8f00ffc004000181078007f8f3e00006 0 <<< 2))⟩
def plane41 : Rect := ⟨0,balance 0x8208608207df820,balance 0x82081f820820820,0,(expand 68 0x30000598309c9010012850cf33c0200a48a073e73067330cc90993009000887000282000000060300038201e7e79f9cf39f800c83399f8060664f00484c9f00000716001090000487798001000183000689002d813e7f3e603cf9e6079e73e73ce60f781e0032000320ce661fe1e018001819921dc1c012001213263f1c280020a4000893cf0f01000189000c9500d4850240024264c01c7e07e00900568100030332400383b803b8000a00be810640006419ccc003c3fc03fc00030d003481339200000012000003f3fcfcc03e7e7cc00001e4079f3cc0000f00f3ce40f3ce40e79cc000781ef001ef0000062c0060833906430240040004821e7ce7c0067c033802780380380000303030110008870002818000001f8100038207c80f2079e720f780000321fe000181dc000123f000031600109000048719800100018300068900078148038e020008816000707003000881c800787803006d83fc807c800003c80001e01e01c8000f030f0029860f3c0f0e0e38e00ccc0ccc0a0004823c078000f000e001c01c01c0000303030f0001a60010871efeff8fcfc005000186800001000183f01f81f07c1e1e1e1e1c71c71c71c719991000019c03ff01 0),((expand 69 0xf0002028303ff01000a830ffffffc030001af0002837003e0003f601e0007002481dfdf01001083000e889e61e002000286018001000193024081ef7de05e001feef705c00fdc0000000fedd85807d8000007dbb83807b800001e00ba8106fd010001d8006d92f000003484fb000008850060820eef77ddee0ddee0b801fddee0b8000b80000001f0ddbdbb0dbb0b00fdbb0b1e0023893c0000000efdfdfbfefbf7dfdf7ef80e0043830fff01001f99b8000b0200019000e98cbfbef8000006ef705c0006dd8580050e00108d067879810300ba890100000185005e8d01b76f6ee16ee0e007006583c1bbdc170001db060060810f001dfbfdf7efbfdefbdfbdf7810d00128d0b8201000186007084377b836ec20400018e00338b1e77f7de000001ddeefbbdc01bb7b761b761601200088305ec010012851bbe010001820010860000777bb86ededd800800138437b601000a83eec376c0030001830780000003a1a00007 0 <<< 2))⟩
def plane42 : Rect := ⟨0,balance 0x8207e07e0820820,balance 0x82082081f820820,0,(expand 69 0x1840fff01022e87f70000028305fbdfbbdffb00f0fffa071ff0071ff033100001d40243841400001403000182000681016001020e81001c8400001702018a822bf5e015c00001580000b800010c0001c5008a8c05a28005a280280000280900ec8105a201000184000e8300048100088602ec2c02004e88017b82e00034050005820038811e38e6667fffffff5fd7d7f5ebebc035d7ae02b8000035aeb02b00002b5d70170000015a82a0002a270001812fb82c03e81c01c0070001a5011383005101001581057d701580b8150000005c00000016001616110001950071900b40000b40b4500507000e835d805d850300658100368305400002f7060500608101ffd7ebd7ebaf5c06b5d6056bae000e0007810bd85002000b86c000001788057ad7aad77000b0bb000516800c000188003787000b1400000ba00007afaebeb5d6b82b505400be8000005800585d80000028028b4521002a8315d40001600400018100148300140d7ad7aad57a000001600000b40e000682a800000b82d415d000000a05000181030068a014006801400009 0),((expand 66 0x3ffff0200108105f77d807d03b03818181e180b004484b4503d0000380500378200000c0cf0f30f78006ef70a017284efbfbdf7bfbbddf77bbc376f6ec36ec2c03c6d75a35a281c5aeb62b6181cf3031f00019c01d68100168a00a004000681e00005005168005168168a07e00c00568e077bbeef77eef77dde08000d831ef0000f7dfbef060001b100708902d14014000005000683000c82fff1c0bc0a2d1c060082830006821ff1c01c0000bc0000a00a2d1c0c00018e00cf8dfddeefbb030005811f003a0ef760ef77ddeee00a0001840034821f7dfbefefbf7d060029817dfd01001584001beefb761ad15b180000078000a00e00b7850a2d02d1030038813033cee001ddeee00700048300e48103df7f7bef7f77bbeef77f00d0ddb0ddbdbb0e061b51b5d68e0516b16bad8c33c3cc2100018f00278ca38145a05a280500738203fe38038000178000140145a30c00018700108303e00741deec1deefbbd090020827dd86ed8da8b59e00000180005a00002eb03007dc0003efbf7dc1900708500002f028b40050062810fd80003bdd8050004840f7ddf00de06e05c3c0c0c000000280006eb800000fbec0f7deffef77ddeefffc3c037c034376ffe381b8186d7fe38178145aff30f0cf3f30300033a00178407d000f801d00000000ff8e00ff8e0500f0001843ffff000003ffc0003ffff0001ff7ff87fc7fc7e7e7e7e0017 0 <<< 9))⟩
def plane43 : Rect := ⟨0,balance 0x82082085f820820,balance 0x860820820820820,0,((expand 76 0x104010001000001090005810051010291814084088400910100002409000184001481280001a9811208008000000501af83488080000301bd8108082021042022110442000a00018b0028820a0000048100808a008a0a200600178104820002000683010010480010480482000901d6811220010004818040804102080420840841080042208844088441108000010112011212201d0001af0001ff00648d08824400904001440000042020020d00628281081108802242440002090090400011414411002f86010480010480482000000808a008a0a20f00158110404208400422088440001011201121221000e2890028830202280228280500798300ae8241201202000682006d8b0404480448488006006583008b81010882210300608284812028008820000100810082041000410810821014000d814110089000824006001781824000040450050052812100211000080890070059864120000000020002022809000381040000348288000000040004044808001b8180800804008210480202080041080d000d811000000c814010010009810000000803000e8300088110010000100400018f1010010001104048a00009 0) <<< 99),((expand 50 0x22ea40001a301de82ff000001bf00b09200cd8100d2840001890001ff005891c000000188003884f000001c847f0000508301098100978700458e07ff8000070400019b00d18b000003020001c100a286006082005585e0000061840011810f00000185004981005e9001ffe00200019d003d85001ffffffffe0000003fff80fffffff80f002987fc0000018e001c83f00000020013810001860000001f8000050001817fcffffc01ff05 0 <<< 27))⟩
def plane44 : Rect := ⟨0,balance 0x86182082081f7df,balance 0x81f7df860861860,0,((expand 70 0x499000694800000088601838400030100c58b03000116820008b97e6060006004000189000c890001830006850000000381c7007000030020860008850001810004827ff8780078000006002f967fffe07e00007e06000f8a07f0010001a700028c300000038838000004843c00005384c0003f0200049bcc0c01000692f8e00e020008890061820017880ffffc0fc00400578101fcfe0200018b004082000184001f81f0001e001e001c01c01c01c0180f00028bcc00000387f8e0010004830fff0f02000e82000ffffc030027811f00000181003c0038000033333333000a0001850003813ffc3ffc3fe3fe0600178100148af801ffe1ff1c010600018907ff01 0) <<< 743),((expand 67 0x5d775bbf56fbff4bbfbfff01f9ff9fffbbefedd130001900008813033010004823000001d840b80000002c002c2c1c00000a00a28600a28628618e0150001e100108189899902000482008000808904001090010110811090890600088501000101108005006b81002c8451431430c7040012830400000c8905005143030006850500002c880a16160e030004810008840a0a160203000482000a01011084000000128e006a83015189117177f000000002e0ab6b76e00a2d62d75be0452532e532e2efe002eb76e2d75be532f2eff7b7adf977f77dfffe0005c0016002e00140360004810170005055b055b5bb700000500516b00516b16badf000202290229299701d00ec8604045d045c5dfc0600088608a4a65c030079820458590200798182542555ac0000140145ac8145ac5aeb7c10006d84156d6edc030069810014156c03006581052acab5dc04006082282ad8000028028b5800101148114808b800002ad8028b58114948b816c5aca65eeb976f85c2c5c28b165c21452c52cb5c3000608305045c020004825000202010028028110a8a53650b0a2c21452c20014052ac000000144014156c0000080082540000148145ac00040458000808a433001281041000000300078110508508005000010050000020002050001011000188404004000441000000100008000004000f 0 <<< 1))⟩
def plane45 : Rect := ⟨0,balance 0x82086081f7df820,balance 0x8208208207e0820,0,(expand 67 0x30000138e08e20100018200418a3c6304620300088d0600001f8801c7c71f18e31f000882310700404406000808871300108c01768c7900003f933f1c0100018601b0823c7e3c7e38f1c6071c63c638c60e701c00220002208c401dc1180020bacf0f0100018e001f981c7e07e00300018e007987044000441188000383b803b80b00368203e3f8f8c03c7c78c078f1c4071e38c0000e00e38c40e38c40c718c000701ce001ce0000230008842200003285310440020004843000000f821c78c78004780230007809000885002e84001f88078f8e2071c620e700000221dc00010198000023f01400108c00c58d000186000f8a038e01004f8a8800707003009583f8807880f003880001c01c0188000e030f0053880e380e000e00000c0008001484030000068101c001000682070000019000279f1ce0e00c0c0400018f00138d7719800200018c000000018903ff01 0),((expand 64 0x2f6e000060600000f0802b1847ddf6e02000481030000000f04000f8201dfbdfbbddfb76f6edc09000181004a94fbfbefef7dee0ef77ddeefe01a1bb61bb7b7601200108c01868160000004817ffe7e607e60600007021895f6ededdb0300048107dfbfdf7efbfdefbdfbdf7bffdeefbbddfbbddf77bbffff7f76ff76f6ed1d0001d300949800d0ddb0ddbdbb0600088500d0ddbf03000481b077bbeef77fffffff0fff0f00df0d0005810fdfbfbf701f7efbfbefdf7ffefbdfbdf7bfbdf7bf7bef7fffe0f801df801d077bbf21012c87000ded020012840efbb0020004820fcc0c02000f8207bf7bf77bbfeededdb009000181004b94f7f7dfdefbdfc00e83bddfff87806f80686ed81200108ef9818002000481fffffff9fff9f98107006995fddbdbb6030004811fbf7fbefdf7ffdf7bf7bef7ffffdff7bbff7bbeef77fffffffdfffdfddb1d00778203bda0018104002283d077c0340300048203fff3f303000f82000001f7ef7fef77fffbfbb40b0034967e80fbffdf7bfffc1f003bffffffe1ffe1e01a120008843c000001900018833ffe001fffe00000f007ff7fff07ffffff801100018207800000f3ffe001fffe00000f3fffffffc00012 0 <<< 2))⟩
def plane46 : Rect := ⟨0,balance 0x8208608207df820,balance 0x8208208207e0820,0,(expand 69 0x30000088309c801001285000cf3300300a38a073e7306733000909908000887000282000000060300038201e7e79f9cf39f800c83399f8060664f00484c9f00000716001090000487798001000183000689000f811213203f1c0400e483006d823e7f3e7f3cf9e6079e73e73ce60f781e0032000320ce661fe1180020a4000893cf0f01000189000c95001e850240024264001c7e07e009000881004e8500b6860640006419ccc003c3fc03fc0b003481321200000012000003f3fcfcc03e7e7cc07cf9e4079f3cc0000f00f3ce40f3ce40e79cc000781ef001ef0000062c0060833906400240040004821e7ce7c0067c033802780380380000303030110008870002818000001f8100038207cfcf2079e720f780000321fe000181dc000123f000031600109000048719800100018300068800498248038e02004e8900c800787804003182fc807c80f803c80001e01e01c8000f030f0028860f3c0f000e38e00ccc0ccc0a0014840300000c81078000f0000001c0070001a30014891ef0ff8fcfc0e33007000188f00001f07c0000001e1c00070071c001999998199818001600019c03ff01 0),((expand 66 0xf0000088302f6010012850ddf01000185029f843bbddc376f6e05000190001f89fbfbee0000000ef77ddeee001a1bb61bb7b71100108c8100000f89019e1e600300018b00ec8707dfbfdf7efb81efbdfbdf7b8000e83bdd83bddf77bb800707768776f6ed800686ed86ededdb250001e0006f8bd0ddb0ddbdbb05000886df000000d000d0ddbf08001c840f80000001d0001d077bbf801d077bb077bbeef77f14002d880fdfbfbf701f7efbfbefdf700b0016860ded80020012853bb00100158b077bb000d0ddb0060001970010826800686e030008810e83bd02002881f7f7d80200108c0002880180078679800106000182005f8f3bf003a0ef77e000001de01c1ddbe000001be01a1bb6150091811fbf7fbefdf7f8007a07bef70b00138403a1a00200128400148e74000000340400339d1a000002827e80fa000001f0001f003be0010c0001a1000783f000000883003ffe02000b820f00ffffffc00500018107800000f3ffe00007 0 <<< 2))⟩
def plane47 : Rect := ⟨0,balance 0x81f81f81e7df821,balance 0x82082081f79f821,0,(expand 72 0x3181801800199606cf08000f8338e2381138040017841a3463046230881011312000100104b00f002f8c0c0082580301af850747451d08a31d000882311d0040440a0008089d13005e9c022410020020960601e583008483262d140800820500a781d46a346a28d1460514234228c60a501400220002208c461541401000101102088080210001b0002589400412c00300128140104804820401b68900918940004044c0145a05a2810000010010480f0062820200020220400101100110100b012a81044000441188c00282a802a8280c00368202a3a8a8ea145468ea285145451a28c0000a00a28440a284684518c0005014a0014a02802300358323030100018300a981110001348500d78100000014684680046802100068100d00518b02400100b983028a8a20514220a5000002215400010088000022d0001500018e00518b00188102090100018700758208028b400300088140002022030008818800505503001a8204400000a8d428d450a288000140145088000a02941400108b0a28010015902805010039900200003e85500000002000000207000d8101515140000140000a080008821400a00200018d00158d0500000a800400018ca05500000ad2d02800028a0140000d 0),((expand 85 0xc62600602060001b70800b3830e388e044c04018d8200000100f4838f18f1188f2206044f0800108101a181800000030301a9810700013d8201af83910302270301bd8140000001f1f1c7c638c7cc62388c470e000481ff747440744040000700128100048101fffe7e607e60600008003e8160000006841f8f1f8e3c71f9c718f18e31fb9cc73188f3188e2311ff76766476646440f6646440e440c089fff7d87d86007d860060003000408200048100088400108d003881cc0c000c03000886cc0c00020004813fffffffcfffcfcc0f08000183000683000c890066820e000006831c8818113fffff8ff8e00ff8e00e00000f006c81000884006081106311c4623fffefeecfeececc8feececc8e11000581f8fe3e3f8f1f1e301e3c71f1c78e3fbcf38f38e31f38e31e31c63ffbc0f0018f001806311f2400c48408c00100ef841e31e6311ecc8c881fb0c00c00000fcc0c000e8808000c41108819001081060000048107ffe7e607e6060007008682d1010001e3e38f9c718f800c03188ff76766476646440ffc70070000071c000481d1fdd1d10104009d81f9818002000481f61801800001fffffff9fff9f9810d000683d9919103fffffdffdf61ffdf61f618010f0004813e3f1e3f3c78e3f79e71e71c63ff7b9ee731ee731cc623fffdfdd9fdd9d9911e00098103191801810400228601e3ce3dce63fbb3b323ffbec3ec3003fff3f303fba3a203801800018c0027897c0001f79e71f000000001fffdfdc1fdc1c010120008813b3803f3030001820026843dfdffdfffc00000c007de7fde07fff7f767ffffc7fc7007ffffffe7ffe7e61e0001833e003ffc00040001843f9ffffff3ff05 0 <<< 2))⟩
def plane48 : Rect := ⟨0,balance 0x820860820861822,balance 0x81f8218a0820862,0,(expand 99 0xf878e39999fffffff090012853fc0010002823000000381f0000070030196811ff03f0001040004883e0006001e04000682007f00000700003f07015882ff8001025f82e0010101d881000894798000007980000607000c890e000006820007811e3f1c0200088400b5833e1fe102006183fe07ff81f8007e0ffc1f0900b6830010ad000884009683cf0f010018960100000c87008d8503c01c7e07e30500108b001287c003c3fc03fc3c06002f83007e83c0000fc0fff000fff03f000fc0007c1ff801ff831300018200bb86f300002b8a00078400188380300100208180003f03e0003c003c00380a008f8500648303f000070300628403f00100048301fe0100ea810000007ff8000500049b19e00100068f003c81038f01000886006b81787f01001c841ffe00000f83ff06005d83005e84070000718c030f01004d831c0301006381003f07c000f000f0010800028c1800000387038001000483f9fffff80001f8000f80000000780d0001831fff01000198001c847fffff0200018700088301fc01000182fe00001fc00005 0),(expand 58 0xe07cf0202c581fe00007c003c003fff08017682f1f8e00e000073cc0c0033cc0c0c0001841fff0100018800448407fe03f81ffff8000f83fff800787f807f878078038fc0fc7000fc70071c005e9c000e0100098100068202378100000e00e38000e380080006810004813e0003e0f83e0000001e001e1e000d001181c0001fe00000fe00007e07e07e0c000196000786000c82000884003d820004810000c000c0c00006002a83001284000c8b0009811c00000200098201c00001c01c050067810002990003c00200058e7c0007020003883fffc0181800000002ffbfbfc000003fc00001fc00001fc0000f19000d813fffffffc7e380060017811ffffc1fffc3ffffffc01c7e07e38000cf0f30120001870001ff005c827f8fc1e003000881f0071f80030001c2003c827000000003040001a60009810bdb803818180001cf02e000000000380000000c13 0)⟩
def plane49 : Rect := ⟨0,balance 0x86186081f7de7e0,balance 0x82082085f7df821,1,((expand 91 0x210000019800748c01c3c30800010806000181003483001085000289001c81800001020006858000000384000882800000048200098301e00101db8101000006814300000c813c3e1c3e3870c3e0070001850008850010890020850004810008840040820004863f303002000183000683000c8a00378200068be38038020010813b30300030040008850011823fb838020013823ffc3c02000a813dce0380003805000b83087fef03c004001a8103e1f8787e3c3c387e0001c0070e187ef3c03c00003c150001a200f48a00f0811818180003001f8207800e1e00001e0001c0001e001c001c0018001c01c01c00001c1900898d0081860600000281e600009583000683006d86006781660600020004810065828000006581f87c787c000387de7807800007fde0780007b9c070140001910043850e0e000e38e00e0000080004810f00000182000482ff87f707f7070007fc7fc7fc7007fc7007000007e606000600001900088107de7807c004000b84001cece00c04002988f7f7fc7e60771800001f79ff7b9fffdfdd9fffff1ff1c01fff9f981f98181d000187fffffffc000400058103ffffffffcf05 0) <<< 320),(expand 80 0x2c58500100100038118601800180005018d84040000000a14214420148808001520800800001613000481019d84029040040000080601af82024241090821091088221009224244024404000913020e81d1010002000886d101000200048102022c2cd02cd0d1000801ef81a40000068391010002094528528a40528a40a410000f00048102244848904890910008017b81200000004422042208104221042042084222110442201500048100088500108d00b28500088500a681148200200000400040458045859a0045859a11000683000c89008283000683122020004004128128a50128a50a51480f0004810008850060810004811200007d8308844110804005000582044220884404006e8100002108084204040842081040410208421042042084042084084108421c00078208408844091212200a5148148200059a1a201a202000104412200482001000000021012200968108000004818808000200ee81b3434403440400008082021042022110442202448489048909100090408408240408240241000026000885b3434400030004810808b008b0b3400600a481014a29020300068291212241224244000082502514a02514a14a29001300658504240902000440000008040804102080420840841080442208844088441108801f00218300024482030047814820420412001141440109005981810000598100018c0015810890912091212240008240241000241001100014820424204144040002401000004208400e002a8180800800088202450820011200104800000000109024008a11000100810811088022424480020900904080002022802282880200024480904038 0)⟩
def plane50 : Rect := ⟨0,balance 0x82085f82081f820,balance 0x82081f820820820,0,(expand 65 0xefbbeddbe05168c000c000ded8b400005d0000313000481003b0741b0e0d0d0b1c0005005140300000011000885060000020028812800002f0280041807010b81798180017775ddc001ddc00e8000dd8070006b8068005d0317006287060001768179000176870a3f1c0bc000005107080006820b00003981b761601d6000001b6ee0e01ae00000162d140f4000014016001681377bb7602edd01bdd701700077bbdc17003b7012002084000189016386000b8400cf0f000f04000885001d848a0a00ca0000000a07000e82401c7e07e00147e007000c8801450100018100e083050000da8202c0145a05a001c50700108242edc1dc01dc000341dc0900bc8306c376c2ec02ec000382ec0a0091843bdbc0b8181a280503bbeeeec037776ec000017405dba000df7b80bae000bae000000ec1bddc17b8017b800007417b2e000185000483802000003000050061810798176e02e0002c001c00280b00308319818006e80bbbdd701bbdc170001b76160016ee0e0002d14014000014000003f1c005101000100007982900858a0019818003000482038e00e000001101000100000b000685000000038168585800580000005838380038000000028a00a00014001781ee806e800002e81b8170170000360b82e0002e12002a850deeddee0dbb0b770168a00a001f82880803c0000003cbae0b070a00038800c000c0210001ab03ff8701802ef6f02e16068a4160efbbeddbe05168c228c000ded8b414005d10003efdefddeefdbb7b76fc0a2d02d140f8450510780000007beefb76e2d140e510600077b7a07830300003fe004c 0),((expand 68 0xe001fffe00000f0600098503fffc020001890155813c3c3c0200019d00028301601e0003003986df00001083000e889e61e00200028601800100019302408106fdfefbf7c06f7de05e001feef705c00fdc0000000fedd85807d8000007dbb83807b80000240001c70047a4006e820eddbdbb0dbb0b00fdbb0b000b000000fdbb7b770b770700fb77071a0001a000d7810fff8007fff800003c0000000efdfdfb0f0001850004840c000011870bc0b8000b000706000191001f89dd85800503000e87be0000108700ea840000067879040097870000010200669301b76f6ee16ee0e0070065830f001dfbfdf7efbfdefbdfbdf781ddeefbbdc1bbdc170001db1800018200128702c101000482000000f003007184037bf77b836ec2dd070001910010861bb7b761b76160060001810043830005edc0000c0c00001e770a001284060000001e0000001800060a000e8200077bf77bbf6ededdb8090008830037b6020008823b76c0020001810780000003bda0018180000a 0 <<< 2))⟩
def plane51 : Rect := ⟨0,balance 0x8207e07e0821821,balance 0x8208208207e0860,1,(expand 67 0x1813c3001f000f00000703333333ffff039ff1000018119e61dfbdfb801fb00f700f007000000e0700030130002861800000981fc700102258406787986bebefaf7def82f705c00f85d8580783b8380780000180004910600001285e3f03f1c03006a8a0e00003482c0cc00cc0c00ebf5ebf5d7afbf5aebdebdf7bf5002e0bdc00bdc17003e001617601761601e000e0ee00ee0e01e2c00089f00108500308d010000018d00209c0300000190002089070000f4810005810150000005c0005c1700000a002d8817c001000581570000128501c1f8fc0300068203000014860047906780000017b805002e8c0e3f01001d87057d75f5aebdf5002e0bdc000161760000e0ee120001cc003a8c003bdb803800180e060f09000a850000300103000683000f821d7ad7a8017000b0007009002f8cb4503802001d8301afaebeb5d6b82b505400b8550500582a828038b450281600128e5400000186000c87000ad402000a86a800000185150001 0),(expand 42 0x3cbd850c000600001c309000f81000033cdf77dbb0168080271821819e77ef7eef77000b0bb000516816bad1000048647028b58b5d6c6000000060a01af81000001efefbfbdf7bfbbddf77bbf80686ed86ededd870016005c9a01ff1c01c0000bc0000a00a2d1ff1c0bc0a2d7c0a2d62d75b01800268c3ee0001f7dfbee000076077d81f003a0ef760ef77ddeee1600019a0001ff00799cfbeec376c0145ac0000000f7b62d600077581b0c130002827efdefddeefc034376f8000178145af00030110004881fdfdf7f7bef7ff7bbeef77ffe1e01be01a1bb7ff1c01c0000bff1c0bc0a2d7f9818001f2300018900bf9028fc0028028b5806000c82280000b28258ff8fc0fc00000600938c0f7ddf00de00e05c0c0c0c0e80002800068a0140fd807d80fbf7d80001e81efbd83fff03dee83dee83bdd82a00598407d03dffbdd00000000ff8e00ff8e0500f00048829998180010400068201fa03e81f01e83e0f03c0e87878780078000068e38e00e00000190013811f7fdffe1ff1ff1f9f9f9f8000e3800e000193f807ff80007ffffc0008000187e07ffffc0f807ff80007ffffc0ff0d 0)⟩
def plane52 : Rect := ⟨0,balance 0x82085f7e081f820,balance 0x8208208207e0820,0,(expand 72 0xded8b400005d00003080001a3000c89001f8801800000040400c183013734dcc00004c0000801769b510001628a015c852410010200018200048113212001200000060017813379b379a6cd379cd30130000199cc13000130120001a50008850001810004828a0a000a00000500018a000c89000183000683002f8210480480000405000186000884000f8200048102426402640000060001830005821a2805039be6e6c0337366c066cd3404d9a6c0cf39809a60009a60000000019ccc139801398000002700018f000683013683136602600024000c0008000183000a8400000005101005000381066e69b9cd30199cc1300019321200126606000241001000170001910004821101000100000500018300068500000003810208008000040027840007814848004803001882e6806680cc02681981301300003209826000261200018700038109a6090008000500148ccce6009909040001a9001982060000138119e6613202410005100000139380080e002d82084120e419000900410002200000c8489014004c10000e7ce60ce6600121320008240240000045052700018103ff871980200006 0),((expand 69 0x7ddf6edc5a281c000c000ef6e000060600000f12000481030000000f04000f82dfbdfbbddfb76f6edc08002482004a94e01a1bb61bb7b76007022e87fb0000108c01868160000004817ffe7e607e6060000700018b00ec87f6ededdb0300048107dfbfdf7efb81efbdfbdf7bffdeefbbddfbbddf77bbffff7f76ff76f6ed1d0001e2004089eededdbeddbdbb06000885eededdbf03000481b077bbeef77fffffffefffefeedf0d0005810fffe0f801df801d077bbf0a004588000fdfbfbf701f7efbfbefdf700c0109860efbbeddbe05168c000c000ded0c0004820fcc0c02000f82bf7bf77bbfeededdb008002482004b9407ff87806f80686ed808002b86f60000108ef9818002000481fffffff9fff9f98107006995fddbdbb6030004811fbf7fbefdf7f8007a07bef7ffffdff7bbff7bbeef77fffffffdfffdfddb1d005482df77fbb7fe3817f303f303bda001810e00048203fff3f303000f8201f40f7fef77fffbfbb40900018a00348b000001ffffffe1ffe1e01a0a0008847e0000138307ffe7ffe03f80060012811ff70100018afe001fffe00000f000007fff07fffffff0001100018707800000f3ffe001fffe00000f3fff0e 0 <<< 2))⟩
def plane53 : Rect := ⟨0,balance 0x81f7e0860861860,balance 0x821860820820820,1,(expand 72 0xf07f8fc1ffe071f83308000181016d853033f033f304021f81fffffff1f8e07e060209810f000001e1002ba730000001a7002f9403800003803805000c83005d8803000001930002823c00000885014c81000187015f83030000118d2600000184009a88ffffe039fffc00000027c00000270d000a82c000c0cfffffffffc7ffffcfff0c006a81fc1fffc3ffffffc01c7e07e3810c00019c00f48f00019300178701c00001c01c7006002582005881004285078787020004810780010008841f000001810060820037853fff8ff9f9fffffe0f004f804f0c000f8300003001f0fff0060082831800000001f000f0fff0000070071f0e000189001881000038000038038f070008810f007000001c03ff3f3c00000004c0000000f80000007800787f1900158200128160000002002581000681000f8239f39f3001f2000601e0090001890008820302600200018109c9800003 0),(expand 84 0x1ff010001a600048c0600000688070000c0840700002c81fffc07e0000705000898f98180018004000c8a00e88201ff1c01c0000106002683e000013e8401ff01020c8101ffff81f80001fffc1f00010b0200823f000010b10004810fff0f300f30000007000189000c8800188400068300ee8107fffe07e38007e3070001a0002d90fff03f02014f8300118807ffff007fc00500018f0002843000000382ff03e0003c000000380800048b981801000686f1c01c02006a81fff81fffc1f0001ffe1e001e0b00898100089701f9e1e001e005000c8d000000ff8fc0fc0000fc09001d820019827ff87f02000185006581fff81f02005d8101ffff807f8005006b84c000000e00000c0c0c0c09000284cc00000381fe0fff0f000ff8e00700708100048901998180030006847878780078000000e38e00e00b001f8281f8010017811f8000001ff1c01f9f9f9f9ff0e38cccc00003fe1300018f001c82000184ff0000018400088103ff80001ff00000000007ffffff0d 0)⟩
def plane54 : Rect := ⟨0,balance 0x81f820820820820,balance 0x82082081f820820,0,(expand 62 0x1ad0147a601000001d50010b300028100048230000018920001860003830006853800001d8528000004850008883c000011882c000005813e0000548b2e00000682003f832f00012c83feffbf802fc000002f0800019e00ef860001a9000898060006060604000c8a000681700000700704000f8105000002810004810780010083827c000502000181006081bfdf805f000005e00003e0000b000188004e850f0000019200048a606660020006847f7c05e03e05c000001f0580000780078787850001c01c71c0180001841fff01000182003281ef8001000283a05d00003bd8500000000001ffbee0b00fa07007030303030078e39999fffffffbf7bf77bff601e1fff40e3fe00e3fe06730 0),((expand 38 0x7fff010001ae0084a40a202002000481144040000000808a008a0a200b0004810b450050000000010114011414400d00068307bf7fbefdf7fbdf7bf7bef783bddf77bbf77bbeef70000686ed86ededd806ededd86dd858000000028028b40028b40b45003100018e0001ff002ea701fcfbc0030001b200809f022828800300048102000202280400108104505102000481040004045004001681a2d02d1403000684a2d0010003810a00002b821bb7b760030004811f7eff7dfbee07bef7ef7dee0003a0ef760ef77ddeee0000001a001a1bb61d0001ad002ba7b2000001b93f8007fff0000001fffe007fff000d 0 <<< 2))⟩
def plane55 : Rect := ⟨0,balance 0x82081f7e081f7df,balance 0x8208208207df7df,1,((expand 65 0x1e98024e8100019900048302400100018101218201e4810300000189003c810001b1013b821e6060020001b100048100088804c848004804001c89667304c0004c05015382033906400004001d8f7300007587000197000f9700e38100218c2400240200688132000202000883001e9a03cc0c0200018b006b8b990900020065820000006c826720c8000cce60060001830053816000000003000199000f8ac000000f8bcc00005f84002c846720cce6000000990099090a001a81183c03980300338230000000e7200500128100c0ccc2030007830f000025830300000032001200000060000001909000c00098604000000019ccc00242641e00018207ff0e3f060005 0) <<< 727),((expand 99 0x210100103000b81398c43b3232203ed3483482003fba3a203a20200030c43220348201a001681800001000481f9818001030222810100012782d9919101ff1c01c000010901bd810100010d86747440744040007807000886747440020004827da6906904007fffffff7fff7f740d000683766464407fffff7ff7da7ff7da7da6900f0004817fdee7b9cc7b9cc731887fff7f767f7676641100b1838808000f87c787cf1e380900ce8100088400108700708500b2830008868f00005882003282003083b4d20d208004000683000c88008284000683ffeffefb4f04002281002081eececc8ecc8c88060008850060810004817398e6310fffffffefffefeecf0c0005820ffffeffbdcffbdcf7398f0a000184006281e60600078000f7398feececc8ffefb4fb4d20fffefee8fee8e880e398ecc8fb4d20fee8e880c6469074404000000fc3f1f0fcf8f8f0fdf3e78f9e3c70f3c000481ffffe7ffe7e60706001481fff7f767f7676647ffffc7fc7007fc70071000058107c001005881fdfdd1fdd1d101f007000886d100003084fd00007984df69f69a4104000684df6901000381fd00005f82fdfdd9fdd9d99106006586ffdff7b9ff7b9ee73108006083fbfba39d9f69fdd18060483f1f9f1fbe7cf1f812000f81fbfba3cf73fbb306000781f9f981f0003fef73fffbfbb3fffffbffbed3ff12000482f9000001810014811c00000381f100002c82bfbffbfffbb8fcdd7e0000000001fffc1f0001fffffffdfffdfdd91a001982000c81dff701001685000e83000881f7e07ffff70400019dff00 0) <<< 42)⟩
def plane56 : Rect := ⟨0,balance 0x82086181f7df820,balance 0x8208208207e0820,0,(expand 78 0x30000018100558a08e20101de8501d8830000063c63c4620c8808110a000e83000a8207e6060201f38301f08101c7c71f18e31f3188e2310766464406440c0887d8140001840008850001810004817ff879807980000007000183000683000c813fdf603618003618070001810004813c7e3c7e38f1c6071c63c638c60e731cc6220c62388c401dd9d980198180001e00018c00108c002086000884001082000482cfcfcf00cf0f0006000189000c890001830006841c7f87f86c00186c06c0000a00018500088500488103e3f8f8c03c7c78c078f1c4071e38c0000e00e38c40e38c40c718c000701ce601ce6018c440006018c4418c441188000383bb03bb033000030330033b0059842200000b820031c472207000060007811c78c798c47b3232207ec3003000003f30301100018100048107e7878007800000070057828f8e2071c620e7300c6221dd81990199011023fc360360000318008685000884001082000481199819801980000007000183000682000c828e30030c00030c06004381000482f8807880f003880001c01c0188000e0380c0000c03008800707060006060001e00288203330300030000000e398ecc0fb0c00fcc0c000c60600616000c8107018000000001c00700018e00299f1cecfb0fcc0cc30600018f00138d77df9b0200018c000000018903ff01 0),((expand 48 0xf0000148e037d0100178e01dfbdfbbddc05000188004395007befef7dee0ef77ddeee0a0008987e606000600401339686eded0200048107dfbfdf7efbfdefbdfbdf7bffdeefbbddfbbddf77bbfff87806f80686ed1d0001f400409677bbeef77004000581004a811f7efbfbefdf703efbdfbdf7b03df7bf7bef707fe0f801d0001d1900018500148f0efb0100178e07bf7b077bb00500018800439501f7dfdefbdfc00e83bdd80a0008987e787800780400018300388f001a1bb603000481001fbf603efdf607df7a07bef60fffc0f7ba0f7ba0ef761ffe1fe01fe0001a1e00148f03d00100178e01f7ef7e007405002ca0fa07c07a0f8000003a080001a2001c85000186000b840f3fffc00300018307800000f00005 0 <<< 2))⟩
def plane57 : Rect := ⟨0,balance 0x820820820821860,balance 0x820821860821860,0,(expand 51 0x1ff0100019a0001ff00389403000303330400088100109403000001f700f78700000003f00003f03f030900798cc0cffe003fe067fff9fffc0a005f85c000c0cfff04000a8101c01c7f0300a5836067fffffc1fff0600048200006002000c83000000e00000e00e3f0800088118001819ffffffe07fffe0003e0fffe0000001e001e115000888180000288d38000038038f05006d83000194000a830f83010060841fff01005d813f800038001f8e07cfff800000ffff0e0013863fc0010008847000000f861ff03f0001f005000181000c883800000181000884000000780300058201fe03f80001f8000000000a 0),(expand 79 0xf0000001fff801fe3f08000b81001282023481cc3c33fc33040007830f000001820269810001870001ff003c81001c8200088500108b001e82300000048100088503303000030004810300030330040001c900cf85e00000cf8100c5820152870300009195f867e1f9f8fc05000b83000e853f30ff30f0cf05002188c300001582987867020004819fff9f987f0400ee81000189002782fe01e102000185000f81e7e61fe61e04008186190000798c00018f009384787f010004827800009284fffff80001f81fffffc0000000f8000f83fff812006a81ffffe61fff860f06000b81001284f3ffffffcfffcfcc3fff09001f8400f001001682f819f9fff9ffffffe1ffffffe7ffe7e61f1000128887807f80787ff8060001880fffc0fff061ff06000b830700000e8367e7ffe7ffffff8007000184001582033f3fff0000001fff801fe3f00001f00f000181e060ffff8ff819f87e7e3f03e0000d 0)⟩
def plane58 : Rect := ⟨0,balance 0x8228e28a07df820,balance 0x8208618a08218a2,0,((expand 48 0x330002148e1cf9cc19c803050008870002820000001803000385079f9e7e73ce7e00320ce41e0181981c0000001c1300109100048701e60100018200068d00fc700201b883f9fcf9fcf3e7981e79cf9cf3983de07800c8000c8339007f87806000606600771f0001a30001ff00709bce00005187e40000048279f39f0019f00ce000e00e00e00000c0c0c0110008870002820000001e030003841f3f3c81e79c83de00000c87f80006077000000fc0140001bf0045a33c000000380000333030090004820c0c0c02000d82f01e0003c00000070700018d00299f7bfbfe3f3f000c06000194001487c0000014850300000186fc00010001880fff01 0) <<< 150),(expand 88 0x800019f8007fff06000b8100128673cc0c003000303307022e83000181002e8201bd8301b9813819e1e601e605003f880004847f00000581fff83f02005781060006067f0400088100188400000006030004810e0006067806787980080001930008891e1ffe1f03000a820003e0fffe0f05000682c01ffffffffffe070700388500108e00c08400018300088500a682000481c000c0cf0004000c817f00002486000c840012851c7e001c7e07e006000981000001c00001c01c7e0800108d006084000481c0000003c003c3ff07005481c10000058200000007c0007c1fff080003843fffc0f8006000183c00ffffc03fffffc07ffffc07ffffc0000fc0ffff1c002284ff07c3fc03000782cf0f010010837ffffc1fffc3ffc3ffc0090001960008811ff80fe07fffe0003e0fffe0000001e001e11100018f000482180018198004000195000888780078787804000a81f8000f83e004001a810781800000007f80fe03f80001f81f81f8100097810f00002095f0000007833f00000184002aa66000000193001490300000018f3f87800000180007ff0009 0)⟩
def plane59 : Rect := ⟨0,balance 0x8218628207e07e0,balance 0x8207e0820861860,1,((expand 76 0x30002128201d7ad7a0057800000030900018200278700578838000011841c0001e181ea07406a0e04003a86000887000001000482000000018161e0600200188200068500000003820000703f0070070600258c074001000581e800011d823a80001d030006810fa80100018b00108d002085000885001081000286000000030033000307001286000c8900098300068300098501c00070030001bd0022970eba0e000e00000c07004197000482071c71c71c70071c70070000066666660666060013000e851d0000b7820001ca007f97bc1c018003000b8260000001f7ef7e0077fffbfb83ffffe3fe3803fff3f303f3030003d077fb83fe3820000481000066666660666060000900038138e38e38e380050023853a000005817a0000298407ffffc7ffe7e600003fe3f303b80d0001969fffe7c00004000581ff0101000b828fc0003c003f05000181c7fffffffc1e1fff07 0) <<< 218),(expand 82 0xc00007ffffff050009810ffff0000ffffff3ffff090001ac0147940100000197000c831c01c0020006851c0000018b00358b0170000f0000f0001f0800168117c00001780400209a0010840f300f303f040008870f300100018200188807e38007e3803f06000c8300908707e30100018e0010843f0000048100088603fc3c020001810163871fff83020005843fffffffc7ffffcfffcffffe01ffe067ffffffff7fdfdff7efefc037dfbe02f8000037bef02f00002f7df01f0000377b82e0002ef78135000191000887800181998004002b8171c701000381070000218201e001e1e7e5fdf01780f81703c0f07c0000001e001e1e1e1700088500b781000187000c820fc0fc7f030006840fc00100018b00a78a3033ff800ff8001fffffffdf80006fbf7c06f7de05efbe06ef705def05def03fff20000f81001481003701000a8470071f02004e83fdfbc0bbdff0050008851800181903000c81000038000038038f070008810f1ccf9fbfbefef7defeef77ddeff80000007800787f1500108160006002000f8117dde001e004000a85000f863de05fbbdde005000182000f8903df7702000188030001 0)⟩
def plane60 : Rect := ⟨0,balance 0x8a0860820861822,balance 0x8228628a07df824,2,((expand 56 0x3c01c0003ff0502b09100068278000080831f0000308e1c0000068280001f0201e48101cd830000007fc004022e840001860018940700000191021b8100268c1f00015f831ff00ff000007f03ffc0fc003f07fe0f0f0001b2004a87e000001895000c8800f48501fc0e3f03f10500108a00408803fe01e1fe01fe1e07002e878007e07ff8007ff81f8007ff003e0ffc00ffc1f01300018b01ff010001a6002ca73ffc010001b3001682030000538c00030100b3817fffc03f800003f000fc0fff03e007c1ff10000197003f9e000683fffffff000ffe007c00003c03c0000003c000381c00001c0170001840023970fc0f8000f0000000e080001963f80000000380006 0 <<< 17)),(expand 72 0x108080080008820245090003810800000018601800100009000681001f820e1c21c4201c8808001c090203810744040003000a820be60602007d8200000002c2c30b18610b318862100b664644064404000bd860060000061c000482fdd1d101d101000601768400032ef8f980f9818000f90a016482000682015b81035bcf60f61800f618080146836c360c361830c3630c60c6184366330cc620cc621884036cd8d990d9919100d91f0001810004810008840018810a00000481cf8f8a0f8a0a000601818200048100088400e8810f000004814a45c5cf05cf0f0007000183000683000c8900e08206000006830220000045ac3783786c03786c06c0000f0004810008850332022003000481018c40108042ed819b019b03320c000582c308416b300c6600c66018c40b00038101615858402c2c184058b0c003061840b2c600618c1400e28485861630c6166330cc6216cd8d990d99191015bcf60f61800f618018000012ef8f980f9818000fdd1d101d1010000c18c198c41b3232201ec3003000001f3030003a20200030c43220300000300020002150008981000482999191019101000600cf81010898998099818000998180010c003c81c00000068460404000a18630630c00630c00c0000e0004815800b001801600c00c01802c000000c0000c03008058303060306060401c002d82058b18b3198b66c6cc8ade7b07b0c00977c7cc07ee8e88061986cc87b0c007cc0e880c646006040427000196002993165996cd95bcf612ef8fdd0c6c7b07ce8cc320120001920128a43655ad8b5948bdd72edf59765bb616bade2997177eb5b56f4bbf33cfdb800021 0)⟩
def plane61 : Rect := ⟨0,balance 0x82082186079f7e1,balance 0x8208208207e1861,0,((expand 51 0x1100002283e239102003000482017681000f820e3c63cc623d9919103c09000885002e84001f8803c7c71038e3107398063110eec0cc80cc808811f81400109a0cc001003f93c70000468e7c403c407801c40000e00e00c4000701c06000060180441600209c00539b01810100018800249e0380380200019a0020820c0000c0000805004a820e0000e00004000c8118000003821c0000148107e200f880000078800003c0000038800f00018300028271cc00007000006007000884180000968838000001e7002fa71c00e00c0c040001a80029a301c660020001a2e03ffffe067e7fffff0fff3fff0fffffe00011000181f1c0f9ffff1ff033fffcff0a 0) <<< 63),(expand 72 0xbd856f819fbbeffff08026c813033f03770000168a0080254814cb8bbf80ef7eef770ddbdbb0e0516b16badf00013000481022e2effefefbfbdf7b83bddf77bb8776f6ed86ededdb8ff7da8daeb58daeb58b5d6f9fff1f749f7494cb92a0004810008850002022e03000481a2d62d75be067e7ff8067879820c0006844045c045c5dffeff7eff7dfbee07bef7ef7dee0003a0ef760ef77ddeee001c1dda1ddbdbb6001a1bb61bb7b76e00e3fc3fdf6a00c36a36bad63800088500108b00208100004000404505000886145ac5aeb7c000c0cfc0cfcfff0000c0cf00cf0f304015009481000c8bc376f6edc00001c01c7f801c7f87fbed40000180186d40186d46d75ac01c006c814003437603001081c1deefbbddc0000003800383bb400383bb43bb7b7614000581074000741deec00600368137b62d6000775cbb3ff7fdfdff7efefdff7dfbefefbf7dc0000f40f7dec0f7defdefbd22000b81c0eec00000145a06013485452022e03dec1deec0034376c7e00140145a110004810808bfdfdf607bef60003a0ef76001c1dda001a1bb600e3fc00c36a00c36a00a2d6067e067c067c04520290004810008860000080200048228028b58001819f8001819e00b000685686ed8000038038ff0000030030da80e006982700070776804000a810e83bd020060830e86f0280006ebd344fdfefdfefbf7d80001e81efbd815000f820014820049855000003381100008003d0001d0000000d0070c00048210000002822800180200038270000000680000380000300a000581000d81f80001fbfbe80001e8080001a0001c8500018800098207ffffc003000181e07ffffc0004 0)⟩
def plane62 : Rect := ⟨0,balance 0x8208608207df820,balance 0x8208608207df820,0,(expand 73 0x30000598309c9010012850cf33c0200a48a073e73067330cc90993009000887000282000000060300038201e7e79f9cf39f800c83399f8060664f00484c9f00000716001090000487798001000183000689002d813e7f3e7f3cf9e6079e73e73ce60f781e0032000320ce661fe1e018001819921dc1c012001213263f1c280020a4000893cf0f0100019f0098870240024264c01c7e07e0090056810300030332400383b803b8000b0109820640006419ccc003c3fc03fc0b003481339200000012000003f30000003e7e7cc07cf9e4079f3cc0000f00f3ce40f3ce40e79cc000781ef001ef0000062c0032833906430240040004821e7ce7c0067c0338027803803800003030301100088700028100a58100978607cfcf2079e720f780000321fe000181dc0001231300109000048719800100018300068800498248038e020008816000707003000881c800787803006d83fc807c80f803c80001e01e01c8000f030f0028860f3c0f0e0e00000ccc0ccc0a0008840300000c85078000f0030001a50012891efee00fcfc005000183000d830199999819981806000182f00001f07c1e1e1e1e0009000781f8fc7f02000882e071f80200018203ffff1ffffffff03fffff8fff0c 0),((expand 66 0x1390100128506660100668b000000ce660012132008000887000282c00000af893cfcf3f39e73f001906733f00c0cc9e0090993120010910004870f300100999303e7cfe79f3cc0f3ce7ce79cc1ef03c00640006419ccc3fc3c030003033243b8380240024264c7e3270001b7014a8119e1010164ae4800484c03000882004e8400f8870c83399800787f807f08003b820036810f03de003de00500478a07cfcf9800003c80f3e7980a002f87064240020022830000c800480400048206060602000f82cf9cf800cf8067004f08004e8cf000003f892400004283f901e40000001ef00000643f0b00109100048703300100a493090071020008810c000e0e0300088119000f0f030094830f901f007900003c03c0390001e00d00528d0781e000000400128e1e0000019d001d9503de0001800400018e00098403c0010001831ff000fc7ffff0003ffc003f3f807fffffe0000007ff9f981fff000fcc0fe3fc780021 0) <<< 59)⟩
def plane63 : Rect := ⟨0,balance 0x820861860862862,balance 0x8208628e0820862,0,(expand 97 0xffffff0200498101498a00018b007b8307f03f0200028b060000038770000004830155817c0001022e8181ffffffe0040004987980010006923f1c0100088400af831fe1010060830ffc1f02001582fe07ff81f8007e0600b6823f000008b0015883cf0f01000c9f0092851c7e07e30300109503c3fc03fc3c050001840086817c1ff801ff8305015689000fc0fff000fff03f000f0a000783c07f0100bc85002a8a0007840017833c003c00000e00e00e030900e08107803f020001840061830700000384008a810004830ffc000001fe0500b281007f0100049b19e00100068e003f81038f01000888787f800200ad848300001c851ffe01005d8180ffff020001870fff010071873f00004983007007007030050002813f0001f0000400028c180000038738000004837800000581000e810ffffff9fe03f80001f80900019100148f1fc00100018900088301ff01000182e600001ff00005 0),(expand 66 0x300000183000d830fffff00fe000006001782ff0f00f1f8e00e000003cc0c0b002f820700002f8600787f807f878000038fc0fc7000fc700700000019e1e601e60619000581f83f0100018101ff0100358f600000048100000006066006606000090009810006830e00e38000e380380000090023903e0003e0f804000b81fe07e07e07e07e0600019f004f88000884004382000481c000c0c00004000185001284000c8b0009811c00000200098201c00001c01c05000183000c8300088500068100048103c00100018200058b000007c0007c0500038803ff007fc000003fc00001fc00001fc0000f110013813fe1c01803000d813fffc3fc07e380060123821ffffc1fffc003c3fc001c7e07e38000cf0f110001e10031a7078fc1e0007180060001aa002aa17030001cc3e00500018e001490300000018f3fff803818180e67ff0009 0)⟩
def plane64 : Rect := ⟨0,balance 0x8207df82081f820,balance 0x8207df820820820,0,(expand 85 0x18003b0741b0e0d0d0b1c61851851433330300030000003efbbeddbfb5d6bfcc0c003dedeb5e001dd606032a017184016d82d8000e8000d800700068006800580380300300280300280280181818181c000981760001ae82018887018087000283014781c0000a020006830a0000ab81372000001c0000001a6000001a0000001700000e00000c4017000a813a0000118177000014810f30300030000000e773a760000001380f00018100108d000185000885000181000485012881f0000000030031824b61801800015806000c886100000c8201a120800800018807000c8102f48200200001e007001083034c010080810364cc0c0300108306f264240024000003a4090036850ef3398260002600000007660b000b8100339e7027000027070122823bdbf6bf981bae05033bcecef3a7674ef31000019a010084008f90004b81000000100000050057811200000f8101e6060004ece3b38000130a00018b00798b016c3003000005000685006d81000001006d810085810069818000000200658304c00000030060827df800cee74ee700000673ce04e0000e00598100268a0c0000188401e60009c098000900030008002002006010000184003a837cffff9d9c0673ce0667304c00064c848004998180069040042410042410016c3006210011820793cc120610104300000001800c00018203006698000ce4e90e0004c20000cf33c993d2184bc00000039c9c2580019960603cf9cf99cc193212661a410910905b180031 0),((expand 81 0xffffff8f03000985fc00016b8103000013863c3c3c3c71c71c71c71c09000191000387e00e010002841e00006b88000681e000000297800101000682b000000688c0000380000390060008840fc80000078000000798090149811fcc0000000f05000c8109fcf9fcf000004e070001b70006ac7000004783001084f300008082f93303020010840000000c99090009000000f90b0034a0fe3c0033f3fcf9f9f3f0090001820fff01000185004c980600008f90004b8104000002002f820480000200f881798180013f3c04e000040900018b00798c005b0c00c000050006844000006d81000001006d81006000000300698120000002006581001a813000006082ffff8f33f9f3f9e7cf019cf3813800010f00598100258a03000017840000798002702600024000c002000800801811002f8901c7001e67e79f9cf38199cc1300019321200126606001a410010904010904005b0c012200018500308101e000048104001e832727096000660000000673e673064c8499869042442416c61700018218000003393a43800130800000003264c00011 0 <<< 2))⟩
def plane65 : Rect := ⟨0,balance 0x8207e082081f820,balance 0x82081f820820820,0,(expand 76 0x2c58607bf7b077bb0eed0ddb1f80050051683c0000003c000000efbbeddbe05168c000c00210001ac01769b500001000681001b83001f8500df8201a101006a83000001c00301068107410100158401780000001e8170070071812f770100209600118c00248d0f000008845a0000018100b7830700000186003d8c7e0000018200e08274050100108a03b801dc030010891de802ec03000186008984f7d0017b03000984bef001008e8540c0000000c000003d0743834700014c000c003bdbc0b8181a2805037bdedec02f6f4022004181f4000740038003401c08000885003184001c0000a0006006003b8405e800178007b700000003b6000001ce000001b41300108b00ad8300118400280000001805005681000183000d8400068168a001000883703801000883e858010016851780000001e82e06006581de805e0200018e000484e00000000c04000d810bc0b8000b0007000a080001a8000881030068a0140ded8b400005d00003df77dbb7168a0700030003bdbd03818180001ffdfbdfbbdc1b7616ee02d14014003f000000078000000797dc160e1400070001800180000000000ffffffe4b 0),((expand 85 0x22e821ffffe02000a8103fffffffffc0500018501bd9200328dc000000782400000088101bd825f017800017000000008001c831e6060020001910192810000000200038100000056c3003000070003816b45005000040001810004826dd85800580000060017810dfefdfefbf7c06f7de05e00006ef705c0005c120001af009497000c8900828300068305168168a00168a00a00000a000182000481000885006081000481ddbdbb0dbb0b000600018b0029967ffff80007fffe3c003bfbfefdfdfbf00f0001830053900b0000000a04000e8401e60100328801befef7de06ef705c0006dd85800580000006b450050000056c30030000061e0095810085890061890100007981015b0c00c0000500738301ad1401400005006d83600000020004810100006584c1bbdc1700000500608101ffff8f3bfdfbfdf7efbfdefbdfbdf78110000f89000002c003001a87036ec2c0005a280207000d82787901003d84006b811e0077dfdefbdfddeefbbdc01bb7b761b761600036bad1ad14002d75b15b0c007981210007822c2801000f8406dd8002000181000f8300006ededd80028b40b4500a000c81b62d000017581806001381078000000001a00a0001bae00000000376c0145a0014 0 <<< 2))⟩
def plane66 : Rect := ⟨0,balance 0x8207e08208618a0,balance 0x8208608208618a0,1,(expand 47 0x33c033c0780001e1e00198030b0007813e00ff020001f8002ba703000001a50001ff00469001c000c000fffe00e06060019ffc0d001282ff00000481000681002b826fdffc1fffc3ffffffc009000884600000da9200d284030000cd811df8001780070500108c180000108c38000046940001810004827800787803000a81f8000f83e0040012810300005f80be01f81780f80f81f80d0007827f800100239605fbdf0001f000f0fff0090001ad00128d17800100018500078201e0010001810dfbde0003 0),(expand 78 0xf033f3fff07ffff9fffffffe3f0c021d820ffe0100019000088166000176840001810157810003851c71c70200018401fffc07e07e07c1f07c1f07870c0001c4003894030003033304000881001094030000209c0e000001d900ed8503f00003f03f03060048820f00007689e067fff9fffc05000b82000f86ffffffc0000000c000c0cf0a008389606701000482600000f285000688e300000884e1000053881800181903000888180000798c000c8f0067830010847f0000658600018f0083821ffe06020035813f00000f810042833f00001784f000000382f0fffffff1040029811f00000185003a84000686f800787ff87ffffff8038ff80b000183002a811ffffff0000ffc000108000f82001fffe1ffe3fe06001d8300038178e000007fe0000fffffffffe001e1ffe00e3f12000182fc00000f00700006 0)⟩
def plane67 : Rect := ⟨0,balance 0x81f81f81e7df821,balance 0x82082081f79f821,2,((expand 36 0x3030100128b047118020001870004810c023182311800000008002e8ca3a28e84518e800441188e802022050004044e81048000000400000600412c1e00019800429a030000248c0a301468a3028a11a1146305280a00110001104623140001cf00209d000000020054990220002208c46006004a83750000a2028d1460000500514220514234228c6000280a5000a5011a00308c1100002199142340022004002ea1051028a11052800001100900019f003ba444000013822a0001440000a00a28440005014a0d0001a80030a6a8000000a00005060001c205400002 0 <<< 9)),(expand 72 0x10003189801808198626df0a00f1821800000038e2381107000681001f821e3c63c4623c8818113c090203810f44040003000a821fe6060200bd82060001af82c7c71f18e31f3188e2311f6646440e440c089f1200208100048280000003fdd1d101d101000a00048107fff9f981f981800108007e81800000068491030227ffdf61f61801f6180180000e00048120000000fc7e3c7e38f1c7e71c63c638c7ee731cc623cc62388c47fdd9d991d99191032200048100088500c2810004817fffbfba3fba3a2007002282303001000886303000020004823fff3f300301d1810198823000000683000c880082833e0000068372206044ffffffbffbec3ffbec3ec3000f006c810008843b3232207f04000481798c471188ffffbfbb3fbb3b320c000581c47d01440400078f8e3e71c63ee731cc623fdd9d991d9919103ffdf61f61801f61801800001fff9f981f9818001fdd1d101d1010001c78c798c47b3232207ec3003000003f3030003a20200031c4722070000030002000230200000002000003e3f8f8fe3c7c78fe78f1c7c71e38fef3ce3ce38c7ce38c78c718ffef73dce63dce63987f000481008186e7e607e6060005007987d86006000004000682006d8a6646440f03000481006585b9cc73188f040060821cecfb0fce8c030001f1f3c7de79c7fdee7b9cc7fff7f767f7676647fffff7ff7d87ff7d87d86007ffffffe7ffe7e607fff7f747f74744078f38f7398feececc8ffefb0fb0c00fffcfcc0fee8e880e018ecc8e00000fcc0c000c6460060404000000f8fc78fcf1e38fde79c79c718f6e0001831e001fdc0004000e81fbfefffefffff8fffffffcf7f7ff7fff77dfdb8f9f79ff7b9fffdfdd9fffffdffdf61fffffff2500018903ff01 0)⟩
def plane68 : Rect := ⟨0,balance 0x8208628a07df821,balance 0x820860820861861,1,((expand 54 0x3ccf010004850000000303021c81cf9cf99ccfb3030600088801f9818001800502438801000012847980e6073ce6000320ce400a001091000482199818001800000600018300128e000e0100248d0c8000c8320401878100079800003980001c81c8190b0020a4007586006d8500698130303000030001890024a0070000018d006a9019000005830000000190040013830003820390010007820038830f300100318ae0000002810e799ecc0e00000c07000482079f3907399feececc0ff8e00e00000fcc0c110001e30037a703800003f303f3001d9c0181800c0001a40029a03803f3f000c00500019f1fffffe3fe7e7e039fffc0f83ffc001c7e00cfcfffc1e03f07ffe007e7fc001e 0) <<< 138),(expand 81 0x22e810001a400028c060000038800048407800102028201ffffffe0000500049a7980010006933f1c0100088500b5831fe101005684fe07ff81f800000ffc1f0901d3830008b4009683cf0f01000ca300f1831c7e07e30300109703c3fc03fc3c050033897c1ff801ff83e006002081c0000fc0fff000fff03f0900018500b8861f00000187000784008b838030010061811fff03e0003c003c00380900028b07800100038703f00100048301fe0100ea8107ffffe07ff8000600049a19e00100068f003c81038f01000886006b81787f01001c841ffe00000f83ff06005d85005982070000148c0f00005d90003f070200028c1800000387038001000483f80001f8000f80000000780a0001811fffe07c003fff0600018e00148d7fffffc00300018700088301fc01000182ff80001ff00005 0)⟩
def plane69 : Rect := ⟨0,balance 0x82182081f7de7a0,balance 0x8208208207df7e0,2,((expand 41 0x6100000183000495000686300000068900088a380000ba850001820006820800000c810787c387c000187c0700c5bc0100000188000c950191890001890014907800002d903c000001840007830300000b820f08000007080500dac601028403000001ad0001ff00229b03c003800300018f000e89f0e00100018803c0fff3f800f1f80000ffffc0000d 0) <<< 691),(expand 72 0x4404000f1e31e6311ecc8c881fb4d20d20801fee8e880e8808001c711c881d20801c00000008c0c00c00088200412d000481da690690400ffff7f747f74744070d01af836646440f0301bd81d1010003e3e38f9c718fb9cc73188f0e000481000885fdd1d10103000481fdfffdfdd104025981f69a41a41004000683d9919103fffffdffdf69ffdf69f69a410f000481ba3a203a2020007e3f1e3f3c78e3f79e71e71c63ff7b9ee731ee731cc623fffdfdd9fdd9d9912500088400108fbfba3fba3a2005000886ba3f010058810032820030833ed34834820005000682000c88008284000683ffbffbed3f04002281002081bb3b323b323220060008850060810004813dce6398c47fffffffbfffbfbb3f0d0005829818001e3ce3dce63fbb3b323ffbed3ed3483fff3f303f30300038e63b323ed348000000003191a4180011000003f1fc7c7f3e3e3c7f7cf9e3e78f1c7ffbef3ef3ce3ef3ce3ce38c7ffffbfef73fef73dce651000481ff9f981f0300ee81f69ffdf69f69a41f0700f781e7e607e6060007c7cf1f79e71ff7b9ee731fffdfdd9fdd9d991f1900088600798d7da7da690704000682006d8bf7f767f767664706006586fdee7b9cc704006082e7ffe7e607cfbcffbdcfffefeecfffffeffefb4fffffffcfffcfcc0f3dcfeecffefb400000000e767da7e606698100fc7e7c7ef9f3c7ff7de7de79c73b001c81003a847da701000381f700002c82c00000001efeffefffcefbf365f9fbe7ff7de7ffff7fdee7fffffff7fff7f7671f000c819f7fdf02001684000e83000881dffdffffdf0400019d03ff01 0)⟩
def plane70 : Rect := ⟨0,balance 0x820820820820860,balance 0x820821820820820,1,(expand 63 0x3f000032851f80000003040005813e00000191017a81000185015786001e901f0000a4827801fc00000400018b00e38f030000019b00fa860000ff0200c88507000006813fff01000581cf00000192002ca71c7e010001bc00cf8d7c1f01000186000c8500000fc0fff005005c84fc07ff020026847ffffffc00ff8006003581000181ffffc003c01c01c007000a850100005d857fc0fc0007c005000488600000068700088301000012830fe07e07e0f83e0f83e0090008961800000c903800000c88780000018b0005840f800002000382ff807f800003f8000108 0),((expand 45 0x2781000b82017381022e8100178401a18c0010820004820c000002022281001f820e00000e03022e930001f40001ff007da3fc0000003c04000b81ffffffe003013c818fc7007000007e606000600000000d00018200fa8130000000030004813f303f30300005001f81f81c7e07e38007e38038090001870089860001ddfc000f0003000b84e3f1c002007081fc0e3f03f1c007ff9f981f9818000d002585f1f8e07e071f8e071f81f8e00033f3ffc3ffcfcc03ffcfcc0fcc0c000f1c000187002a85fe3f1f981ffe000307000b82c7e381f81c7e00cfcfff0fff3f303ffffffff81c7e14000184ffc0f9ffff1f8033ffe0fc7ffffffffe3f1c0e067e7ff9fffe073ffcf1ff3e1fff20 0 <<< 23))⟩
def plane71 : Rect := ⟨0,balance 0x860860820820860,balance 0x8208208608218a1,(-1),((expand 67 0x7f0000018e02578500000002026881007ffc0003e000f00701ca8d022588000481e07c00003ff0780007f80901d3811f000001a90001ff00c89d03c3010001910167810f83c00003c003c3070058873f00003f03f03f03e000000f8000f83e0f00b68100fe0302009e81ffe00e0001e380703ffff803fc03fc030f000b843c0000cd8100bd850058827fc03fc03f040089810100000181011089001e873f000004817ffffe07fffe0ffc00003e1fe0001e0e00018d00168c03800100768200638cf038fc020008850ff80787f80000000708002282fe001f81fffffc00f83f090001827800000fff0400108affe0f00200558c7f03f07c000f000f0700388f700000258470380100048201fffe000000f000001ffffffe001ffc00f8000078078016000185001d88f81f0001e001e001c00000001c0c001c820001870e07f00000ffff03800078e01c0ffe0f000e0012 0 <<< 20)),(expand 45 0x288181170117177f9e6793370030df8117177f01b8000bbf8007e3f1b00178218001819f804e74ce670993933700d01bd81004590022e2efe004c0009a738000982730000484c984c9c9980160004815103022e288080028002022e0b00048100000404500450510208005e941327266e03000481c000c0cfc00264e249934e0124a64a69ce0001204a6604a6699cce20000012001213262200088100108f00c0830001d600bf9504c0004c13040046810400000189009194ca204045e727097022e000b87c0c001281c08a0a2050004045d34cd20a001d824045004505102288080028002022e4c94c894cc9125264c01700418a1141440808a0a200a2020008a202000a000808b8989260124a60001204a662000001200121326026000481180000001000101140080067942284001004800140080102040004898412249842084884929844220884488844912998089091209121224891212249224a4c983200128220228144040010009008000f8400000009000091000000900a002e97480000138f40000001b9800000080000040007 0)⟩
def plane72 : Rect := ⟨0,balance 0x7e086081d79e760,balance 0x81f79f7e07df75f,2,((expand 92 0x8010100019a003a8b10000004821000000281000681100000038218000008831c0000001804000b81070f0c3c00043c06000185000884004382000487e60000338190400100068301d682d800001982fc00000883000066060301b0827700001784010839c07004004e82f08070f8e1c30500018d00108d00018500088d003d82033c3c0201898541201202000c8901328661b01b02000c8571f81f8e030060880c0cc00cc0040001840056810e0ee00ee00400308a210001c0738007380e08001a880785e1e1000000e101e3c70f1c38610e004697c00000d781e0000100018c0008810002820900001e030003810fc0000d800400019b002ca70e3f0100019700538d0100000f83e0000038c30833303008000f85400c01000581070000018b00088100028208000060030003820e00000c03001b9103ed3f30034c080600019100128d1f7e0100018c01beefbfffc01effe7fffffffff0000e 0 <<< 6)),((expand 53 0x1d0d0000000d050010861e830100178a0fa07a0003a0000001a0090001fd0073885f400100209900118200158160600100088400078160000004826000000184000983000682000c860156840700010006850700000187000281000481000886380078020004823c0007c000680058005800380b0005843e00006c0005c0005c00030a00038206fbbebeef8000006f000005f000006e00005e120001f400128138e00038e00e05000981038000038038e006003482070f0f0f0300048100001fffe07c3c3f1c03fe00df00de02f80dc0bc0bc07c0d82e0b8000b8000003e0d0b0b070b07070f2800288400000030003033c033c3cc0bf7bf77bff6efefffe00e3f03f1c0e0678798606787986f8023002c8100001efe3f00079fc0000f7f7dfdefbdfddeefbbdffdbb7b77fb77f7fff0000070071f80071f81f8e07029000f812fb8000000040004810600d000001bdb0000000b000007beefb76e00000e000000077b7007030371c03ffbf7bf77bbf6ededdfc00001c01c7e0000c0cf33 0 <<< 23))⟩
def plane73 : Rect := ⟨0,balance 0x7df7e0860861860,balance 0x82081f7e186081f,1,(expand 68 0x984f07f01000181016a91fffe0ffffffff1060001880001ff0010b00333333303000481030003033304002482e3803802000682000c86011a830e00e3020006850e00002c880001833c000008873c3c010004823c0000878500019c01118bfc0000019000028400001fffc3ffffffc01c7fc7ffffcf0e00048a03e001e1ffe1ffffffe00000e00e3f000e3f03f1c0e067e7ff180001850008981819f819f904001881038ff802000683f800006d85001082787ff87fff04006583004181f8000f83ff04005c8a000f9f80030001851ff0fff1ff1ff3f3f3f3ff0a000284000001f000f0fff0000070071ff0330e00048a38000038038fc0001819f80a000a827800787ff804003a8b01e001e00e00e0606060600f0073333f1ffffe12000283e000600200078201e00100098403f00100018e018000001800060f0008 0),((expand 49 0x30000048203000001950001ff000683013c820300000181014e8701ffffff030001aa0088a7600060020001870019907000000381070000018d000682780000658100018d0003827e00006d831fff0100019800118b066001004183000c861c01c702002486780078780300018100278279ff0038000c00003fe000007e070d003787067901001e83e3f0010016813f878038001f8e07cfffffe0fffe001e1fe011000b860fc0010001873ff80002 0) <<< 1500)⟩
def plane74 : Rect := ⟨0,balance 0x7e086081d79e760,balance 0x81f79f7e07df75f,3,((expand 77 0x10000019800738d020000048202000002810006810200000a82030000088303800000030400b881e1e187800087050001890010850004873cc00100068112080100068301de821b000006811f8e0100279407380e02000d831e100e100000610600019400208d000892678798020030850824024103000c890172850c360361030031850e3f03f1030001a2011f86380e7000e70400c98b0c0000c283f0bc3c2000001c060001870018941c000103952000030200098501f8010001b4004a8e01c70100018f0036942000000d840718610666060500118de0000001810021910100000c030040850100001a917026000069800500019100138d03efc00200018c3701f7ffe0001ffcfff3fffffe000d 0 <<< 17)),((expand 60 0x1d0d0000000d050012851e83a00200178a0fa07a0003a0000001a0090001fd0073885f400100209900118200158160600100088400078160000004826000000184000983000682000c83001286070070020006850700000187000281000481000886380078020004823c0007c000680058005800380b0005843e00006c0005c0005c00030a00038206fbbebeef8000006f000005f000006e00005e120001c8001e8ccc0c01000481c0cc0002000482c00000018b00128138e00038e00e0500098100038000038038e007008c81070f0f0f030004810000001fffe07c3c3f1cc3ffbedf00de02f80dc0bc0bc07c0d82e0b81e0b81e0783e0d0b0b070b07070f29000f813bf7bf77bff6efefffe00e3f03f1c0e0678798606787986f8000001a00088400001efe3f07879fc0600f7f7dfdefbdfddeefbbdffdbb7b77fb77f7fff0000070071f80071f81f8e070003033c033c3cc3031000f822fb82ddf030004810602d000003bdb0000000b000007beefb76e00000e000600077b7007030371c0fffbf7bf77bbf6ededdfc00001c01c7e0000c0cf33 0 <<< 23))⟩
def plane75 : Rect := ⟨0,balance 0x79e7e081e7df820,balance 0x81f7de7a07df7de,0,(expand 52 0x2c5850002022ec6c71818e31b3188e2311b6646440e440c089bda690690400e90400c00825bf74744074404000f4404000c000808be3c63c4623c8818113d2080180104be8808001800101178e23811380104b8001011715400048100088551000002030004812410020020962efc7dd07dd051000d000683110302261bcf68369a40369a402410020f0004814045cc662c6618b1c60000620638c606330cc6220c62388c460cd8d990199191022000048200088500108d00000040030004810008868a0a000200048100400412c045c5cf80cf8f8a000c001284000c891048048000400500068402022042204044c00c3603600100000100104812000885033202204004000481300c6600c66018c440006018c4418c441188c0000003000303321900fc8a050000002c40c598c45b3232205ed3483482005fba3a203a20200071c472207482007a202000630300300022080914630000000c4c58c00000c4031638c03d0004810000000989862000062063300c6220cd81990199011021bc3683682403682402400022e7c7c507c50500290004810008861100000200048102080000000808981990199011000d000683404008018630030c20030c200208000e000482018800060180c0000c03008800303060006060401300338103018000c0c080c0004004100133232203220200061986cc87b4d207ee8e880c6469074404410000188018803001882e00018d002a9e0c6c7b47ee8cd3a2400800018e00148d030fdba00300018c0820245189825808b9962edf000c 0),((expand 40 0x3000001cf0001ff0001ff000683008b821f0000128b0fe3fc78030001b8002099030003030300018500529138000038038005006b91006c8203c001000183000583e0003e02000382fe7fffffff800003f00800018d001c97303301000185002590c003c302000e820300fe03f03f0000f83e09000182000f8a0033c00200288a3c000000fc003067ffff07fe0000f00e000c887e0000018801ff0002 0) <<< 41)⟩
def plane76 : Rect := ⟨0,balance 0x8218a181d79e760,balance 0x81e7a08207e07e0,0,((expand 107 0x10000128e2100000185009c8940840100208110000004821000000281000681100000038218000008831800020781000b81070f0c3c00043c060037834400000888440000048801e60101de819000000687d86001001982fc00000883660601000883770701017585f0f870f8e1c3081c700700010839c00e00018500088500108d0101820228280200088d003d82033c3c02000b844120120803000c8e012e8161b01b02000c8571f81f8e03005c880c0cc00cc0040010870e0ee00ee0e005000184004a840f87e1e1000000e101e3c70f1c3861000038038e00038e00e000210001c0738007382100018500508be00c00c00800c0c0c000c00a003783006883140000048214000002820900001e030003811e3801c700039c00000007700000066000000fc0000d80160001890010850004876780010006810824010006870c36010006810e3f01001993380e70020070950038e0000038c3083330300a0028810700600600400c0c0c080006821c00003a82400000048240000002820800006003000382c00000018000000e00000c0a003a817003ed3f30334e8800000f0000070000381000019000138c01df7f6c0300018bfc00010001880fff01 0 <<< 6)),((expand 56 0x5000183812b4b400202b6813000000035d5740005a2810a0131811d7ad7bad57b76b6a978145a05a2810e0001a90133f001139d00018d0019aee00000018b00508a90000005817000000582000b869800000682380000078300178309d674759d0000009c0800088206d0b402000b86eba0010001d6001b9601c00100018a00658a000182006082004b813bdbc0b81800280500013a01380000138010000b871d0000018d00369a07000018891200000b8104ece0138070130600018b001d8c70274e74ce7048000007000003800d000186000a83027982400300018227200002 0 <<< 6))⟩
def plane77 : Rect := ⟨0,balance 0x81f79f821860820,balance 0x82081e820860820,0,(expand 59 0x188016c843fc1010001833f07c1f0f0f0f0f1c71c71c71c73330e0001e5002ea730300030030001910030a70180180000180500019901138e010f8204000c0200018300d881200004000400050001940003822300000703009d83fe3f8f8023c0000023080001833fff010001b000219c660601000196005f840c300100019100aa81818101006381040080800004001a8807ffffff8fc78047000004600e00e00e00298d000c010039840000000200438201e60001c0180001070001910056840408808000998106001f83071cffff1e00046007003c820100002a83000783800206050028831b000021828e23811300000300000003189801800180000cf8f18f118c102202661b00018208c0800003 0),((expand 68 0x22e810001cb01b28a00018f01338e02388900188b5800000182012181001e8b0dfefdf80301358703cc010001cc0130890168a002001d96bb0b000b030001830035a607fffffceffbfbfefdfdfbf00b0001a300f181008e8e010b830012845c000000050400018200d085790000019100338a1b0c01000c872d14010001840068831761010009830bdc170200168a01fffffffbfdfbfdc00800298d300000188802c000000a040008847800005a8db000005c8202d001000b82bdc00000176005001e8485ec286000300000ff80770a003881180000b85800a00607002d85b800580000028000010800088217581802000186000b8401bae050030001833f800002 0 <<< 2))⟩
def plane78 : Rect := ⟨0,balance 0x8608208228617e0,balance 0x820861860861820,0,((expand 54 0x1d000001940001ff0020af01f286600001ec81000193000983000685700000019e000c8500088878000001890005907c00000685012d81000f8317fbfefeff8000007f080001ba00219a0c000c0c0300229ae00000e00e040001a80003810fc001000883fe00003d851f8000000001c0000000180a00018e00088bc0cc01000a830000038038e0050057840f000f0f03001b810f01e00701818000000ffff80fc0fc0003e0f812000f810031823f000004811c7e000000cf05002181c003c3fc0300018207fffe001e00000e00060007f0f0070303f1ccff130001830603000000600006 0) <<< 63),((expand 46 0x34e8902000191007a9020101030030004813a000360000000340034002c003803003002803002802801803030302030202010200175a4400000c003000685400000038201c0000180040001c60001ff003c97370000018d00bb8101c618518514319981800180000c0001a7000e9100088500018100048200000002820a0000060003050006850a000003820e00000c0300019500978e0e30c28c28a1999818001800000181ddf6edfdaeb5ff74f4cbef6f5afa65eeb97620004085804040c003000481740006c000000340034002c01c01801801401801401400c0c0c0c080c08080401f001084e86fdaff74eebd36400800018f00138d3efedc0200018900088101100b176f800000000001f7fff80d 0 <<< 5))⟩
def plane79 : Rect := ⟨0,balance 0x82081f8608607e0,balance 0x86081f82185f7e0,0,((expand 63 0x4410100018901ab810001b9004d86000c8400088401a68280000002000f8101368700068200ef83000f8601c481011e86014b850012870502850280000028070001b50001ff00928204000001b400af8100878500000002005d810400000188000c8500088400e5810100000483a200003384b450010006874820010006812410010007812a828002000883110101006d840a500100168b05552c9a0a050a0507000185003085014000a00000000a000200050008010010028000404080408080190004810140010009840b0000108400002a8000024006003b8b110049a0a00a0000a0004000a00200400400a0002020402040402280a040a08410a022424425252951669514a6ca142e00018c80800800088202440008 0 <<< 16)),((expand 71 0x3393a41d1013060001ff01a4a65c00001081001c830008850010830018810020844000c002000481000886800080004004013281001b82c000002d826000000683000c8ba000006003000685a0000001820020847000000481000888b000000484e0000000d004000581b800000586d80000058100e80100cb82000682ec0000018100048118100ee7b9b9ee0000080001c6001f8c1800181803000881000f85004f8b1400c00c01c0180600068301400001401400c007006d8216000e020004821c001a001a0016060035891d80001b0300088106c001dc0300019c002b870100000182000b87000701000f8616001616001c050001850ff81c00003bdbc0b85820000503b003b76f8145af0000000f7b62d6522f7581b3fbf7bf77bbf6ededdbf028b58b5d6fe11494cbe08b8bbf800005d800000380000001dedeb7e5dfc0703ff800001d800050 0 <<< 22))⟩
def plane80 : Rect := ⟨0,balance 0x8607e08228617e0,balance 0x820860860861820,0,((expand 51 0x77b780303040001910001ff0020b9181800180300249b01c01c00001c050001a80006820e000e0200438e1a00000182000582000a810000001b000170001708000382e33005beefafbbe000001bc000017c00001b800017140001b700209b330301000196005f840e38010001a0001f8803702f02f004004a8107fff81f0f0c0733ff80370a0001850004840087810000700200438502fde05c03000885f3000009847e3801000182001a8300701803dfde037bef0017b82e0003400000001dc114000a82003e810300000f811f80000003c0000003cbc00a00228201efbbe80380000380018001dc1c01c0c0c0703ffefdefddee0d0000771c000182018000000006f40007 0 <<< 33)),((expand 70 0x334e89020001a400068220000006822800002000100010070003821000000881022082280001000a812a00022d810a0000019d00128400068201d082900001bb820168010001c50001ff001c98370000018f000f870140080080040001850006822800000682168000280014001407000381168000090004000d88056a010001a2001283000687082401000681145a0100018d0079942eb976f80300108201505028508214422424420a000e850a00400400a005000185000682800000068214000080004000400700038280000001400000140000080a003a815400001081a8054acb34aaad364002aac00b00019a001c8302aa960200018700098215569b200300018101100000400005 0 <<< 5))⟩
def planesZ0 : List Rect := [plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15]
def planesZ1 : List Rect := [plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,plane29,plane30,plane31]
def planesZ2 : List Rect := [plane32,plane33,plane34,plane35,plane36,plane37,plane38,plane39,plane40,plane41,plane42,plane43,plane44,plane45,plane46,plane47]
def planesZ3 : List Rect := [plane48,plane49,plane50,plane51,plane52,plane53,plane54,plane55,plane56,plane57,plane58,plane59,plane60,plane61,plane62,plane63]
def planesZ4 : List Rect := [plane64,plane65,plane66,plane67,plane68,plane69,plane70,plane71,plane72,plane73,plane74,plane75,plane76,plane77,plane78,plane79]
def planesZ5 : List Rect := [plane80]
def planes : List Rect := planesZ0 ++ planesZ1 ++ planesZ2 ++ planesZ3 ++ planesZ4 ++ planesZ5

end KaprekarCompact

namespace KaprekarCompact
open KaprekarPlanes KaprekarColumns KaprekarAtoms
def plainValid (r : Rect) : Bool :=
  ((baseList.all fun c => decide (r.left &&& c.2=0) || baseOK true 0 r.p r.q r.level c.1) &&
    (tagList.all fun c => decide (r.left &&& c.2=0) || colOK 0 r.p r.q c.1)) &&
  ((baseList.all fun c => decide (r.right &&& c.2=0) || baseOK false 0 r.q r.p r.level c.1) &&
    (tagList.all fun c => decide (r.right &&& c.2=0) || colOK 0 r.q r.p c.1))

end KaprekarCompact

namespace KaprekarCompact
open KaprekarPacked
open KaprekarPlanes KaprekarColumns KaprekarAtoms
structure RowCert where
  sources : ℕ
  rules : List ℕ
  remaining : List ℕ
  deriving Inhabited
structure Band where
  shape : Block
  sources : ℕ
  partners : ℕ

def firstMask (r : Rect) (k : ℕ) := if k%2=0 then r.left else r.right
def otherMask (r : Rect) (k : ℕ) := if k%2=0 then r.right else r.left
def band0 : Band := ⟨⟨0,1,1⟩,0x3,0⟩
def band1 : Band := ⟨⟨0,2,1⟩,0x3c,0⟩
def band2 : Band := ⟨⟨0,2,2⟩,0x1c0,0⟩
def band3 : Band := ⟨⟨0,3,1⟩,0x1fe00,0⟩
def band4 : Band := ⟨⟨0,3,2⟩,0x7e0000,0⟩
def band5 : Band := ⟨⟨0,3,3⟩,0x7800000,0⟩
def band6 : Band := ⟨⟨0,4,1⟩,0x7fff8000000,0⟩
def band7 : Band := ⟨⟨0,4,2⟩,(0xfff <<< 43),0⟩
def band8 : Band := ⟨⟨0,4,3⟩,(0xff <<< 55),0⟩
def band9 : Band := ⟨⟨0,4,4⟩,(0x1f <<< 63),0⟩
def band10 : Band := ⟨⟨0,5,1⟩,(0xffffffff <<< 68),0⟩
def band11 : Band := ⟨⟨0,5,2⟩,(0xffffff <<< 100),0⟩
def band12 : Band := ⟨⟨0,5,3⟩,(0xffff <<< 124),0⟩
def band13 : Band := ⟨⟨0,5,4⟩,(0x3ff <<< 140),0⟩
def band14 : Band := ⟨⟨0,5,5⟩,(0x3f <<< 150),0⟩
def band15 : Band := ⟨⟨0,6,1⟩,(((1 <<< 64)-1) <<< 156),0⟩
def band16 : Band := ⟨⟨0,6,2⟩,(0xffffffffffff <<< 220),0⟩
def band17 : Band := ⟨⟨0,6,3⟩,(0xffffffff <<< 268),0⟩
def band18 : Band := ⟨⟨0,6,4⟩,(0xfffff <<< 300),0⟩
def band19 : Band := ⟨⟨0,6,5⟩,(0xfff <<< 320),0⟩
def band20 : Band := ⟨⟨0,6,6⟩,(0x7f <<< 332),0⟩
def band21 : Band := ⟨⟨0,7,1⟩,(((1 <<< 128)-1) <<< 339),0⟩
def band22 : Band := ⟨⟨0,7,2⟩,(((1 <<< 96)-1) <<< 467),0⟩
def band23 : Band := ⟨⟨0,7,3⟩,(((1 <<< 64)-1) <<< 563),0⟩
def band24 : Band := ⟨⟨0,7,4⟩,(0xffffffffff <<< 627),0⟩
def band25 : Band := ⟨⟨0,7,5⟩,(0xffffff <<< 667),0⟩
def band26 : Band := ⟨⟨0,7,6⟩,(0x3fff <<< 691),0⟩
def band27 : Band := ⟨⟨0,7,7⟩,(0xff <<< 705),0⟩
def band28 : Band := ⟨⟨0,8,1⟩,(((1 <<< 256)-1) <<< 713),((expand 5 0x19cff000001f50001ff01ff800003 0) <<< 713)⟩
def band29 : Band := ⟨⟨0,8,2⟩,(((1 <<< 192)-1) <<< 969),((expand 5 0x2f8d00019ac0000100019b3fff01 0) <<< 3333)⟩
def band30 : Band := ⟨⟨0,8,3⟩,(((1 <<< 128)-1) <<< 1161),((expand 14 0x2f8d00018d00898c00018d00798d0001c000178b80000017847f0000018ac0000100018b3fff01 0) <<< 3333)⟩
def band31 : Band := ⟨⟨0,8,4⟩,(((1 <<< 80)-1) <<< 1289),((expand 14 0x2f8d00018d00898c00018d00798d0001c000178b80000017847f0000018ac0000100018b3fff01 0) <<< 3333)⟩
def band32 : Band := ⟨⟨0,8,5⟩,(0xffffffffffff <<< 1369),((expand 14 0x2f8d00018d00898c00018d00798d0001c000178b80000017847f0000018ac0000100018b3fff01 0) <<< 3333)⟩
def band33 : Band := ⟨⟨0,8,6⟩,(0xfffffff <<< 1417),((expand 14 0x2f8d00018d00898c00018d00798d0001c000178b80000017847f0000018ac0000100018b3fff01 0) <<< 3333)⟩
def band34 : Band := ⟨⟨0,8,7⟩,(0xffff <<< 1445),((expand 14 0x2f8d00018d00898c00018d00798d0001c000178b80000017847f0000018ac0000100018b3fff01 0) <<< 3333)⟩
def band35 : Band := ⟨⟨0,8,8⟩,(0x1ff <<< 1461),((expand 19 0x1785001f8b8000002f8c7f0000018d00898c00018d00798d0001bd000b84000f87c0000017843f0000018ae0000100018b1fff01 0) <<< 3150)⟩
def band36 : Band := ⟨⟨0,9,1⟩,(((1 <<< 512)-1) <<< 1470),(((1 <<< 1524)-1) <<< 1470)⟩
def band37 : Band := ⟨⟨0,9,2⟩,(((1 <<< 384)-1) <<< 1982),((expand 8 0x19a0001ff00799c0f000001d4e0000100019b1fff01 0) <<< 1470)⟩
def band38 : Band := ⟨⟨0,9,3⟩,(((1 <<< 256)-1) <<< 2366),((expand 8 0x19a0001ff00799c0f000001d4e0000100019b1fff01 0) <<< 1470)⟩
def band39 : Band := ⟨⟨0,9,4⟩,(((1 <<< 160)-1) <<< 2622),((expand 8 0x19a0001ff00799c0f000001d4e0000100019b1fff01 0) <<< 1470)⟩
def band40 : Band := ⟨⟨0,9,5⟩,(((1 <<< 96)-1) <<< 2782),((expand 8 0x19a0001ff00799c0f000001d4e0000100019b1fff01 0) <<< 1470)⟩
def band41 : Band := ⟨⟨0,9,6⟩,(((1 <<< 56)-1) <<< 2878),((expand 8 0x19a0001ff00799c0f000001d4e0000100019b1fff01 0) <<< 1470)⟩
def band42 : Band := ⟨⟨0,9,7⟩,(0xffffffff <<< 2934),((expand 8 0x19a0001ff00799c0f000001d4e0000100019b1fff01 0) <<< 1470)⟩
def band43 : Band := ⟨⟨0,9,8⟩,(0x3ffff <<< 2966),((expand 8 0x19a0001ff00799c0f000001d4e0000100019b1fff01 0) <<< 1470)⟩
def band44 : Band := ⟨⟨0,9,9⟩,(0x3ff <<< 2984),((expand 17 0x5f9d00019200e9a6e00000019c0001ff00779a0100000188002f9bf000002f8c0f0000019afc000100019b03ff01 0) <<< 713)⟩
def band45 : Band := ⟨⟨1,1,1⟩,(0x3 <<< 2994),0⟩
def band46 : Band := ⟨⟨1,2,1⟩,(0xf <<< 2996),0⟩
def band47 : Band := ⟨⟨1,2,2⟩,(0x7 <<< 3000),0⟩
def band48 : Band := ⟨⟨1,3,1⟩,(0xff <<< 3003),0⟩
def band49 : Band := ⟨⟨1,3,2⟩,(0x3f <<< 3011),0⟩
def band50 : Band := ⟨⟨1,3,3⟩,(0xf <<< 3017),0⟩
def band51 : Band := ⟨⟨1,4,1⟩,(0xffff <<< 3021),0⟩
def band52 : Band := ⟨⟨1,4,2⟩,(0xfff <<< 3037),0⟩
def band53 : Band := ⟨⟨1,4,3⟩,(0xff <<< 3049),0⟩
def band54 : Band := ⟨⟨1,4,4⟩,(0x1f <<< 3057),0⟩
def band55 : Band := ⟨⟨1,5,1⟩,(0xffffffff <<< 3062),0⟩
def band56 : Band := ⟨⟨1,5,2⟩,(0xffffff <<< 3094),0⟩
def band57 : Band := ⟨⟨1,5,3⟩,(0xffff <<< 3118),0⟩
def band58 : Band := ⟨⟨1,5,4⟩,(0x3ff <<< 3134),0⟩
def band59 : Band := ⟨⟨1,5,5⟩,(0x3f <<< 3144),0⟩
def band60 : Band := ⟨⟨1,6,1⟩,(((1 <<< 64)-1) <<< 3150),(0x1ff <<< 1461)⟩
def band61 : Band := ⟨⟨1,6,2⟩,(0xffffffffffff <<< 3214),((expand 5 0x182ff0000018f0001ff03fe0002 0) <<< 3214)⟩
def band62 : Band := ⟨⟨1,6,3⟩,(0xffffffff <<< 3262),((expand 5 0xfff010001af0000000188ff00 0) <<< 4507)⟩
def band63 : Band := ⟨⟨1,6,4⟩,(0xfffff <<< 3294),(0x7fffffffffff80000000000000000000000000000000000000000000000003f <<< 5194)⟩
def band64 : Band := ⟨⟨1,6,5⟩,(0xfff <<< 3314),((expand 8 0x3f00000181001b91f80000018107ff010001903fffffc00004 0) <<< 5194)⟩
def band65 : Band := ⟨⟨1,6,6⟩,(0x7f <<< 3326),((expand 8 0x3f00000181001b91f80000018107ff010001903fffffc00004 0) <<< 5194)⟩
def band66 : Band := ⟨⟨1,7,1⟩,(((1 <<< 128)-1) <<< 3333),((expand 5 0x1ba1fff010001b60001ff01ff800003 0) <<< 969)⟩
def band67 : Band := ⟨⟨1,7,2⟩,(((1 <<< 96)-1) <<< 3461),(((1 <<< 501)-1) <<< 3963)⟩
def band68 : Band := ⟨⟨1,7,3⟩,(((1 <<< 64)-1) <<< 3557),0⟩
def band69 : Band := ⟨⟨1,7,4⟩,(0xffffffffff <<< 3621),0⟩
def band70 : Band := ⟨⟨1,7,5⟩,(0xffffff <<< 3661),0⟩
def band71 : Band := ⟨⟨1,7,6⟩,(0x3fff <<< 3685),0⟩
def band72 : Band := ⟨⟨1,7,7⟩,(0xff <<< 3699),0⟩
def band73 : Band := ⟨⟨1,8,1⟩,(((1 <<< 256)-1) <<< 3707),((expand 7 0x191006ba71f000001bbe000010001fa01ff01 0) <<< 969)⟩
def band74 : Band := ⟨⟨1,8,2⟩,(((1 <<< 192)-1) <<< 3963),((expand 5 0x3f890001aec000010001ba07ff01 0) <<< 3461)⟩
def band75 : Band := ⟨⟨1,8,3⟩,(((1 <<< 128)-1) <<< 4155),((expand 14 0x3f890001970079960001b000468800000702001f958000001f827f00000194c000010001873fff01 0) <<< 3461)⟩
def band76 : Band := ⟨⟨1,8,4⟩,(((1 <<< 80)-1) <<< 4283),((expand 14 0x3f890001970079960001b000468800000702001f958000001f827f00000194c000010001873fff01 0) <<< 3461)⟩
def band77 : Band := ⟨⟨1,8,5⟩,(0xffffffffffff <<< 4363),((expand 14 0x3f890001970079960001b000468800000702001f958000001f827f00000194c000010001873fff01 0) <<< 3461)⟩
def band78 : Band := ⟨⟨1,8,6⟩,(0xfffffff <<< 4411),((expand 14 0x3f890001970079960001b000468800000702001f958000001f827f00000194c000010001873fff01 0) <<< 3461)⟩
def band79 : Band := ⟨⟨1,8,7⟩,(0xffff <<< 4439),((expand 14 0x3f890001970079960001b000468800000702001f958000001f827f00000194c000010001873fff01 0) <<< 3461)⟩
def band80 : Band := ⟨⟨1,8,8⟩,(0x1ff <<< 4455),((expand 19 0x1f830025958000003f887f000001970079960001b00046880300000f8900128bc000001f823f00000194e000010001871fff01 0) <<< 3214)⟩
def band81 : Band := ⟨⟨2,1,1⟩,(0x3 <<< 4464),0⟩
def band82 : Band := ⟨⟨2,2,1⟩,(0xf <<< 4466),0⟩
def band83 : Band := ⟨⟨2,2,2⟩,(0x7 <<< 4470),0⟩
def band84 : Band := ⟨⟨2,3,1⟩,(0xff <<< 4473),0⟩
def band85 : Band := ⟨⟨2,3,2⟩,(0x3f <<< 4481),0⟩
def band86 : Band := ⟨⟨2,3,3⟩,(0xf <<< 4487),0⟩
def band87 : Band := ⟨⟨2,4,1⟩,(0xffff <<< 4491),0⟩
def band88 : Band := ⟨⟨2,4,2⟩,(0xfff <<< 4507),(0xffffffff <<< 3262)⟩
def band89 : Band := ⟨⟨2,4,3⟩,(0xff <<< 4519),((expand 3 0xff000001cc03fc0002 0) <<< 4519)⟩
def band90 : Band := ⟨⟨2,4,4⟩,(0x1f <<< 4527),(0xffffffff <<< 5445)⟩
def band91 : Band := ⟨⟨2,5,1⟩,(0xffffffff <<< 4532),(0x1ff <<< 1461)⟩
def band92 : Band := ⟨⟨2,5,2⟩,(0xffffff <<< 4564),(0x1ff <<< 4455)⟩
def band93 : Band := ⟨⟨2,5,3⟩,(0xffff <<< 4588),(((1 <<< 150)-1) <<< 5027)⟩
def band94 : Band := ⟨⟨2,5,4⟩,(0x3ff <<< 4604),0⟩
def band95 : Band := ⟨⟨2,5,5⟩,(0x3f <<< 4614),0⟩
def band96 : Band := ⟨⟨2,6,1⟩,(((1 <<< 64)-1) <<< 4620),(((1 <<< 309)-1) <<< 1161)⟩
def band97 : Band := ⟨⟨2,6,2⟩,(0xffffffffffff <<< 4684),(((1 <<< 309)-1) <<< 4155)⟩
def band98 : Band := ⟨⟨2,6,3⟩,(0xffffffff <<< 4732),0⟩
def band99 : Band := ⟨⟨2,6,4⟩,(0xfffff <<< 4764),0⟩
def band100 : Band := ⟨⟨2,6,5⟩,(0xfff <<< 4784),0⟩
def band101 : Band := ⟨⟨2,6,6⟩,(0x7f <<< 4796),0⟩
def band102 : Band := ⟨⟨2,7,1⟩,(((1 <<< 128)-1) <<< 4803),(((1 <<< 309)-1) <<< 1161)⟩
def band103 : Band := ⟨⟨2,7,2⟩,(((1 <<< 96)-1) <<< 4931),((expand 5 0x70810001e7e000010001a203ff01 0) <<< 3262)⟩
def band104 : Band := ⟨⟨2,7,3⟩,(((1 <<< 64)-1) <<< 5027),((expand 5 0xffff010001b080000100018e1fff01 0) <<< 4588)⟩
def band105 : Band := ⟨⟨2,7,4⟩,(0xffffffffff <<< 5091),((expand 10 0xffff01000198003596800000018e1fff010008830ff00100019501fffffffe0005 0) <<< 4588)⟩
def band106 : Band := ⟨⟨2,7,5⟩,(0xffffff <<< 5131),((expand 10 0xffff01000198003596800000018e1fff010008830ff00100019501fffffffe0005 0) <<< 4588)⟩
def band107 : Band := ⟨⟨2,7,6⟩,(0x3fff <<< 5155),((expand 10 0xffff01000198003596800000018e1fff010008830ff00100019501fffffffe0005 0) <<< 4588)⟩
def band108 : Band := ⟨⟨2,7,7⟩,(0xff <<< 5169),((expand 10 0xff00000a841fffe002000199003495f00000018e01fe0000001e000003ff090001943fffffffc00005 0) <<< 4519)⟩
def band109 : Band := ⟨⟨3,1,1⟩,(0x3 <<< 5177),0⟩
def band110 : Band := ⟨⟨3,2,1⟩,(0xf <<< 5179),0⟩
def band111 : Band := ⟨⟨3,2,2⟩,(0x7 <<< 5183),0⟩
def band112 : Band := ⟨⟨3,3,1⟩,(0xff <<< 5186),0⟩
def band113 : Band := ⟨⟨3,3,2⟩,(0x3f <<< 5194),(0x7fffffffff <<< 3294)⟩
def band114 : Band := ⟨⟨3,3,3⟩,(0xf <<< 5200),(0xff <<< 5169)⟩
def band115 : Band := ⟨⟨3,4,1⟩,(0xffff <<< 5204),0⟩
def band116 : Band := ⟨⟨3,4,2⟩,(0xfff <<< 5220),0⟩
def band117 : Band := ⟨⟨3,4,3⟩,(0xff <<< 5232),(((1 <<< 86)-1) <<< 5091)⟩
def band118 : Band := ⟨⟨3,4,4⟩,(0x1f <<< 5240),0⟩
def band119 : Band := ⟨⟨3,5,1⟩,(0xffffffff <<< 5245),0⟩
def band120 : Band := ⟨⟨3,5,2⟩,(0xffffff <<< 5277),0⟩
def band121 : Band := ⟨⟨3,5,3⟩,(0xffff <<< 5301),0⟩
def band122 : Band := ⟨⟨3,5,4⟩,(0x3ff <<< 5317),0⟩
def band123 : Band := ⟨⟨3,5,5⟩,(0x3f <<< 5327),0⟩
def band124 : Band := ⟨⟨3,6,1⟩,(((1 <<< 64)-1) <<< 5333),0⟩
def band125 : Band := ⟨⟨3,6,2⟩,(0xffffffffffff <<< 5397),(0x7fffffffff <<< 3294)⟩
def band126 : Band := ⟨⟨3,6,3⟩,(0xffffffff <<< 5445),((expand 5 0x1f000001c1f0000100018603ff01 0) <<< 4527)⟩
def band127 : Band := ⟨⟨3,6,4⟩,(0xfffff <<< 5477),(0x7fffffffff <<< 5477)⟩
def band128 : Band := ⟨⟨3,6,5⟩,(0xfff <<< 5497),(0x1ff800000000000000000000000000000000007fffffffff <<< 5477)⟩
def band129 : Band := ⟨⟨3,6,6⟩,(0x7f <<< 5509),(0x1ff800000000000000000000000000000000007fffffffff <<< 5477)⟩
def band130 : Band := ⟨⟨4,1,1⟩,(0x3 <<< 5516),0⟩
def band131 : Band := ⟨⟨4,2,1⟩,(0xf <<< 5518),0⟩
def band132 : Band := ⟨⟨4,2,2⟩,(0x7 <<< 5522),0⟩
def band133 : Band := ⟨⟨4,3,1⟩,(0xff <<< 5525),0⟩
def band134 : Band := ⟨⟨4,3,2⟩,(0x3f <<< 5533),0⟩
def band135 : Band := ⟨⟨4,3,3⟩,(0xf <<< 5539),0⟩
def band136 : Band := ⟨⟨4,4,1⟩,(0xffff <<< 5543),0⟩
def band137 : Band := ⟨⟨4,4,2⟩,(0xfff <<< 5559),0⟩
def band138 : Band := ⟨⟨4,4,3⟩,(0xff <<< 5571),0⟩
def band139 : Band := ⟨⟨4,4,4⟩,(0x1f <<< 5579),0⟩
def band140 : Band := ⟨⟨4,5,1⟩,(0xffffffff <<< 5584),0⟩
def band141 : Band := ⟨⟨4,5,2⟩,(0xffffff <<< 5616),(0x7ffff <<< 3314)⟩
def band142 : Band := ⟨⟨4,5,3⟩,(0xffff <<< 5640),0⟩
def band143 : Band := ⟨⟨4,5,4⟩,(0x3ff <<< 5656),(0x7ffff <<< 5497)⟩
def band144 : Band := ⟨⟨4,5,5⟩,(0x3f <<< 5666),(0x3f <<< 5666)⟩
def band145 : Band := ⟨⟨5,1,1⟩,(0x3 <<< 5672),0⟩
def band146 : Band := ⟨⟨5,2,1⟩,(0xf <<< 5674),0⟩
def band147 : Band := ⟨⟨5,2,2⟩,(0x7 <<< 5678),0⟩
def band148 : Band := ⟨⟨5,3,1⟩,(0xff <<< 5681),0⟩
def band149 : Band := ⟨⟨5,3,2⟩,(0x3f <<< 5689),0⟩
def band150 : Band := ⟨⟨5,3,3⟩,(0xf <<< 5695),0⟩
def band151 : Band := ⟨⟨5,4,1⟩,(0xffff <<< 5699),0⟩
def band152 : Band := ⟨⟨5,4,2⟩,(0xfff <<< 5715),0⟩
def band153 : Band := ⟨⟨5,4,3⟩,(0xff <<< 5727),0⟩
def band154 : Band := ⟨⟨5,4,4⟩,(0x1f <<< 5735),0⟩
def band155 : Band := ⟨⟨6,1,1⟩,(0x3 <<< 5740),0⟩
def band156 : Band := ⟨⟨6,2,1⟩,(0xf <<< 5742),0⟩
def band157 : Band := ⟨⟨6,2,2⟩,(0x7 <<< 5746),0⟩
def band158 : Band := ⟨⟨6,3,1⟩,(0xff <<< 5749),0⟩
def band159 : Band := ⟨⟨6,3,2⟩,(0x3f <<< 5757),0⟩
def band160 : Band := ⟨⟨6,3,3⟩,(0xf <<< 5763),0⟩
def band161 : Band := ⟨⟨7,1,1⟩,(0x3 <<< 5767),0⟩
def band162 : Band := ⟨⟨7,2,1⟩,(0xf <<< 5769),0⟩
def band163 : Band := ⟨⟨7,2,2⟩,(0x7 <<< 5773),0⟩
def band164 : Band := ⟨⟨8,1,1⟩,(0x3 <<< 5776),0⟩
def bandsZ0 : List Band := [band0,band1,band2,band3,band4,band5,band6,band7,band8,band9,band10,band11,band12,band13,band14,band15]
def bandsZ1 : List Band := [band16,band17,band18,band19,band20,band21,band22,band23,band24,band25,band26,band27,band28,band29,band30,band31]
def bandsZ2 : List Band := [band32,band33,band34,band35,band36,band37,band38,band39,band40,band41,band42,band43,band44,band45,band46,band47]
def bandsZ3 : List Band := [band48,band49,band50,band51,band52,band53,band54,band55,band56,band57,band58,band59,band60,band61,band62,band63]
def bandsZ4 : List Band := [band64,band65,band66,band67,band68,band69,band70,band71,band72,band73,band74,band75,band76,band77,band78,band79]
def bandsZ5 : List Band := [band80,band81,band82,band83,band84,band85,band86,band87,band88,band89,band90,band91,band92,band93,band94,band95]
def bandsZ6 : List Band := [band96,band97,band98,band99,band100,band101,band102,band103,band104,band105,band106,band107,band108,band109,band110,band111]
def bandsZ7 : List Band := [band112,band113,band114,band115,band116,band117,band118,band119,band120,band121,band122,band123,band124,band125,band126,band127]
def bandsZ8 : List Band := [band128,band129,band130,band131,band132,band133,band134,band135,band136,band137,band138,band139,band140,band141,band142,band143]
def bandsZ9 : List Band := [band144,band145,band146,band147,band148,band149,band150,band151,band152,band153,band154,band155,band156,band157,band158,band159]
def bandsZ10 : List Band := [band160,band161,band162,band163,band164]
def bands : List Band := bandsZ0 ++ bandsZ1 ++ bandsZ2 ++ bandsZ3 ++ bandsZ4 ++ bandsZ5 ++ bandsZ6 ++ bandsZ7 ++ bandsZ8 ++ bandsZ9 ++ bandsZ10
def atPlane : ℕ → Rect
  | 0 => plane0
  | 1 => plane1
  | 2 => plane2
  | 3 => plane3
  | 4 => plane4
  | 5 => plane5
  | 6 => plane6
  | 7 => plane7
  | 8 => plane8
  | 9 => plane9
  | 10 => plane10
  | 11 => plane11
  | 12 => plane12
  | 13 => plane13
  | 14 => plane14
  | 15 => plane15
  | 16 => plane16
  | 17 => plane17
  | 18 => plane18
  | 19 => plane19
  | 20 => plane20
  | 21 => plane21
  | 22 => plane22
  | 23 => plane23
  | 24 => plane24
  | 25 => plane25
  | 26 => plane26
  | 27 => plane27
  | 28 => plane28
  | 29 => plane29
  | 30 => plane30
  | 31 => plane31
  | 32 => plane32
  | 33 => plane33
  | 34 => plane34
  | 35 => plane35
  | 36 => plane36
  | 37 => plane37
  | 38 => plane38
  | 39 => plane39
  | 40 => plane40
  | 41 => plane41
  | 42 => plane42
  | 43 => plane43
  | 44 => plane44
  | 45 => plane45
  | 46 => plane46
  | 47 => plane47
  | 48 => plane48
  | 49 => plane49
  | 50 => plane50
  | 51 => plane51
  | 52 => plane52
  | 53 => plane53
  | 54 => plane54
  | 55 => plane55
  | 56 => plane56
  | 57 => plane57
  | 58 => plane58
  | 59 => plane59
  | 60 => plane60
  | 61 => plane61
  | 62 => plane62
  | 63 => plane63
  | 64 => plane64
  | 65 => plane65
  | 66 => plane66
  | 67 => plane67
  | 68 => plane68
  | 69 => plane69
  | 70 => plane70
  | 71 => plane71
  | 72 => plane72
  | 73 => plane73
  | 74 => plane74
  | 75 => plane75
  | 76 => plane76
  | 77 => plane77
  | 78 => plane78
  | 79 => plane79
  | 80 => plane80
  | _ => plane0
def joined : List ℕ → ℕ
  | [] => 0
  | m::ms => m ||| joined ms
def rowOk (b : Band) (r : RowCert) : Bool :=
  r.rules.all (fun k => decide (r.sources &&& firstMask (atPlane (k/2)) k = r.sources)) &&
    decide (b.partners &&& (joined (r.rules.map (fun k => otherMask (atPlane (k/2)) k)) |||
      joined (r.remaining.map (fun j => 2^j)))=b.partners)

end KaprekarCompact

namespace KaprekarCompact
open KaprekarColumns KaprekarPlanes

theorem geometric_valid {r : Rect} (hz : r.modulus=0) (h : plainValid r=true) : valid geo r=true := by
  apply valid_of_stream
  simpa only [streamValid,streamSide,streamCheck,geo,List.toList_toArray,hz,plainValid] using h

theorem joined_at (xs : List ℕ) (j : ℕ) : (joined xs).testBit j=true ↔ ∃ x∈xs,x.testBit j=true := by
  induction xs with
  | nil => simp [joined]
  | cons x xs ih => simp [joined,Nat.testBit_or,ih]

theorem residual {c : Band} {r : RowCert} {i j : ℕ} {a b : Layout}
    (ok : rowOk c r=true) (inside : r.sources.testBit i=true) (partner : c.partners.testBit j=true)
    (validPlanes : ∀ k, valid geo (atPlane k)=true)
    (ac : checked geo a i=true) (bc : checked geo b j=true)
    {x y : ℕ} {u v : Counts} (ha : a.models x y u) (hb : b.models y x v) : j∈r.remaining := by
  simp only [rowOk,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have h := congrArg (fun n : ℕ => n.testBit j) ok.2
  simp only [Nat.testBit_and,partner,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with rect | out
  · obtain ⟨_,hm,hit⟩ := (joined_at _ j).mp rect
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    have fst := congrArg (fun n : ℕ => n.testBit i) (ok.1 k hk)
    simp only [Nat.testBit_and,inside,Bool.true_and] at fst
    by_cases he : k%2=0
    · exact False.elim (impossible ac bc (validPlanes _) (by simpa [firstMask,he] using fst)
        (by simpa [otherMask,he] using hit) ha hb)
    · exact False.elim (impossible bc ac (validPlanes _) (by simpa [otherMask,he] using hit)
        (by simpa [firstMask,he] using fst) hb ha)
  · obtain ⟨_,hm,hit⟩ := (joined_at _ j).mp out
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    have e : k=j := by simpa [Nat.testBit_two_pow,eq_comm] using hit
    simpa [e] using hk

end KaprekarCompact

namespace KaprekarCompact
open KaprekarColumns KaprekarPlanes
def bandNumber (b : Block) :=
  165 - ((9-b.lo)*(10-b.lo)*(11-b.lo))/6 + b.M*(b.M-1)/2 + (b.i-1)
def owns (a : Layout) := (bands[bandNumber a.block]?).getD band0
def origin (a : Layout) (i : ℕ) :=
  checked geo a i && (decide ((owns a).shape=a.block) && (owns a).sources.testBit i)
def sampleWindow (k : ℕ) := (((catalogue.drop (96*k)).take 96).zipIdx (96*k)).all (fun z => origin z.1 z.2)
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem owns_mem (a : Layout) : owns a∈bands := by
  unfold owns
  cases h : bands[bandNumber a.block]? with
  | none => exact List.Mem.head _
  | some b => exact List.mem_of_getElem? h
end KaprekarCompact

namespace KaprekarFixed
open KaprekarColumns KaprekarAtoms
structure Domain where
  base : Base
  tags : List Tag
  deriving Inhabited

def fits (c : Domain) (a : Layout) : Bool :=
  decide (baseOf a=c.base) && (List.finRange 10).all fun j => !active a j || c.tags.contains (tagOf a j)

theorem fits_sound {c : Domain} {a : Layout} (h : fits c a=true) :
    baseOf a=c.base ∧ ∀ j, a.enabled j → tagOf a j∈c.tags := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1,fun j hj => ?_⟩
  have := h.2 j (List.mem_finRange j)
  simpa [(active_iff a j).2 hj] using this

structure Bound where
  scale : ℤ
  p : Prices
  q : Prices

def checks (a b : Domain) (w : Bound) (d : Fin 10) : Bool :=
  decide (w.scale*((baseDigit a.base d : ℤ)-baseDigit b.base d) ≤
    baseCost a.base w.p w.q + baseCost b.base w.q w.p) &&
  (a.tags.all fun t => decide (w.scale*(tagDigit t d : ℤ) ≤ tagCost t w.p w.q)) &&
  (b.tags.all fun t => decide ((-w.scale)*(tagDigit t d : ℤ) ≤ tagCost t w.q w.p))

theorem model_lower {a : Layout} {x y : ℕ} {u : Counts} (ha : a.models x y u)
    (p q : Prices) (d : Fin 10) (m : ℤ)
    (cols : ∀ j, a.enabled j → m*(a.input.col j d : ℤ) ≤ colScore a p q j) :
    baseScore a p q - m*(a.input.base d : ℤ) ≤
      score p (observed x) - score q (observed y) - m*(observed x d : ℤ) := by
  rw [score_identity ha,ha.2.1 d]
  simp only [LinearHist.value,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,mul_add,Finset.mul_sum]
  have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun j => m*((u j : ℤ)*(a.input.col j d : ℤ)))
    (g:=fun j => (u j : ℤ)*colScore a p q j) (fun j _ => by
    by_cases hj : 0<u j
    · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (cols j (ha.1 j hj)) (by positivity)
    · simp [show u j=0 by omega])
  omega

theorem bound_sound {c e : Domain} {a b : Layout} {x y : ℕ} {u v : Counts}
    (ac : fits c a=true) (be : fits e b=true) (ha : a.models x y u) (hb : b.models y x v)
    (w : Bound) (d : Fin 10) (ok : checks c e w d=true) :
    w.scale*((observed x d : ℤ)-observed y d) ≤ 0 := by
  obtain ⟨hab,hat⟩ := fits_sound ac
  obtain ⟨hbb,hbt⟩ := fits_sound be
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨bases,ta⟩,tb⟩ := ok
  have left := model_lower ha w.p w.q d w.scale (fun j hj => by
    rw [tag_cost,tag_digit]; exact ta _ (hat j hj))
  have right := model_lower hb w.q w.p d (-w.scale) (fun j hj => by
    rw [tag_cost,tag_digit]; exact tb _ (hbt j hj))
  rw [base_cost,base_digit,hab] at left
  rw [base_cost,base_digit,hbb] at right
  simp only [mul_sub,neg_mul] at bases right ⊢
  omega

structure Witness where
  upper : Bound
  lower : Bound

def confirms (a b : Domain) (w : Fin 10 → Witness) : Bool :=
  (List.finRange 10).all fun d =>
    decide (0 < (w d).upper.scale ∧ (w d).lower.scale < 0) &&
      checks a b (w d).upper d && checks a b (w d).lower d

theorem fixed_of_witness {a b : Layout} {c e : Domain} {x y : ℕ} {u v : Counts}
    (ac : fits c a=true) (be : fits e b=true) (ha : a.models x y u) (hb : b.models y x v)
    {w} (ok : confirms c e w=true) : observed x=observed y := by
  funext d
  have h := List.all_eq_true.mp ok d (List.mem_finRange d)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨pos,neg⟩,up⟩,dn⟩ := h
  have ub := bound_sound ac be ha hb _ _ up
  have lb := bound_sound ac be ha hb _ _ dn
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have h : (observed x d : ℤ)-observed y d<0 := by omega
    exact (not_lt_of_ge lb) (mul_pos_of_neg_of_neg neg h)
  · have h : 0<(observed x d : ℤ)-observed y d := by omega
    exact (not_lt_of_ge ub) (mul_pos pos h)

end KaprekarFixed

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def layout1576 : Layout := ⟨0,9,1,[true,false,true,false,true,true,false,false],4⟩
def layout1577 : Layout := ⟨0,9,1,[true,false,true,false,true,true,false,false],5⟩
def layout1578 : Layout := ⟨0,9,1,[false,true,true,false,true,true,false,false],4⟩
def layout1579 : Layout := ⟨0,9,1,[false,true,true,false,true,true,false,false],5⟩
def layout1584 : Layout := ⟨0,9,1,[true,false,false,true,true,true,false,false],4⟩
def layout1585 : Layout := ⟨0,9,1,[true,false,false,true,true,true,false,false],5⟩
def layout1586 : Layout := ⟨0,9,1,[false,true,false,true,true,true,false,false],4⟩
def layout1587 : Layout := ⟨0,9,1,[false,true,false,true,true,true,false,false],5⟩
def layout1640 : Layout := ⟨0,9,1,[true,false,true,false,true,false,true,false],4⟩
def layout1641 : Layout := ⟨0,9,1,[true,false,true,false,true,false,true,false],5⟩
def layout1642 : Layout := ⟨0,9,1,[false,true,true,false,true,false,true,false],4⟩
def layout1643 : Layout := ⟨0,9,1,[false,true,true,false,true,false,true,false],5⟩
def layout1648 : Layout := ⟨0,9,1,[true,false,false,true,true,false,true,false],4⟩
def layout1649 : Layout := ⟨0,9,1,[true,false,false,true,true,false,true,false],5⟩
def layout1650 : Layout := ⟨0,9,1,[false,true,false,true,true,false,true,false],4⟩
def layout1651 : Layout := ⟨0,9,1,[false,true,false,true,true,false,true,false],5⟩
def layout1672 : Layout := ⟨0,9,1,[true,false,true,false,false,true,true,false],4⟩
def layout1673 : Layout := ⟨0,9,1,[true,false,true,false,false,true,true,false],5⟩
def layout1674 : Layout := ⟨0,9,1,[false,true,true,false,false,true,true,false],4⟩
def layout1675 : Layout := ⟨0,9,1,[false,true,true,false,false,true,true,false],5⟩
def layout1680 : Layout := ⟨0,9,1,[true,false,false,true,false,true,true,false],4⟩
def layout1681 : Layout := ⟨0,9,1,[true,false,false,true,false,true,true,false],5⟩
def layout1682 : Layout := ⟨0,9,1,[false,true,false,true,false,true,true,false],4⟩
def layout1683 : Layout := ⟨0,9,1,[false,true,false,true,false,true,true,false],5⟩
def layout1768 : Layout := ⟨0,9,1,[true,false,true,false,true,false,false,true],4⟩
def layout1769 : Layout := ⟨0,9,1,[true,false,true,false,true,false,false,true],5⟩
def layout1770 : Layout := ⟨0,9,1,[false,true,true,false,true,false,false,true],4⟩
def layout1771 : Layout := ⟨0,9,1,[false,true,true,false,true,false,false,true],5⟩
def layout1776 : Layout := ⟨0,9,1,[true,false,false,true,true,false,false,true],4⟩
def layout1777 : Layout := ⟨0,9,1,[true,false,false,true,true,false,false,true],5⟩
def layout1778 : Layout := ⟨0,9,1,[false,true,false,true,true,false,false,true],4⟩
def layout1779 : Layout := ⟨0,9,1,[false,true,false,true,true,false,false,true],5⟩
def layout1800 : Layout := ⟨0,9,1,[true,false,true,false,false,true,false,true],4⟩
def layout1801 : Layout := ⟨0,9,1,[true,false,true,false,false,true,false,true],5⟩
def layout1802 : Layout := ⟨0,9,1,[false,true,true,false,false,true,false,true],4⟩
def layout1803 : Layout := ⟨0,9,1,[false,true,true,false,false,true,false,true],5⟩
def layout1808 : Layout := ⟨0,9,1,[true,false,false,true,false,true,false,true],4⟩
def layout1809 : Layout := ⟨0,9,1,[true,false,false,true,false,true,false,true],5⟩
def layout1810 : Layout := ⟨0,9,1,[false,true,false,true,false,true,false,true],4⟩
def layout1811 : Layout := ⟨0,9,1,[false,true,false,true,false,true,false,true],5⟩
def layout1864 : Layout := ⟨0,9,1,[true,false,true,false,false,false,true,true],4⟩
def layout1865 : Layout := ⟨0,9,1,[true,false,true,false,false,false,true,true],5⟩
def layout1866 : Layout := ⟨0,9,1,[false,true,true,false,false,false,true,true],4⟩
def layout1867 : Layout := ⟨0,9,1,[false,true,true,false,false,false,true,true],5⟩
def layout1872 : Layout := ⟨0,9,1,[true,false,false,true,false,false,true,true],4⟩
def layout1873 : Layout := ⟨0,9,1,[true,false,false,true,false,false,true,true],5⟩
def layout1874 : Layout := ⟨0,9,1,[false,true,false,true,false,false,true,true],4⟩
def layout1875 : Layout := ⟨0,9,1,[false,true,false,true,false,false,true,true],5⟩
def layout3235 : Layout := ⟨1,6,2,[true,true,true,false],4⟩
def layout3236 : Layout := ⟨1,6,2,[true,true,true,false],5⟩
def layout3237 : Layout := ⟨1,6,2,[true,true,true,false],6⟩
def layout3247 : Layout := ⟨1,6,2,[true,true,false,true],4⟩
def layout3248 : Layout := ⟨1,6,2,[true,true,false,true],5⟩
def layout3249 : Layout := ⟨1,6,2,[true,true,false,true],6⟩
def layout3253 : Layout := ⟨1,6,2,[true,false,true,true],4⟩
def layout3254 : Layout := ⟨1,6,2,[true,false,true,true],5⟩
def layout3255 : Layout := ⟨1,6,2,[true,false,true,true],6⟩
def layout3256 : Layout := ⟨1,6,2,[false,true,true,true],4⟩
def layout3257 : Layout := ⟨1,6,2,[false,true,true,true],5⟩
def layout3258 : Layout := ⟨1,6,2,[false,true,true,true],6⟩
def layout4027 : Layout := ⟨1,8,2,[true,false,true,false,true,false],5⟩
def layout4030 : Layout := ⟨1,8,2,[false,true,true,false,true,false],5⟩
def layout4039 : Layout := ⟨1,8,2,[true,false,false,true,true,false],5⟩
def layout4042 : Layout := ⟨1,8,2,[false,true,false,true,true,false],5⟩
def layout4075 : Layout := ⟨1,8,2,[true,false,true,false,false,true],5⟩
def layout4078 : Layout := ⟨1,8,2,[false,true,true,false,false,true],5⟩
def layout4087 : Layout := ⟨1,8,2,[true,false,false,true,false,true],5⟩
def layout4090 : Layout := ⟨1,8,2,[false,true,false,true,false,true],5⟩
def layout5667 : Layout := ⟨4,5,5,[],5⟩
def D0 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,8),(1,9),(2,6),(2,7),(2,8),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(5,5)]⟩
def D1 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,7),(1,8),(1,9),(2,6),(2,7),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(5,5)]⟩
def D2 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,7),(1,8),(1,9),(2,7),(2,8),(3,6),(3,7),(4,4),(4,5),(4,6),(4,7),(5,5)]⟩
def D3 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,7),(1,8),(1,9),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(4,4),(4,5),(5,5)]⟩
def D4 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,8),(1,9),(2,7),(2,8),(3,7),(4,4),(4,5),(4,6),(4,7),(5,5)]⟩
def D5 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,7),(1,8),(1,9),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(4,7),(5,5)]⟩
def D6 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,7),(1,8),(1,9),(2,5),(2,6),(2,7),(3,5),(4,4),(4,5),(5,5)]⟩
def D7 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,8),(1,9),(2,5),(2,6),(2,7),(2,8),(3,5),(4,4),(4,5),(5,5)]⟩
def D8 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,7),(1,8),(1,9),(2,7),(3,6),(3,7),(4,4),(4,5),(4,6),(4,7),(5,5)]⟩
def D9 : Domain := ⟨⟨1,6,2,4⟩,[(1,6),(1,7),(2,6),(2,7),(3,6),(3,7),(4,4),(4,6),(4,7),(5,5),(6,6)]⟩
def D10 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,8),(1,9),(2,6),(2,7),(2,8),(3,6),(4,4),(4,5),(4,6),(5,5)]⟩
def D11 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,7),(1,8),(1,9),(2,7),(2,8),(3,5),(3,6),(3,7),(4,4),(4,5),(5,5)]⟩
def D12 : Domain := ⟨⟨0,9,1,4⟩,[(0,8),(0,9),(1,7),(1,8),(1,9),(2,6),(2,7),(2,8),(3,6),(4,4),(4,5),(4,6),(5,5)]⟩
def D13 : Domain := ⟨⟨1,8,2,4⟩,[(1,8),(1,9),(2,7),(2,8),(2,9),(3,6),(3,7),(3,8),(4,6),(5,5)]⟩
def D14 : Domain := ⟨⟨1,8,2,4⟩,[(1,8),(1,9),(2,8),(2,9),(3,7),(3,8),(4,6),(4,7),(5,5)]⟩
def D15 : Domain := ⟨⟨1,8,2,4⟩,[(1,8),(1,9),(2,7),(2,8),(3,7),(3,8),(4,6),(4,7),(5,5)]⟩
def D16 : Domain := ⟨⟨1,8,2,4⟩,[(1,8),(1,9),(2,7),(2,8),(2,9),(3,6),(3,7),(4,6),(4,7),(5,5)]⟩
def D17 : Domain := ⟨⟨1,8,2,4⟩,[(1,8),(1,9),(2,8),(2,9),(3,6),(3,7),(3,8),(4,6),(4,7),(5,5)]⟩
def D18 : Domain := ⟨⟨1,8,2,4⟩,[(1,8),(1,9),(2,7),(2,8),(3,7),(4,6),(4,7),(5,5)]⟩
def D19 : Domain := ⟨⟨1,8,2,4⟩,[(1,8),(1,9),(2,8),(3,6),(3,7),(3,8),(4,6),(4,7),(5,5)]⟩
def D20 : Domain := ⟨⟨1,8,2,4⟩,[(1,8),(1,9),(2,7),(2,8),(2,9),(3,7),(4,6),(4,7),(5,5)]⟩
def D21 : Domain := ⟨⟨1,8,2,4⟩,[(1,8),(1,9),(2,7),(2,8),(3,6),(3,7),(4,6),(4,7),(5,5)]⟩
def D22 : Domain := ⟨⟨4,5,5,4⟩,[(4,9),(5,5)]⟩
def W0 : Bound := ⟨1,![1,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0]⟩
def W1 : Bound := ⟨(-1),![192,4,74,84,34,(-32),(-16),(-72),(-2),(-1)],![256,130,2,64,2,0,4,0,(-128),(-64)]⟩
def W2 : Bound := ⟨1,![193,4,74,84,33,(-32),(-16),(-72),(-2),(-1)],![256,129,1,64,2,0,4,0,(-128),(-64)]⟩
def W3 : Bound := ⟨(-1),![193,4,74,84,35,(-32),(-16),(-72),(-2),(-1)],![256,131,3,64,2,0,4,0,(-128),(-64)]⟩
def W4 : Bound := ⟨1,![193,4,75,84,35,(-32),(-16),(-72),(-2),(-1)],![256,131,2,64,2,0,4,0,(-128),(-64)]⟩
def W5 : Bound := ⟨(-1),![193,4,73,84,33,(-32),(-16),(-72),(-2),(-1)],![256,129,2,64,2,0,4,0,(-128),(-64)]⟩
def W6 : Bound := ⟨1,![193,4,74,84,34,(-32),(-15),(-72),(-2),(-1)],![256,130,2,64,2,0,4,0,(-128),(-64)]⟩
def W7 : Bound := ⟨(-1),![193,4,74,84,34,(-32),(-17),(-72),(-2),(-1)],![256,130,2,64,2,0,4,0,(-128),(-64)]⟩
def W8 : Bound := ⟨1,![193,5,74,84,35,(-32),(-16),(-72),(-2),(-1)],![256,130,3,64,2,0,4,0,(-128),(-64)]⟩
def W9 : Bound := ⟨(-1),![193,3,74,84,33,(-32),(-16),(-72),(-2),(-1)],![256,130,1,64,2,0,4,0,(-128),(-64)]⟩
def W10 : Bound := ⟨1,![194,4,74,84,34,(-32),(-16),(-72),(-2),(-1)],![256,130,2,64,2,0,4,0,(-128),(-64)]⟩
def W11 : Bound := ⟨(-1),![131,72,72,78,96,32,49,56,56,62],![192,128,128,126,64,64,1,0,0,2]⟩
def W12 : Bound := ⟨1,![132,72,72,78,95,32,49,56,56,62],![192,127,127,126,64,64,1,0,0,2]⟩
def W13 : Bound := ⟨(-1),![132,72,72,78,97,32,49,56,56,62],![192,129,129,126,64,64,1,0,0,2]⟩
def W14 : Bound := ⟨1,![132,72,72,78,97,32,49,57,56,62],![192,129,128,126,64,64,1,0,0,2]⟩
def W15 : Bound := ⟨(-1),![132,72,72,78,95,32,49,55,56,62],![192,127,128,126,64,64,1,0,0,2]⟩
def W16 : Bound := ⟨1,![132,72,72,79,96,32,49,56,56,62],![192,128,128,126,64,64,1,0,0,2]⟩
def W17 : Bound := ⟨(-1),![132,72,72,77,96,32,49,56,56,62],![192,128,128,126,64,64,1,0,0,2]⟩
def W18 : Bound := ⟨1,![132,73,72,78,97,32,49,56,56,62],![192,128,129,126,64,64,1,0,0,2]⟩
def W19 : Bound := ⟨(-1),![132,71,72,78,95,32,49,56,56,62],![192,128,127,126,64,64,1,0,0,2]⟩
def W20 : Bound := ⟨(-1),![264,144,144,156,191,64,98,111,112,124],![384,255,256,252,128,128,2,0,0,4]⟩
def W21 : Bound := ⟨1,![133,72,72,78,96,32,49,56,56,62],![192,128,128,126,64,64,1,0,0,2]⟩
def W22 : Bound := ⟨(-1),![1,0,1,1,3,(-6),(-6),(-4),(-3),(-3)],![5,3,1,1,0,(-3),(-3),(-4),(-6),(-6)]⟩
def W23 : Bound := ⟨1,![2,1,1,1,3,(-6),(-6),(-3),(-3),(-3)],![5,3,1,1,1,(-3),(-3),(-4),(-6),(-6)]⟩
def W24 : Bound := ⟨(-1),![2,(-1),1,1,3,(-6),(-6),(-5),(-3),(-3)],![5,3,1,1,(-1),(-3),(-3),(-4),(-6),(-6)]⟩
def W25 : Bound := ⟨1,![7,(-1),4,3,7,(-18),(-19),(-15),(-11),(-10)],![15,6,0,1,(-2),(-10),(-9),(-12),(-17),(-18)]⟩
def W26 : Bound := ⟨(-1),![3,1,1,2,8,(-12),(-11),(-5),(-4),(-5)],![10,9,5,4,2,(-5),(-6),(-8),(-13),(-12)]⟩
def W27 : Bound := ⟨1,![0,0,(-1),0,0,0,0,1,0,0],![0,0,0,(-1),0,0,0,0,0,0]⟩
def W28 : Bound := ⟨(-1),![4,0,3,2,6,(-12),(-12),(-9),(-6),(-6)],![10,6,2,3,0,(-6),(-6),(-8),(-12),(-12)]⟩
def W29 : Bound := ⟨1,![3,0,2,2,8,(-12),(-11),(-7),(-4),(-5)],![10,8,4,4,0,(-5),(-6),(-8),(-13),(-12)]⟩
def W30 : Bound := ⟨(-1),![5,0,2,2,4,(-12),(-13),(-9),(-8),(-7)],![10,4,0,0,0,(-7),(-6),(-8),(-11),(-12)]⟩
def W31 : Bound := ⟨1,![3,0,2,2,7,(-11),(-11),(-7),(-4),(-5)],![10,8,4,4,1,(-6),(-6),(-8),(-13),(-12)]⟩
def W32 : Bound := ⟨(-1),![5,0,2,2,5,(-13),(-13),(-9),(-8),(-7)],![10,4,0,0,(-1),(-6),(-6),(-8),(-11),(-12)]⟩
def W33 : Bound := ⟨1,![1,0,1,1,4,(-6),(-5),(-3),(-2),(-2)],![5,4,2,2,0,(-2),(-3),(-4),(-6),(-6)]⟩
def W34 : Bound := ⟨(-1),![3,0,1,1,2,(-6),(-7),(-5),(-4),(-4)],![5,2,0,0,0,(-4),(-3),(-4),(-6),(-6)]⟩
def W35 : Bound := ⟨1,![5,0,2,2,5,(-12),(-13),(-9),(-8),(-7)],![10,4,0,0,(-1),(-7),(-6),(-8),(-11),(-12)]⟩
def W36 : Bound := ⟨(-1),![3,0,2,2,7,(-12),(-11),(-7),(-4),(-5)],![10,8,4,4,1,(-5),(-6),(-8),(-13),(-12)]⟩
def W37 : Bound := ⟨1,![2,0,1,1,3,(-6),(-6),(-3),(-2),(-3)],![5,4,1,1,1,(-3),(-3),(-4),(-7),(-6)]⟩
def W38 : Bound := ⟨(-1),![2,0,1,1,3,(-6),(-6),(-5),(-4),(-3)],![5,2,1,1,(-1),(-3),(-3),(-4),(-5),(-6)]⟩
def W39 : Bound := ⟨1,![3,0,1,1,2,(-6),(-6),(-5),(-4),(-3)],![5,1,0,0,(-1),(-3),(-3),(-4),(-5),(-6)]⟩
def W40 : Bound := ⟨(-1),![1,0,1,1,4,(-6),(-6),(-3),(-2),(-3)],![5,5,2,2,1,(-3),(-3),(-4),(-7),(-6)]⟩
def W41 : Bound := ⟨(-1),![124,2,0,16,0,0,8,0,(-2),(-1)],![128,64,32,4,0,0,(-8),(-32),(-64),(-4)]⟩
def W42 : Bound := ⟨1,![125,2,0,16,(-1),0,8,0,(-2),(-1)],![128,63,31,4,0,0,(-8),(-32),(-64),(-4)]⟩
def W43 : Bound := ⟨(-1),![125,2,0,16,1,0,8,0,(-2),(-1)],![128,65,33,4,0,0,(-8),(-32),(-64),(-4)]⟩
def W44 : Bound := ⟨1,![125,2,1,16,1,0,8,0,(-2),(-1)],![128,65,32,4,0,0,(-8),(-32),(-64),(-4)]⟩
def W45 : Bound := ⟨(-1),![125,2,(-1),16,(-1),0,8,0,(-2),(-1)],![128,63,32,4,0,0,(-8),(-32),(-64),(-4)]⟩
def W46 : Bound := ⟨1,![125,2,0,16,0,0,8,0,(-2),(-1)],![128,64,32,4,0,0,(-8),(-32),(-64),(-4)]⟩
def W47 : Bound := ⟨(-1),![125,2,0,16,0,0,8,0,(-2),(-1)],![128,64,32,4,0,0,(-8),(-32),(-64),(-4)]⟩
def W48 : Bound := ⟨1,![125,3,0,16,1,0,8,0,(-2),(-1)],![128,64,33,4,0,0,(-8),(-32),(-64),(-4)]⟩
def W49 : Bound := ⟨(-1),![125,1,0,16,(-1),0,8,0,(-2),(-1)],![128,64,31,4,0,0,(-8),(-32),(-64),(-4)]⟩
def W50 : Bound := ⟨1,![126,2,0,16,0,0,8,0,(-2),(-1)],![128,64,32,4,0,0,(-8),(-32),(-64),(-4)]⟩
def W51 : Bound := ⟨(-1),![64,4,0,16,0,0,32,0,(-4),(-2)],![64,2,64,48,0,0,(-56),(-64),(-2),(-1)]⟩
def W52 : Bound := ⟨1,![65,4,0,16,(-1),0,32,0,(-4),(-2)],![64,1,63,48,0,0,(-56),(-64),(-2),(-1)]⟩
def W53 : Bound := ⟨(-1),![65,4,0,16,1,0,32,0,(-4),(-2)],![64,3,65,48,0,0,(-56),(-64),(-2),(-1)]⟩
def W54 : Bound := ⟨1,![65,4,1,16,1,0,32,0,(-4),(-2)],![64,3,64,48,0,0,(-56),(-64),(-2),(-1)]⟩
def W55 : Bound := ⟨(-1),![65,4,(-1),16,(-1),0,32,0,(-4),(-2)],![64,1,64,48,0,0,(-56),(-64),(-2),(-1)]⟩
def W56 : Bound := ⟨1,![65,4,0,16,0,0,32,0,(-4),(-2)],![64,2,64,48,0,0,(-56),(-64),(-2),(-1)]⟩
def W57 : Bound := ⟨(-1),![65,4,0,16,0,0,32,0,(-4),(-2)],![64,2,64,48,0,0,(-56),(-64),(-2),(-1)]⟩
def W58 : Bound := ⟨1,![65,5,0,16,1,0,32,0,(-4),(-2)],![64,2,65,48,0,0,(-56),(-64),(-2),(-1)]⟩
def W59 : Bound := ⟨(-1),![65,3,0,16,(-1),0,32,0,(-4),(-2)],![64,2,63,48,0,0,(-56),(-64),(-2),(-1)]⟩
def W60 : Bound := ⟨1,![66,4,0,16,0,0,32,0,(-4),(-2)],![64,2,64,48,0,0,(-56),(-64),(-2),(-1)]⟩
def W61 : Bound := ⟨(-1),![14,12,(-8),(-1),0,0,4,8,(-12),(-8)],![8,4,0,1,0,0,2,0,(-4),(-1)]⟩
def W62 : Bound := ⟨1,![15,12,(-8),(-1),(-1),0,4,8,(-12),(-8)],![8,3,(-1),1,0,0,2,0,(-4),(-1)]⟩
def W63 : Bound := ⟨(-1),![15,12,(-8),(-1),1,0,4,8,(-12),(-8)],![8,5,1,1,0,0,2,0,(-4),(-1)]⟩
def W64 : Bound := ⟨1,![15,12,(-7),(-1),1,0,4,8,(-12),(-8)],![8,5,0,1,0,0,2,0,(-4),(-1)]⟩
def W65 : Bound := ⟨(-1),![15,12,(-9),(-1),(-1),0,4,8,(-12),(-8)],![8,3,0,1,0,0,2,0,(-4),(-1)]⟩
def W66 : Bound := ⟨1,![15,12,(-8),0,0,0,4,8,(-12),(-8)],![8,4,0,1,0,0,2,0,(-4),(-1)]⟩
def W67 : Bound := ⟨(-1),![15,12,(-8),(-2),0,0,4,8,(-12),(-8)],![8,4,0,1,0,0,2,0,(-4),(-1)]⟩
def W68 : Bound := ⟨1,![15,13,(-8),(-1),1,0,4,8,(-12),(-8)],![8,4,1,1,0,0,2,0,(-4),(-1)]⟩
def W69 : Bound := ⟨(-1),![15,11,(-8),(-1),(-1),0,4,8,(-12),(-8)],![8,4,(-1),1,0,0,2,0,(-4),(-1)]⟩
def W70 : Bound := ⟨(-1),![30,24,(-17),(-2),(-1),0,8,16,(-24),(-16)],![16,7,0,2,0,0,4,0,(-8),(-2)]⟩
def W71 : Bound := ⟨1,![16,12,(-8),(-1),0,0,4,8,(-12),(-8)],![8,4,0,1,0,0,2,0,(-4),(-1)]⟩
def W72 : Bound := ⟨1,![0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0]⟩
def W73 : Bound := ⟨(-1),![0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0]⟩
def W74 : Bound := ⟨1,![0,32,(-8),0,1,(-2),0,4,0,(-32)],![0,32,0,0,4,(-16),0,0,0,(-4)]⟩
def W75 : Bound := ⟨(-1),![0,32,(-8),0,1,(-2),0,4,0,(-32)],![0,32,0,0,4,(-16),0,0,0,(-4)]⟩
def W76 : Bound := ⟨1,![0,32,(-8),1,1,(-2),0,4,0,(-32)],![0,32,0,0,4,(-16),0,0,0,(-4)]⟩
def W77 : Bound := ⟨(-1),![0,32,(-8),(-1),1,(-2),0,4,0,(-32)],![0,32,0,0,4,(-16),0,0,0,(-4)]⟩
def W78 : Bound := ⟨(-1),![3,3,2,2,3,0,0,1,0,0],![4,3,2,2,3,0,0,1,0,0]⟩
def W79 : Bound := ⟨1,![4,4,2,2,3,0,0,2,0,0],![4,3,2,2,4,0,0,1,0,0]⟩
def W80 : Bound := ⟨(-1),![4,2,2,2,3,0,0,0,0,0],![4,3,2,2,2,0,0,1,0,0]⟩
def W81 : Bound := ⟨1,![8,6,7,6,6,0,(-1),(-1),(-1),0],![8,5,3,4,5,0,1,2,1,0]⟩
def W82 : Bound := ⟨(-1),![8,6,1,2,6,0,1,5,1,0],![8,7,5,4,7,0,(-1),2,(-1),0]⟩
def W83 : Bound := ⟨(-1),![4,3,3,2,3,0,0,0,0,0],![4,3,2,3,3,0,0,1,0,0]⟩
def W84 : Bound := ⟨1,![4,2,0,0,3,0,1,2,1,0],![4,3,2,2,2,0,(-1),1,(-1),0]⟩
def W85 : Bound := ⟨(-1),![8,7,6,6,6,0,(-1),1,(-1),0],![8,6,4,4,7,0,1,2,1,0]⟩
def W86 : Bound := ⟨1,![8,6,3,3,6,1,1,3,1,0],![8,7,5,5,7,(-1),(-1),2,(-1),0]⟩
def W87 : Bound := ⟨(-1),![4,3,3,3,3,(-1),(-1),0,(-1),0],![4,2,1,1,2,1,1,1,1,0]⟩
def W88 : Bound := ⟨1,![0,0,(-1),(-1),0,0,1,1,0,0],![0,0,0,0,0,0,(-1),0,0,0]⟩
def W89 : Bound := ⟨(-1),![4,3,3,3,3,0,(-1),0,0,0],![4,3,2,2,3,0,1,1,0,0]⟩
def W90 : Bound := ⟨1,![4,3,3,3,3,0,(-1),0,(-1),0],![4,2,1,1,2,0,1,1,1,0]⟩
def W91 : Bound := ⟨(-1),![8,6,3,3,6,0,1,3,1,0],![8,7,5,5,7,0,(-1),2,(-1),0]⟩
def W92 : Bound := ⟨1,![4,3,2,2,3,0,0,2,1,0],![4,4,2,2,4,0,0,1,(-1),0]⟩
def W93 : Bound := ⟨(-1),![4,3,2,2,3,0,0,0,(-1),0],![4,2,2,2,2,0,0,1,1,0]⟩
def W94 : Bound := ⟨1,![4,3,3,3,3,0,0,0,0,1],![4,2,2,2,2,1,1,1,1,0]⟩
def W95 : Bound := ⟨(-1),![4,3,1,1,3,0,0,2,0,(-1)],![4,4,2,2,4,(-1),(-1),1,(-1),0]⟩
def W96 : Bound := ⟨(-1),![111,88,88,89,92,4,6,8,8,16],![128,97,128,31,64,32,64,(-32),(-1),0]⟩
def W97 : Bound := ⟨1,![112,88,88,89,91,4,6,8,8,16],![128,96,127,31,64,32,64,(-32),(-1),0]⟩
def W98 : Bound := ⟨(-1),![112,88,88,89,93,4,6,8,8,16],![128,98,129,31,64,32,64,(-32),(-1),0]⟩
def W99 : Bound := ⟨1,![112,88,88,89,93,4,6,9,8,16],![128,98,128,31,64,32,64,(-32),(-1),0]⟩
def W100 : Bound := ⟨(-1),![112,88,88,89,91,4,6,7,8,16],![128,96,128,31,64,32,64,(-32),(-1),0]⟩
def W101 : Bound := ⟨1,![112,88,88,90,92,4,6,8,8,16],![128,97,128,31,64,32,64,(-32),(-1),0]⟩
def W102 : Bound := ⟨(-1),![0,0,0,(-1),0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0]⟩
def W103 : Bound := ⟨1,![112,89,88,89,93,4,6,8,8,16],![128,97,129,31,64,32,64,(-32),(-1),0]⟩
def W104 : Bound := ⟨(-1),![112,87,88,89,91,4,6,8,8,16],![128,97,127,31,64,32,64,(-32),(-1),0]⟩
def W105 : Bound := ⟨(-1),![112,88,88,88,92,4,6,8,8,16],![128,97,128,31,64,32,64,(-32),(-1),0]⟩
def W106 : Bound := ⟨1,![113,88,88,89,92,4,6,8,8,16],![128,97,128,31,64,32,64,(-32),(-1),0]⟩
def W107 : Bound := ⟨(-1),![111,66,64,66,73,(-8),(-4),1,(-1),0],![128,97,97,126,64,1,(-64),(-32),(-32),(-16)]⟩
def W108 : Bound := ⟨1,![112,66,64,66,72,(-8),(-4),1,(-1),0],![128,96,96,126,64,1,(-64),(-32),(-32),(-16)]⟩
def W109 : Bound := ⟨(-1),![112,66,64,66,74,(-8),(-4),1,(-1),0],![128,98,98,126,64,1,(-64),(-32),(-32),(-16)]⟩
def W110 : Bound := ⟨1,![112,66,65,66,74,(-8),(-4),1,(-1),0],![128,98,97,126,64,1,(-64),(-32),(-32),(-16)]⟩
def W111 : Bound := ⟨(-1),![112,66,63,66,72,(-8),(-4),1,(-1),0],![128,96,97,126,64,1,(-64),(-32),(-32),(-16)]⟩
def W112 : Bound := ⟨1,![112,66,64,66,73,(-8),(-3),1,(-1),0],![128,97,97,126,64,1,(-64),(-32),(-32),(-16)]⟩
def W113 : Bound := ⟨(-1),![112,66,64,66,73,(-8),(-5),1,(-1),0],![128,97,97,126,64,1,(-64),(-32),(-32),(-16)]⟩
def W114 : Bound := ⟨1,![112,66,64,66,74,(-8),(-4),1,0,0],![128,97,98,126,64,1,(-64),(-32),(-32),(-16)]⟩
def W115 : Bound := ⟨(-1),![112,66,64,66,72,(-8),(-4),1,(-2),0],![128,97,96,126,64,1,(-64),(-32),(-32),(-16)]⟩
def W116 : Bound := ⟨(-1),![0,0,0,0,0,0,(-1),0,0,0],![0,0,0,0,0,0,0,0,0,0]⟩
def W117 : Bound := ⟨1,![113,66,64,66,73,(-8),(-4),1,(-1),0],![128,97,97,126,64,1,(-64),(-32),(-32),(-16)]⟩
def W118 : Bound := ⟨(-1),![9,6,10,(-11),1,1,8,(-8),(-4),(-2)],![8,4,0,1,0,2,(-4),2,(-2),0]⟩
def W119 : Bound := ⟨1,![10,6,10,(-11),0,1,8,(-8),(-4),(-2)],![8,3,(-1),1,0,2,(-4),2,(-2),0]⟩
def W120 : Bound := ⟨(-1),![10,6,10,(-11),2,1,8,(-8),(-4),(-2)],![8,5,1,1,0,2,(-4),2,(-2),0]⟩
def W121 : Bound := ⟨1,![10,6,11,(-11),2,1,8,(-8),(-4),(-2)],![8,5,0,1,0,2,(-4),2,(-2),0]⟩
def W122 : Bound := ⟨(-1),![10,6,9,(-11),0,1,8,(-8),(-4),(-2)],![8,3,0,1,0,2,(-4),2,(-2),0]⟩
def W123 : Bound := ⟨1,![10,6,10,(-10),1,1,8,(-8),(-4),(-2)],![8,4,0,1,0,2,(-4),2,(-2),0]⟩
def W124 : Bound := ⟨(-1),![10,6,10,(-12),1,1,8,(-8),(-4),(-2)],![8,4,0,1,0,2,(-4),2,(-2),0]⟩
def W125 : Bound := ⟨1,![10,7,10,(-11),2,1,8,(-8),(-4),(-2)],![8,4,1,1,0,2,(-4),2,(-2),0]⟩
def W126 : Bound := ⟨(-1),![10,5,10,(-11),0,1,8,(-8),(-4),(-2)],![8,4,(-1),1,0,2,(-4),2,(-2),0]⟩
def W127 : Bound := ⟨1,![11,6,10,(-11),1,1,8,(-8),(-4),(-2)],![8,4,0,1,0,2,(-4),2,(-2),0]⟩
def W128 : Bound := ⟨(-1),![159,64,64,(-113),8,8,128,(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W129 : Bound := ⟨1,![160,64,64,(-113),7,8,128,(-48),(-48),(-28)],![128,19,19,17,16,0,(-2),(-4),(-4),4]⟩
def W130 : Bound := ⟨(-1),![160,64,64,(-113),9,8,128,(-48),(-48),(-28)],![128,21,21,17,16,0,(-2),(-4),(-4),4]⟩
def W131 : Bound := ⟨1,![160,64,65,(-113),9,8,128,(-48),(-48),(-28)],![128,21,20,17,16,0,(-2),(-4),(-4),4]⟩
def W132 : Bound := ⟨(-1),![160,64,63,(-113),7,8,128,(-48),(-48),(-28)],![128,19,20,17,16,0,(-2),(-4),(-4),4]⟩
def W133 : Bound := ⟨1,![160,64,64,(-112),8,8,128,(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W134 : Bound := ⟨(-1),![160,64,64,(-114),8,8,128,(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W135 : Bound := ⟨1,![160,65,64,(-113),9,8,128,(-48),(-48),(-28)],![128,20,21,17,16,0,(-2),(-4),(-4),4]⟩
def W136 : Bound := ⟨(-1),![160,63,64,(-113),7,8,128,(-48),(-48),(-28)],![128,20,19,17,16,0,(-2),(-4),(-4),4]⟩
def W137 : Bound := ⟨(-1),![320,128,127,(-226),15,16,256,(-96),(-96),(-56)],![256,39,40,34,32,0,(-4),(-8),(-8),8]⟩
def W138 : Bound := ⟨1,![161,64,64,(-113),8,8,128,(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W139 : Bound := ⟨(-1),![159,64,64,143,8,8,(-128),(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W140 : Bound := ⟨1,![160,64,64,143,7,8,(-128),(-48),(-48),(-28)],![128,19,19,17,16,0,(-2),(-4),(-4),4]⟩
def W141 : Bound := ⟨(-1),![160,64,64,143,9,8,(-128),(-48),(-48),(-28)],![128,21,21,17,16,0,(-2),(-4),(-4),4]⟩
def W142 : Bound := ⟨1,![160,64,65,143,9,8,(-128),(-48),(-48),(-28)],![128,21,20,17,16,0,(-2),(-4),(-4),4]⟩
def W143 : Bound := ⟨(-1),![160,64,63,143,7,8,(-128),(-48),(-48),(-28)],![128,19,20,17,16,0,(-2),(-4),(-4),4]⟩
def W144 : Bound := ⟨1,![160,64,64,144,8,8,(-128),(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W145 : Bound := ⟨(-1),![160,64,64,142,8,8,(-128),(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W146 : Bound := ⟨1,![160,65,64,143,9,8,(-128),(-48),(-48),(-28)],![128,20,21,17,16,0,(-2),(-4),(-4),4]⟩
def W147 : Bound := ⟨(-1),![160,63,64,143,7,8,(-128),(-48),(-48),(-28)],![128,20,19,17,16,0,(-2),(-4),(-4),4]⟩
def W148 : Bound := ⟨(-1),![320,128,127,286,15,16,(-256),(-96),(-96),(-56)],![256,39,40,34,32,0,(-4),(-8),(-8),8]⟩
def W149 : Bound := ⟨1,![161,64,64,143,8,8,(-128),(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W150 : Bound := ⟨(-1),![38,26,26,(-30),2,0,24,(-24),(-24),(-8)],![32,4,6,(-8),2,0,2,(-4),(-2),(-1)]⟩
def W151 : Bound := ⟨1,![39,26,26,(-30),1,0,24,(-24),(-24),(-8)],![32,3,5,(-8),2,0,2,(-4),(-2),(-1)]⟩
def W152 : Bound := ⟨(-1),![39,26,26,(-30),3,0,24,(-24),(-24),(-8)],![32,5,7,(-8),2,0,2,(-4),(-2),(-1)]⟩
def W153 : Bound := ⟨1,![39,26,27,(-30),3,0,24,(-24),(-24),(-8)],![32,5,6,(-8),2,0,2,(-4),(-2),(-1)]⟩
def W154 : Bound := ⟨(-1),![39,26,25,(-30),1,0,24,(-24),(-24),(-8)],![32,3,6,(-8),2,0,2,(-4),(-2),(-1)]⟩
def W155 : Bound := ⟨1,![39,26,26,(-29),2,0,24,(-24),(-24),(-8)],![32,4,6,(-8),2,0,2,(-4),(-2),(-1)]⟩
def W156 : Bound := ⟨1,![39,27,26,(-30),3,0,24,(-24),(-24),(-8)],![32,4,7,(-8),2,0,2,(-4),(-2),(-1)]⟩
def W157 : Bound := ⟨(-1),![39,25,26,(-30),1,0,24,(-24),(-24),(-8)],![32,4,5,(-8),2,0,2,(-4),(-2),(-1)]⟩
def W158 : Bound := ⟨(-1),![39,26,26,(-31),2,0,24,(-24),(-24),(-8)],![32,4,6,(-8),2,0,2,(-4),(-2),(-1)]⟩
def W159 : Bound := ⟨1,![40,26,26,(-30),2,0,24,(-24),(-24),(-8)],![32,4,6,(-8),2,0,2,(-4),(-2),(-1)]⟩
def W160 : Bound := ⟨(-1),![37,24,24,33,0,0,(-40),(-24),(-24),(-8)],![32,4,(-2),1,0,0,(-8),2,(-4),(-2)]⟩
def W161 : Bound := ⟨1,![38,24,24,33,(-1),0,(-40),(-24),(-24),(-8)],![32,3,(-3),1,0,0,(-8),2,(-4),(-2)]⟩
def W162 : Bound := ⟨(-1),![38,24,24,33,1,0,(-40),(-24),(-24),(-8)],![32,5,(-1),1,0,0,(-8),2,(-4),(-2)]⟩
def W163 : Bound := ⟨1,![38,24,24,33,1,0,(-40),(-23),(-24),(-8)],![32,5,(-2),1,0,0,(-8),2,(-4),(-2)]⟩
def W164 : Bound := ⟨(-1),![38,24,24,33,(-1),0,(-40),(-25),(-24),(-8)],![32,3,(-2),1,0,0,(-8),2,(-4),(-2)]⟩
def W165 : Bound := ⟨1,![38,24,24,34,0,0,(-40),(-24),(-24),(-8)],![32,4,(-2),1,0,0,(-8),2,(-4),(-2)]⟩
def W166 : Bound := ⟨(-1),![38,24,24,32,0,0,(-40),(-24),(-24),(-8)],![32,4,(-2),1,0,0,(-8),2,(-4),(-2)]⟩
def W167 : Bound := ⟨1,![38,25,24,33,1,0,(-40),(-24),(-24),(-8)],![32,4,(-1),1,0,0,(-8),2,(-4),(-2)]⟩
def W168 : Bound := ⟨(-1),![38,23,24,33,(-1),0,(-40),(-24),(-24),(-8)],![32,4,(-3),1,0,0,(-8),2,(-4),(-2)]⟩
def W169 : Bound := ⟨1,![39,24,24,33,0,0,(-40),(-24),(-24),(-8)],![32,4,(-2),1,0,0,(-8),2,(-4),(-2)]⟩
def W170 : Bound := ⟨(-1),![159,64,64,47,8,8,(-32),(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W171 : Bound := ⟨1,![160,64,64,47,7,8,(-32),(-48),(-48),(-28)],![128,19,19,17,16,0,(-2),(-4),(-4),4]⟩
def W172 : Bound := ⟨(-1),![160,64,64,47,9,8,(-32),(-48),(-48),(-28)],![128,21,21,17,16,0,(-2),(-4),(-4),4]⟩
def W173 : Bound := ⟨1,![160,64,65,47,9,8,(-32),(-48),(-48),(-28)],![128,21,20,17,16,0,(-2),(-4),(-4),4]⟩
def W174 : Bound := ⟨(-1),![160,64,63,47,7,8,(-32),(-48),(-48),(-28)],![128,19,20,17,16,0,(-2),(-4),(-4),4]⟩
def W175 : Bound := ⟨1,![160,64,64,48,8,8,(-32),(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W176 : Bound := ⟨(-1),![160,64,64,46,8,8,(-32),(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W177 : Bound := ⟨1,![160,65,64,47,9,8,(-32),(-48),(-48),(-28)],![128,20,21,17,16,0,(-2),(-4),(-4),4]⟩
def W178 : Bound := ⟨(-1),![160,63,64,47,7,8,(-32),(-48),(-48),(-28)],![128,20,19,17,16,0,(-2),(-4),(-4),4]⟩
def W179 : Bound := ⟨(-1),![320,128,127,94,15,16,(-64),(-96),(-96),(-56)],![256,39,40,34,32,0,(-4),(-8),(-8),8]⟩
def W180 : Bound := ⟨1,![161,64,64,47,8,8,(-32),(-48),(-48),(-28)],![128,20,20,17,16,0,(-2),(-4),(-4),4]⟩
def W181 : Bound := ⟨1,![0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0]⟩
def W182 : Bound := ⟨(-1),![0,1,2,0,(-1),0,1,(-2),(-1),(-1)],![0,1,1,0,(-1),(-1),1,(-1),0,0]⟩
def W183 : Bound := ⟨1,![0,2,3,1,(-1),0,0,(-3),(-1),(-1)],![0,1,0,0,(-1),(-1),1,(-1),0,0]⟩
def W184 : Bound := ⟨(-1),![0,2,1,(-1),(-1),0,2,(-1),(-1),(-1)],![0,1,2,0,(-1),(-1),1,(-1),0,0]⟩
def W185 : Bound := ⟨1,![0,2,2,1,0,0,1,(-2),(-1),(-1)],![0,1,2,0,(-1),(-1),1,(-1),0,0]⟩
def W186 : Bound := ⟨(-1),![0,2,2,(-1),(-2),0,1,(-2),(-1),(-1)],![0,1,0,0,(-1),(-1),1,(-1),0,0]⟩
def W187 : Bound := ⟨1,![0,2,2,(-1),(-1),0,2,(-1),(-1),(-1)],![0,1,1,0,(-1),(-1),1,(-1),0,0]⟩
def W188 : Bound := ⟨(-1),![0,2,2,1,(-1),0,0,(-3),(-1),(-1)],![0,1,1,0,(-1),(-1),1,(-1),0,0]⟩
def W189 : Bound := ⟨1,![0,(-1),(-1),(-1),(-1),1,1,1,1,1],![0,0,0,0,0,0,0,0,0,0]⟩
def W190 : Bound := ⟨(-1),![0,1,1,1,1,(-1),(-1),(-1),(-1),(-1)],![0,0,0,0,0,0,0,0,0,0]⟩
def W191 : Bound := ⟨1,![0,2,2,(-1),(-1),0,3,(-1),(-1),(-1)],![0,1,2,0,(-1),(-1),1,(-1),0,0]⟩
def W192 : Bound := ⟨(-1),![0,2,2,1,(-1),0,(-1),(-3),(-1),(-1)],![0,1,0,0,(-1),(-1),1,(-1),0,0]⟩
def W193 : Bound := ⟨1,![0,2,2,1,0,0,0,(-2),(-1),(-1)],![0,1,1,0,(-1),(-1),1,(-1),0,0]⟩
def W194 : Bound := ⟨(-1),![0,2,2,(-1),(-2),0,2,(-2),(-1),(-1)],![0,1,1,0,(-1),(-1),1,(-1),0,0]⟩
def W195 : Bound := ⟨(-1),![0,4,3,(-1),(-2),0,3,(-3),(-2),(-2)],![0,2,3,0,(-2),(-2),2,(-2),0,0]⟩
def W196 : Bound := ⟨1,![0,3,2,0,(-1),0,1,(-2),(-1),(-1)],![0,1,1,0,(-1),(-1),1,(-1),0,0]⟩
def W197 : Bound := ⟨(-1),![0,(-1),(-12),0,(-8),0,3,14,16,16],![0,16,3,0,(-2),16,4,(-8),0,0]⟩
def W198 : Bound := ⟨1,![0,0,(-11),1,(-8),0,3,13,16,16],![0,16,3,0,(-2),16,4,(-8),0,0]⟩
def W199 : Bound := ⟨(-1),![0,0,(-13),(-1),(-8),0,3,15,16,16],![0,16,3,0,(-2),16,4,(-8),0,0]⟩
def W200 : Bound := ⟨1,![0,0,(-12),1,(-7),0,2,14,16,16],![0,16,3,0,(-2),16,4,(-8),0,0]⟩
def W201 : Bound := ⟨(-1),![0,0,(-12),(-1),(-9),0,4,14,16,16],![0,16,3,0,(-2),16,4,(-8),0,0]⟩
def W202 : Bound := ⟨1,![0,0,(-12),(-1),(-8),0,4,15,16,16],![0,16,3,0,(-2),16,4,(-8),0,0]⟩
def W203 : Bound := ⟨(-1),![0,0,0,1,0,0,(-1),(-1),0,0],![0,0,0,0,0,0,0,0,0,0]⟩
def W204 : Bound := ⟨(-1),![0,0,(-12),1,(-8),0,2,13,16,16],![0,16,3,0,(-2),16,4,(-8),0,0]⟩
def W205 : Bound := ⟨1,![0,1,(-12),0,(-8),0,3,14,16,16],![0,16,3,0,(-2),16,4,(-8),0,0]⟩
def W206 : Bound := ⟨(-1),![0,31,14,8,24,0,1,(-12),(-4),(-4)],![0,28,9,8,0,(-4),2,16,0,0]⟩
def W207 : Bound := ⟨1,![0,32,15,9,24,0,1,(-13),(-4),(-4)],![0,28,9,8,0,(-4),2,16,0,0]⟩
def W208 : Bound := ⟨(-1),![0,32,13,7,24,0,1,(-11),(-4),(-4)],![0,28,9,8,0,(-4),2,16,0,0]⟩
def W209 : Bound := ⟨1,![0,32,14,9,25,0,0,(-12),(-4),(-4)],![0,28,9,8,0,(-4),2,16,0,0]⟩
def W210 : Bound := ⟨(-1),![0,32,14,7,23,0,2,(-12),(-4),(-4)],![0,28,9,8,0,(-4),2,16,0,0]⟩
def W211 : Bound := ⟨1,![0,32,14,7,24,0,2,(-11),(-4),(-4)],![0,28,9,8,0,(-4),2,16,0,0]⟩
def W212 : Bound := ⟨(-1),![0,32,14,9,24,0,0,(-13),(-4),(-4)],![0,28,9,8,0,(-4),2,16,0,0]⟩
def W213 : Bound := ⟨(-1),![0,3,(-3),2,1,0,(-6),(-2),0,0],![0,4,(-4),2,0,0,(-5),(-1),0,0]⟩
def W214 : Bound := ⟨1,![0,4,(-2),3,1,0,(-6),(-3),0,0],![0,4,(-4),2,0,0,(-5),(-1),0,0]⟩
def W215 : Bound := ⟨(-1),![0,4,(-4),1,1,0,(-6),(-1),0,0],![0,4,(-4),2,0,0,(-5),(-1),0,0]⟩
def W216 : Bound := ⟨1,![0,0,0,1,1,0,(-1),0,0,0],![0,0,0,0,0,0,0,0,0,0]⟩
def W217 : Bound := ⟨(-1),![0,4,(-3),1,0,0,(-5),(-2),0,0],![0,4,(-4),2,0,0,(-5),(-1),0,0]⟩
def W218 : Bound := ⟨1,![0,4,(-3),1,1,0,(-5),(-1),0,0],![0,4,(-4),2,0,0,(-5),(-1),0,0]⟩
def W219 : Bound := ⟨(-1),![0,4,(-3),3,1,0,(-7),(-3),0,0],![0,4,(-4),2,0,0,(-5),(-1),0,0]⟩
def W220 : Bound := ⟨1,![0,4,(-3),3,2,0,(-7),(-2),0,0],![0,4,(-4),2,0,0,(-5),(-1),0,0]⟩
def W221 : Bound := ⟨1,![0,5,(-3),2,1,0,(-6),(-2),0,0],![0,4,(-4),2,0,0,(-5),(-1),0,0]⟩
def W222 : Bound := ⟨(-1),![0,15,(-14),(-16),(-17),16,8,20,16,0],![0,16,(-8),0,4,0,2,(-1),0,16]⟩
def W223 : Bound := ⟨1,![0,16,(-13),(-15),(-17),16,8,19,16,0],![0,16,(-8),0,4,0,2,(-1),0,16]⟩
def W224 : Bound := ⟨(-1),![0,16,(-15),(-17),(-17),16,8,21,16,0],![0,16,(-8),0,4,0,2,(-1),0,16]⟩
def W225 : Bound := ⟨(-1),![0,16,(-14),(-17),(-18),16,9,20,16,0],![0,16,(-8),0,4,0,2,(-1),0,16]⟩
def W226 : Bound := ⟨1,![0,16,(-14),(-17),(-17),16,9,21,16,0],![0,16,(-8),0,4,0,2,(-1),0,16]⟩
def W227 : Bound := ⟨(-1),![0,16,(-14),(-15),(-17),16,7,19,16,0],![0,16,(-8),0,4,0,2,(-1),0,16]⟩
def W228 : Bound := ⟨1,![0,16,(-14),(-15),(-16),16,7,20,16,0],![0,16,(-8),0,4,0,2,(-1),0,16]⟩
def W229 : Bound := ⟨(-1),![0,7,(-6),2,6,0,1,(-2),0,0],![0,8,3,2,0,0,(-8),4,0,0]⟩
def W230 : Bound := ⟨1,![0,8,(-5),3,6,0,1,(-3),0,0],![0,8,3,2,0,0,(-8),4,0,0]⟩
def W231 : Bound := ⟨(-1),![0,8,(-7),1,6,0,1,(-1),0,0],![0,8,3,2,0,0,(-8),4,0,0]⟩
def W232 : Bound := ⟨1,![0,8,(-6),3,7,0,0,(-2),0,0],![0,8,3,2,0,0,(-8),4,0,0]⟩
def W233 : Bound := ⟨(-1),![0,8,(-6),1,5,0,2,(-2),0,0],![0,8,3,2,0,0,(-8),4,0,0]⟩
def W234 : Bound := ⟨1,![0,8,(-6),1,6,0,2,(-1),0,0],![0,8,3,2,0,0,(-8),4,0,0]⟩
def W235 : Bound := ⟨(-1),![0,8,(-6),3,6,0,0,(-3),0,0],![0,8,3,2,0,0,(-8),4,0,0]⟩
def W236 : Bound := ⟨(-1),![0,7,2,0,0,0,1,4,0,0],![0,8,1,0,4,0,2,0,0,0]⟩
def W237 : Bound := ⟨1,![0,8,3,1,0,0,1,3,0,0],![0,8,1,0,4,0,2,0,0,0]⟩
def W238 : Bound := ⟨(-1),![0,8,1,(-1),0,0,1,5,0,0],![0,8,1,0,4,0,2,0,0,0]⟩
def W239 : Bound := ⟨1,![0,8,2,1,1,0,0,4,0,0],![0,8,1,0,4,0,2,0,0,0]⟩
def W240 : Bound := ⟨(-1),![0,8,2,(-1),(-1),0,2,4,0,0],![0,8,1,0,4,0,2,0,0,0]⟩
def W241 : Bound := ⟨1,![0,8,2,(-1),0,0,2,5,0,0],![0,8,1,0,4,0,2,0,0,0]⟩
def W242 : Bound := ⟨(-1),![0,8,2,1,0,0,0,3,0,0],![0,8,1,0,4,0,2,0,0,0]⟩
def W243 : Bound := ⟨1,![0,9,2,0,0,0,1,4,0,0],![0,8,1,0,4,0,2,0,0,0]⟩
def W244 : Bound := ⟨1,![0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0]⟩
def W245 : Bound := ⟨(-1),![0,0,0,0,(-1),0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0]⟩
def W246 : Bound := ⟨1,![0,0,0,0,(-1),1,0,0,0,1],![0,0,0,0,0,0,0,0,0,0]⟩
def W247 : Bound := ⟨(-1),![0,0,0,0,1,(-1),0,0,0,(-1)],![0,0,0,0,0,0,0,0,0,0]⟩

structure Entry where
  leftSide : Domain
  rightSide : Domain
  leftLayouts : List (ℕ × Layout)
  rightLayouts : List (ℕ × Layout)
  witness : Fin 10 → Witness

def agrees (e : Entry) : Bool :=
  e.leftLayouts.all (fun a => fits e.leftSide a.2) && e.rightLayouts.all (fun b => fits e.rightSide b.2) &&
    confirms e.leftSide e.rightSide e.witness

def known (p : ℕ × Layout) : Bool := decide (catalogue.toArray[p.1]?=some p.2)

def applicable (e : Entry) (i j : ℕ) : Bool :=
  e.leftLayouts.any (fun a => a.1==i) && e.rightLayouts.any (fun b => b.1==j)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem use_entry {e : Entry} (good : agrees e=true) (lookupA : e.leftLayouts.all known=true)
    (lookupB : e.rightLayouts.all known=true) {i j : ℕ} (mem : applicable e i j=true)
    {a b : Layout} (ai : catalogue[i]?=some a) (bj : catalogue[j]?=some b)
    {x y : ℕ} {u v : Counts} (ha : a.models x y u) (hb : b.models y x v) : observed x=observed y := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true] at good
  simp only [applicable,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at mem
  obtain ⟨⟨⟨k,aa⟩,ea,rfl⟩,⟨⟨l,bb⟩,eb,rfl⟩⟩ := mem
  have ka := List.all_eq_true.mp lookupA _ ea
  have kb := List.all_eq_true.mp lookupB _ eb
  simp [known,ai] at ka
  simp [known,bj] at kb
  subst aa; subst bb
  exact fixed_of_witness (good.1.1 _ ea) (good.1.2 _ eb) ha hb good.2

end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F0 : Entry := ⟨D0,D1,[(1640,layout1640),(1641,layout1641),(1642,layout1642),(1643,layout1643),(1672,layout1672),(1673,layout1673),(1674,layout1674),(1675,layout1675),(1768,layout1768),(1769,layout1769),(1770,layout1770),(1771,layout1771),(1800,layout1800),(1801,layout1801),(1802,layout1802),(1803,layout1803)],[(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651),(1680,layout1680),(1681,layout1681),(1682,layout1682),(1683,layout1683),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811)],![⟨W0,W1⟩,⟨W2,W3⟩,⟨W4,W5⟩,⟨W6,W7⟩,⟨W8,W9⟩,⟨W8,W9⟩,⟨W6,W7⟩,⟨W4,W5⟩,⟨W2,W3⟩,⟨W10,W1⟩]⟩
def F1 : Entry := ⟨D2,D3,[(1576,layout1576),(1577,layout1577),(1578,layout1578),(1579,layout1579),(1584,layout1584),(1585,layout1585),(1586,layout1586),(1587,layout1587),(1640,layout1640),(1641,layout1641),(1642,layout1642),(1643,layout1643),(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651)],[(1800,layout1800),(1801,layout1801),(1802,layout1802),(1803,layout1803),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811),(1864,layout1864),(1865,layout1865),(1866,layout1866),(1867,layout1867),(1872,layout1872),(1873,layout1873),(1874,layout1874),(1875,layout1875)],![⟨W0,W11⟩,⟨W12,W13⟩,⟨W14,W15⟩,⟨W16,W17⟩,⟨W18,W19⟩,⟨W18,W19⟩,⟨W16,W17⟩,⟨W14,W20⟩,⟨W12,W13⟩,⟨W21,W11⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F2 : Entry := ⟨D4,D5,[(1576,layout1576),(1577,layout1577),(1578,layout1578),(1579,layout1579)],[(1576,layout1576),(1577,layout1577),(1578,layout1578),(1579,layout1579),(1584,layout1584),(1585,layout1585),(1586,layout1586),(1587,layout1587),(1640,layout1640),(1641,layout1641),(1642,layout1642),(1643,layout1643),(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651),(1672,layout1672),(1673,layout1673),(1674,layout1674),(1675,layout1675),(1680,layout1680),(1681,layout1681),(1682,layout1682),(1683,layout1683),(1768,layout1768),(1769,layout1769),(1770,layout1770),(1771,layout1771),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779),(1800,layout1800),(1801,layout1801),(1802,layout1802),(1803,layout1803),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811),(1864,layout1864),(1865,layout1865),(1866,layout1866),(1867,layout1867),(1872,layout1872),(1873,layout1873),(1874,layout1874),(1875,layout1875)],![⟨W0,W22⟩,⟨W23,W24⟩,⟨W25,W26⟩,⟨W27,W28⟩,⟨W29,W30⟩,⟨W31,W32⟩,⟨W33,W34⟩,⟨W35,W36⟩,⟨W37,W38⟩,⟨W39,W40⟩]⟩
def F3 : Entry := ⟨D5,D6,[(1576,layout1576),(1577,layout1577),(1578,layout1578),(1579,layout1579),(1584,layout1584),(1585,layout1585),(1586,layout1586),(1587,layout1587),(1640,layout1640),(1641,layout1641),(1642,layout1642),(1643,layout1643),(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651),(1672,layout1672),(1673,layout1673),(1674,layout1674),(1675,layout1675),(1680,layout1680),(1681,layout1681),(1682,layout1682),(1683,layout1683),(1768,layout1768),(1769,layout1769),(1770,layout1770),(1771,layout1771),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779),(1800,layout1800),(1801,layout1801),(1802,layout1802),(1803,layout1803),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811),(1864,layout1864),(1865,layout1865),(1866,layout1866),(1867,layout1867),(1872,layout1872),(1873,layout1873),(1874,layout1874),(1875,layout1875)],[(1872,layout1872),(1873,layout1873),(1874,layout1874),(1875,layout1875)],![⟨W0,W41⟩,⟨W42,W43⟩,⟨W44,W45⟩,⟨W46,W47⟩,⟨W48,W49⟩,⟨W48,W49⟩,⟨W46,W47⟩,⟨W44,W45⟩,⟨W42,W43⟩,⟨W50,W41⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F4 : Entry := ⟨D5,D7,[(1576,layout1576),(1577,layout1577),(1578,layout1578),(1579,layout1579),(1584,layout1584),(1585,layout1585),(1586,layout1586),(1587,layout1587),(1640,layout1640),(1641,layout1641),(1642,layout1642),(1643,layout1643),(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651),(1672,layout1672),(1673,layout1673),(1674,layout1674),(1675,layout1675),(1680,layout1680),(1681,layout1681),(1682,layout1682),(1683,layout1683),(1768,layout1768),(1769,layout1769),(1770,layout1770),(1771,layout1771),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779),(1800,layout1800),(1801,layout1801),(1802,layout1802),(1803,layout1803),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811),(1864,layout1864),(1865,layout1865),(1866,layout1866),(1867,layout1867),(1872,layout1872),(1873,layout1873),(1874,layout1874),(1875,layout1875)],[(1864,layout1864),(1865,layout1865),(1866,layout1866),(1867,layout1867)],![⟨W0,W51⟩,⟨W52,W53⟩,⟨W54,W55⟩,⟨W56,W57⟩,⟨W58,W59⟩,⟨W58,W59⟩,⟨W56,W57⟩,⟨W54,W55⟩,⟨W52,W53⟩,⟨W60,W51⟩]⟩
def F5 : Entry := ⟨D8,D1,[(1584,layout1584),(1585,layout1585),(1586,layout1586),(1587,layout1587),(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651)],[(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651),(1680,layout1680),(1681,layout1681),(1682,layout1682),(1683,layout1683),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811)],![⟨W0,W61⟩,⟨W62,W63⟩,⟨W64,W65⟩,⟨W66,W67⟩,⟨W68,W69⟩,⟨W68,W69⟩,⟨W66,W67⟩,⟨W64,W70⟩,⟨W62,W63⟩,⟨W71,W61⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F6 : Entry := ⟨D9,D9,[(3235,layout3235),(3236,layout3236),(3237,layout3237),(3247,layout3247),(3248,layout3248),(3249,layout3249),(3253,layout3253),(3254,layout3254),(3255,layout3255),(3256,layout3256),(3257,layout3257),(3258,layout3258)],[(3235,layout3235),(3236,layout3236),(3237,layout3237),(3247,layout3247),(3248,layout3248),(3249,layout3249),(3253,layout3253),(3254,layout3254),(3255,layout3255),(3256,layout3256),(3257,layout3257),(3258,layout3258)],![⟨W72,W73⟩,⟨W74,W75⟩,⟨W74,W75⟩,⟨W76,W77⟩,⟨W74,W75⟩,⟨W74,W75⟩,⟨W76,W77⟩,⟨W74,W75⟩,⟨W72,W73⟩,⟨W72,W73⟩]⟩
def F7 : Entry := ⟨D2,D2,[(1576,layout1576),(1577,layout1577),(1578,layout1578),(1579,layout1579),(1584,layout1584),(1585,layout1585),(1586,layout1586),(1587,layout1587),(1640,layout1640),(1641,layout1641),(1642,layout1642),(1643,layout1643),(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651)],[(1576,layout1576),(1577,layout1577),(1578,layout1578),(1579,layout1579),(1584,layout1584),(1585,layout1585),(1586,layout1586),(1587,layout1587),(1640,layout1640),(1641,layout1641),(1642,layout1642),(1643,layout1643),(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651)],![⟨W0,W78⟩,⟨W79,W80⟩,⟨W81,W82⟩,⟨W27,W83⟩,⟨W84,W85⟩,⟨W86,W87⟩,⟨W88,W89⟩,⟨W90,W91⟩,⟨W92,W93⟩,⟨W94,W95⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F8 : Entry := ⟨D2,D10,[(1576,layout1576),(1577,layout1577),(1578,layout1578),(1579,layout1579),(1584,layout1584),(1585,layout1585),(1586,layout1586),(1587,layout1587),(1640,layout1640),(1641,layout1641),(1642,layout1642),(1643,layout1643),(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651)],[(1672,layout1672),(1673,layout1673),(1674,layout1674),(1675,layout1675)],![⟨W0,W96⟩,⟨W97,W98⟩,⟨W99,W100⟩,⟨W101,W102⟩,⟨W103,W104⟩,⟨W103,W104⟩,⟨W101,W105⟩,⟨W99,W100⟩,⟨W97,W98⟩,⟨W106,W96⟩]⟩
def F9 : Entry := ⟨D2,D11,[(1576,layout1576),(1577,layout1577),(1578,layout1578),(1579,layout1579),(1584,layout1584),(1585,layout1585),(1586,layout1586),(1587,layout1587),(1640,layout1640),(1641,layout1641),(1642,layout1642),(1643,layout1643),(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651)],[(1768,layout1768),(1769,layout1769),(1770,layout1770),(1771,layout1771),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779)],![⟨W0,W107⟩,⟨W108,W109⟩,⟨W110,W111⟩,⟨W112,W113⟩,⟨W114,W115⟩,⟨W114,W115⟩,⟨W112,W116⟩,⟨W110,W111⟩,⟨W108,W109⟩,⟨W117,W107⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F10 : Entry := ⟨D12,D11,[(1672,layout1672),(1673,layout1673),(1674,layout1674),(1675,layout1675),(1680,layout1680),(1681,layout1681),(1682,layout1682),(1683,layout1683)],[(1768,layout1768),(1769,layout1769),(1770,layout1770),(1771,layout1771),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779)],![⟨W0,W118⟩,⟨W119,W120⟩,⟨W121,W122⟩,⟨W123,W124⟩,⟨W125,W126⟩,⟨W125,W126⟩,⟨W123,W102⟩,⟨W121,W122⟩,⟨W119,W120⟩,⟨W127,W118⟩]⟩
def F11 : Entry := ⟨D12,D3,[(1672,layout1672),(1673,layout1673),(1674,layout1674),(1675,layout1675),(1680,layout1680),(1681,layout1681),(1682,layout1682),(1683,layout1683)],[(1800,layout1800),(1801,layout1801),(1802,layout1802),(1803,layout1803),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811),(1864,layout1864),(1865,layout1865),(1866,layout1866),(1867,layout1867),(1872,layout1872),(1873,layout1873),(1874,layout1874),(1875,layout1875)],![⟨W0,W128⟩,⟨W129,W130⟩,⟨W131,W132⟩,⟨W133,W134⟩,⟨W135,W136⟩,⟨W135,W136⟩,⟨W133,W134⟩,⟨W131,W137⟩,⟨W129,W130⟩,⟨W138,W128⟩]⟩
def F12 : Entry := ⟨D11,D3,[(1768,layout1768),(1769,layout1769),(1770,layout1770),(1771,layout1771),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779)],[(1800,layout1800),(1801,layout1801),(1802,layout1802),(1803,layout1803),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811),(1864,layout1864),(1865,layout1865),(1866,layout1866),(1867,layout1867),(1872,layout1872),(1873,layout1873),(1874,layout1874),(1875,layout1875)],![⟨W0,W139⟩,⟨W140,W141⟩,⟨W142,W143⟩,⟨W144,W145⟩,⟨W146,W147⟩,⟨W146,W147⟩,⟨W144,W145⟩,⟨W142,W148⟩,⟨W140,W141⟩,⟨W149,W139⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F13 : Entry := ⟨D12,D12,[(1672,layout1672),(1673,layout1673),(1674,layout1674),(1675,layout1675),(1680,layout1680),(1681,layout1681),(1682,layout1682),(1683,layout1683)],[(1672,layout1672),(1673,layout1673),(1674,layout1674),(1675,layout1675),(1680,layout1680),(1681,layout1681),(1682,layout1682),(1683,layout1683)],![⟨W0,W150⟩,⟨W151,W152⟩,⟨W153,W154⟩,⟨W155,W102⟩,⟨W156,W157⟩,⟨W156,W157⟩,⟨W155,W158⟩,⟨W153,W154⟩,⟨W151,W152⟩,⟨W159,W150⟩]⟩
def F14 : Entry := ⟨D11,D11,[(1768,layout1768),(1769,layout1769),(1770,layout1770),(1771,layout1771),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779)],[(1768,layout1768),(1769,layout1769),(1770,layout1770),(1771,layout1771),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779)],![⟨W0,W160⟩,⟨W161,W162⟩,⟨W163,W164⟩,⟨W165,W166⟩,⟨W167,W168⟩,⟨W167,W168⟩,⟨W165,W166⟩,⟨W163,W164⟩,⟨W161,W162⟩,⟨W169,W160⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F15 : Entry := ⟨D3,D3,[(1800,layout1800),(1801,layout1801),(1802,layout1802),(1803,layout1803),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811),(1864,layout1864),(1865,layout1865),(1866,layout1866),(1867,layout1867),(1872,layout1872),(1873,layout1873),(1874,layout1874),(1875,layout1875)],[(1800,layout1800),(1801,layout1801),(1802,layout1802),(1803,layout1803),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811),(1864,layout1864),(1865,layout1865),(1866,layout1866),(1867,layout1867),(1872,layout1872),(1873,layout1873),(1874,layout1874),(1875,layout1875)],![⟨W0,W170⟩,⟨W171,W172⟩,⟨W173,W174⟩,⟨W175,W176⟩,⟨W177,W178⟩,⟨W177,W178⟩,⟨W175,W176⟩,⟨W173,W179⟩,⟨W171,W172⟩,⟨W180,W170⟩]⟩
def F16 : Entry := ⟨D13,D13,[(4075,layout4075),(4078,layout4078),(4087,layout4087),(4090,layout4090)],[(4075,layout4075),(4078,layout4078),(4087,layout4087),(4090,layout4090)],![⟨W72,W73⟩,⟨W181,W182⟩,⟨W183,W184⟩,⟨W185,W186⟩,⟨W187,W188⟩,⟨W189,W190⟩,⟨W191,W192⟩,⟨W193,W194⟩,⟨W183,W195⟩,⟨W196,W182⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F17 : Entry := ⟨D14,D13,[(4027,layout4027),(4030,layout4030)],[(4075,layout4075),(4078,layout4078),(4087,layout4087),(4090,layout4090)],![⟨W72,W73⟩,⟨W181,W197⟩,⟨W198,W199⟩,⟨W200,W201⟩,⟨W202,W203⟩,⟨W189,W190⟩,⟨W202,W204⟩,⟨W200,W201⟩,⟨W198,W199⟩,⟨W205,W197⟩]⟩
def F18 : Entry := ⟨D15,D16,[(4030,layout4030),(4042,layout4042)],[(4039,layout4039),(4042,layout4042),(4087,layout4087),(4090,layout4090)],![⟨W72,W73⟩,⟨W181,W206⟩,⟨W207,W208⟩,⟨W209,W210⟩,⟨W211,W212⟩,⟨W189,W190⟩,⟨W211,W212⟩,⟨W209,W210⟩,⟨W207,W208⟩,⟨W181,W206⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F19 : Entry := ⟨D14,D17,[(4027,layout4027),(4030,layout4030)],[(4027,layout4027),(4030,layout4030),(4075,layout4075),(4078,layout4078)],![⟨W72,W73⟩,⟨W181,W213⟩,⟨W214,W215⟩,⟨W216,W217⟩,⟨W218,W219⟩,⟨W189,W190⟩,⟨W218,W219⟩,⟨W220,W217⟩,⟨W214,W215⟩,⟨W221,W213⟩]⟩
def F20 : Entry := ⟨D18,D17,[(4042,layout4042)],[(4027,layout4027),(4030,layout4030),(4075,layout4075),(4078,layout4078)],![⟨W72,W73⟩,⟨W181,W222⟩,⟨W223,W224⟩,⟨W216,W225⟩,⟨W226,W227⟩,⟨W189,W190⟩,⟨W226,W227⟩,⟨W228,W225⟩,⟨W223,W224⟩,⟨W181,W222⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def F21 : Entry := ⟨D19,D20,[(4030,layout4030),(4078,layout4078)],[(4039,layout4039),(4042,layout4042)],![⟨W72,W73⟩,⟨W181,W229⟩,⟨W230,W231⟩,⟨W232,W233⟩,⟨W234,W235⟩,⟨W189,W190⟩,⟨W234,W235⟩,⟨W216,W233⟩,⟨W230,W231⟩,⟨W181,W229⟩]⟩
def F22 : Entry := ⟨D20,D21,[(4039,layout4039),(4042,layout4042)],[(4042,layout4042),(4090,layout4090)],![⟨W72,W73⟩,⟨W181,W236⟩,⟨W237,W238⟩,⟨W239,W240⟩,⟨W241,W242⟩,⟨W189,W190⟩,⟨W241,W242⟩,⟨W239,W240⟩,⟨W237,W238⟩,⟨W243,W236⟩]⟩
def F23 : Entry := ⟨D22,D22,[(5667,layout5667)],[(5667,layout5667)],![⟨W72,W73⟩,⟨W72,W73⟩,⟨W72,W73⟩,⟨W72,W73⟩,⟨W244,W245⟩,⟨W246,W247⟩,⟨W72,W73⟩,⟨W72,W73⟩,⟨W72,W73⟩,⟨W244,W245⟩]⟩
end KaprekarFixedData

namespace KaprekarFixedData
open KaprekarAtoms KaprekarColumns KaprekarFixed

def allNamed : List (ℕ × Layout) := [(1576,layout1576),(1577,layout1577),(1578,layout1578),(1579,layout1579),(1584,layout1584),(1585,layout1585),(1586,layout1586),(1587,layout1587),(1640,layout1640),(1641,layout1641),(1642,layout1642),(1643,layout1643),(1648,layout1648),(1649,layout1649),(1650,layout1650),(1651,layout1651),(1672,layout1672),(1673,layout1673),(1674,layout1674),(1675,layout1675),(1680,layout1680),(1681,layout1681),(1682,layout1682),(1683,layout1683),(1768,layout1768),(1769,layout1769),(1770,layout1770),(1771,layout1771),(1776,layout1776),(1777,layout1777),(1778,layout1778),(1779,layout1779),(1800,layout1800),(1801,layout1801),(1802,layout1802),(1803,layout1803),(1808,layout1808),(1809,layout1809),(1810,layout1810),(1811,layout1811),(1864,layout1864),(1865,layout1865),(1866,layout1866),(1867,layout1867),(1872,layout1872),(1873,layout1873),(1874,layout1874),(1875,layout1875),(3235,layout3235),(3236,layout3236),(3237,layout3237),(3247,layout3247),(3248,layout3248),(3249,layout3249),(3253,layout3253),(3254,layout3254),(3255,layout3255),(3256,layout3256),(3257,layout3257),(3258,layout3258),(4027,layout4027),(4030,layout4030),(4039,layout4039),(4042,layout4042),(4075,layout4075),(4078,layout4078),(4087,layout4087),(4090,layout4090),(5667,layout5667)]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem all_known : allNamed.all known=true := by decide +kernel

def entries0 : List Entry := [F0,F1]
def entries1 : List Entry := [F2,F3]
def entries2 : List Entry := [F4,F5]
def entries3 : List Entry := [F6,F7]
def entries4 : List Entry := [F8,F9]
def entries5 : List Entry := [F10,F11,F12]
def entries6 : List Entry := [F13,F14]
def entries7 : List Entry := [F15,F16]
def entries8 : List Entry := [F17,F18]
def entries9 : List Entry := [F19,F20]
def entries10 : List Entry := [F21,F22,F23]
def entries : List Entry := entries0 ++ entries1 ++ entries2 ++ entries3 ++ entries4 ++ entries5 ++ entries6 ++ entries7 ++ entries8 ++ entries9 ++ entries10
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem entries_ok : entries.all agrees = true := by
  have okF0 : agrees F0=true := by decide +kernel
  have okF1 : agrees F1=true := by decide +kernel
  have okF2 : agrees F2=true := by decide +kernel
  have okF3 : agrees F3=true := by decide +kernel
  have okF4 : agrees F4=true := by decide +kernel
  have okF5 : agrees F5=true := by decide +kernel
  have okF6 : agrees F6=true := by decide +kernel
  have okF7 : agrees F7=true := by decide +kernel
  have okF8 : agrees F8=true := by decide +kernel
  have okF9 : agrees F9=true := by decide +kernel
  have okF10 : agrees F10=true := by decide +kernel
  have okF11 : agrees F11=true := by decide +kernel
  have okF12 : agrees F12=true := by decide +kernel
  have okF13 : agrees F13=true := by decide +kernel
  have okF14 : agrees F14=true := by decide +kernel
  have okF15 : agrees F15=true := by decide +kernel
  have okF16 : agrees F16=true := by decide +kernel
  have okF17 : agrees F17=true := by decide +kernel
  have okF18 : agrees F18=true := by decide +kernel
  have okF19 : agrees F19=true := by decide +kernel
  have okF20 : agrees F20=true := by decide +kernel
  have okF21 : agrees F21=true := by decide +kernel
  have okF22 : agrees F22=true := by decide +kernel
  have okF23 : agrees F23=true := by decide +kernel
  simp [entries,entries0,entries1,entries2,entries3,entries4,entries5,entries6,entries7,entries8,entries9,entries10,okF0,okF1,okF2,okF3,okF4,okF5,okF6,okF7,okF8,okF9,okF10,okF11,okF12,okF13,okF14,okF15,okF16,okF17,okF18,okF19,okF20,okF21,okF22,okF23]
def listedInputs (e : Entry) : Bool := e.leftLayouts.all allNamed.contains && e.rightLayouts.all allNamed.contains
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem inputs_ok : entries.all listedInputs=true := by decide +kernel
def fixedAt (i j : ℕ) : Bool := entries.any fun e => applicable e i j || applicable e j i
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem fixed_at {i j : ℕ} (mem : fixedAt i j=true) {a b : Layout}
    (ai : catalogue[i]?=some a) (bj : catalogue[j]?=some b) {x y : ℕ} {u v : Counts}
    (ha : a.models x y u) (hb : b.models y x v) : observed x=observed y := by
  obtain ⟨e,he,ab⟩ := List.any_eq_true.mp mem
  have hh := List.all_eq_true.mp inputs_ok e he
  simp only [listedInputs,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hh
  have la := List.all_eq_true.mpr (fun a ha => List.all_eq_true.mp all_known a (hh.1 a ha))
  have lb := List.all_eq_true.mpr (fun b hb => List.all_eq_true.mp all_known b (hh.2 b hb))
  have good := List.all_eq_true.mp entries_ok e he
  simp only [Bool.or_eq_true] at ab
  rcases ab with ab | ab
  · exact use_entry good la lb ab ai bj ha hb
  · exact (use_entry good la lb ab bj ai hb ha).symm

end KaprekarFixedData

/-! The two infinite families in Theorem 1.2 of Mayne, Shapiro and Van Cott.
Multiplicity zero is allowed in intermediate words and the final digit
is always nonzero. All cycle equalities use the original numerical map. -/
namespace KaprekarRuns
open OMA.S_oeis_a164734

theorem decimalPerm {r s : Runs}
    (hr : ∀ v ∈ r, v.1 < 10) (hs : ∀ v ∈ s, v.1 < 10)
    (hc : ∀ d : Fin 10, (expand r).count d.val = (expand s).count d.val) :
    (expand r).Perm (expand s) := by
  apply List.perm_iff_count.mpr
  intro d
  by_cases hd : d < 10
  · exact hc ⟨d,hd⟩
  have vanish (l : Runs) (hl : ∀ v ∈ l, v.1 < 10) : (expand l).count d = 0 := by
    apply List.count_eq_zero.mpr
    intro h
    obtain ⟨v,hv,rfl⟩ := mem_expand h
    exact hd (hl v hv)
  rw [vanish r hr, vanish s hs]

def oddA (j : ℕ) : Runs := [(1,1),(2,1),(3,j+2),(4,2),(5,2),(6,j+3),(9,2)]
def oddB (j : ℕ) : Runs := [(0,1),(2,3),(3,j+2),(6,j+2),(7,2),(8,2),(9,1)]

/-- Numerals named for the digit histogram they have. -/
def wordA (j : ℕ) : Runs :=
  [(1,1),(3,2),(4,1),(5,1),(6,j+1),(9,1),(2,1),(3,j),(4,1),(5,1),(6,2)] ++ [(9,1)]
def wordB (j : ℕ) : Runs :=
  [(2,2),(6,j+2),(7,1),(8,1),(9,1),(0,1),(2,1),(3,j+2),(7,1)] ++ [(8,1)]

theorem digitsA (j : ℕ) : Nat.digits 10 (value (wordA j)) = expand (wordA j) :=
  digits_value (by simp) (by decide) (by decide)
theorem digitsB (j : ℕ) : Nat.digits 10 (value (wordB j)) = expand (wordB j) :=
  digits_value (by simp) (by decide) (by decide)

theorem permA (j : ℕ) : (Nat.digits 10 (value (wordA j))).Perm (expand (oddA j)) := by
  rw [digitsA]
  apply decimalPerm (by simp [wordA]) (by simp [oddA])
  intro d
  fin_cases d <;> simp [count_expand, wordA, oddA] <;> omega

theorem permB (j : ℕ) : (Nat.digits 10 (value (wordB j))).Perm (expand (oddB j)) := by
  rw [digitsB]
  apply decimalPerm (by simp [wordB]) (by simp [oddB])
  intro d
  fin_cases d <;> simp [count_expand, wordB, oddB]

theorem odd_cycle (j : ℕ) :
    kap (value (wordA j)) = value (wordB j) ∧ kap (value (wordB j)) = value (wordA j) ∧
    value (wordA j) ≠ value (wordB j) := by
  constructor
  · apply difference (permA j) (by simp [oddA, List.pairwise_cons])
    simp [oddA, wordB, weight, List.reverse_cons, pow_add]
    ring
  constructor
  · apply difference (permB j) (by simp [oddB, List.pairwise_cons])
    simp [oddB, wordA, weight, List.reverse_cons, pow_add]
    ring
  · intro eq
    have ha := (permA j).count_eq 0
    have hb := (permB j).count_eq 0
    rw [eq] at ha
    rw [ha] at hb
    simp [count_expand, oddA, oddB] at hb

/-- e+1 counts the ones and e+1+t+s counts the nines. -/
def sharedHist (e t s : ℕ) : Runs :=
  [(1,e+1),(2,e+t+t+s+1),(3,e+s+1),(4,e+t+s+1),(5,e+t+s+1),
   (6,e+s+1),(7,e+t+t+s+1),(8,e+1),(9,e+t+s+1)]

/-- Subtracting the sorted arrangements of sharedHist e t s yields this word.
Its own histogram is sharedHist e s t. -/
def imageWord (e t s : ℕ) : Runs :=
  [(2,1),(1,e),(2,t+s),(3,e+1),(4,t),(5,e+s+1),(6,t),(7,e+s+1),(9,e+t+s+1),
   (1,1),(2,e+s),(3,t),(4,e+s+1),(5,t),(6,e+1),(7,t+s),(8,e)] ++ [(8,1)]

theorem image_digits (e t s : ℕ) :
    Nat.digits 10 (value (imageWord e t s)) = expand (imageWord e t s) :=
  digits_value (by simp) (by decide) (by decide)

theorem image_perm (e t s : ℕ) :
    (Nat.digits 10 (value (imageWord e t s))).Perm (expand (sharedHist e s t)) := by
  rw [image_digits]
  apply decimalPerm (by simp [imageWord]) (by simp [sharedHist])
  intro d
  fin_cases d <;> simp [count_expand, imageWord, sharedHist] <;> omega

theorem shared_step {x e t s : ℕ}
    (h : (Nat.digits 10 x).Perm (expand (sharedHist e t s))) :
    kap x = value (imageWord e t s) := by
  apply difference h (by simp [sharedHist, List.pairwise_cons])
  simp [sharedHist, imageWord, weight, List.reverse_cons, pow_add]
  ring

theorem shared_cycle (e t s : ℕ) :
    kap (value (imageWord e t s)) = value (imageWord e s t) ∧
    kap (value (imageWord e s t)) = value (imageWord e t s) ∧
    (value (imageWord e t s) = value (imageWord e s t) ↔ s = t) := by
  refine ⟨shared_step (image_perm ..), shared_step (image_perm ..), ?_⟩
  constructor
  · intro h
    have ha := (image_perm e t s).count_eq 3
    have hb := (image_perm e s t).count_eq 3
    rw [h] at ha
    rw [ha] at hb
    simp [count_expand, sharedHist] at hb
    omega
  · rintro rfl
    rfl

end KaprekarRuns

namespace KaprekarRuns
open OMA.S_oeis_a164734

theorem expand_length (r : Runs) : (expand r).length = (r.map Prod.snd).sum := by
  induction r with
  | nil => rfl
  | cons a t ih => simp [expand, ih]

theorem odd_length (j : ℕ) :
    (Nat.digits 10 (value (wordA j))).length = 13 + 2*j ∧
    (Nat.digits 10 (value (wordB j))).length = 13 + 2*j := by
  rw [(permA j).length_eq, (permB j).length_eq, expand_length, expand_length]
  simp [oddA, oddB]
  omega

theorem image_length (e t s : ℕ) :
    (Nat.digits 10 (value (imageWord e t s))).length = 9*(e+1)+7*(t+s) := by
  rw [(image_perm ..).length_eq, expand_length]
  simp [sharedHist]
  omega

theorem third_length (e i r : ℕ) :
    (Nat.digits 10 (value (imageWord e (r+i+1) r))).length = 16+7*i+9*e+14*r := by
  rw [image_length]; omega

/-- The three parameters can be recovered from one member's digit counts. -/
theorem image_injective {e t s e' t' s' : ℕ}
    (h : value (imageWord e t s) = value (imageWord e' t' s')) :
    e=e' ∧ t=t' ∧ s=s' := by
  have count (d : ℕ) : (expand (sharedHist e s t)).count d = (expand (sharedHist e' s' t')).count d := by
    rw [← (image_perm e t s).count_eq, ← (image_perm e' t' s').count_eq, h]
  have h1 := count 1
  have h3 := count 3
  have h9 := count 9
  simp [count_expand, sharedHist] at h1 h3 h9
  omega

/-- Choosing the larger of the two varying parameters first removes the
symmetry from an unordered cycle. -/
theorem unordered_third_injective {e i r e' i' r' : ℕ}
    (h : value (imageWord e (r+i+1) r) = value (imageWord e' (r'+i'+1) r') ∨
         value (imageWord e (r+i+1) r) = value (imageWord e' r' (r'+i'+1))) :
    e=e' ∧ i=i' ∧ r=r' := by
  rcases h with h | h <;> have eq := image_injective h <;> omega

/-- Exactly one member of the odd-length family has a zero. The two
members of every three-parameter cycle both omit zero. -/
theorem distinct_families (j e t s : ℕ) :
    value (wordB j) ≠ value (imageWord e t s) := by
  intro eq
  have hb := (permB j).count_eq 0
  have hi := (image_perm e t s).count_eq 0
  rw [eq] at hb
  rw [hi] at hb
  simp [count_expand, oddB, sharedHist] at hb

end KaprekarRuns

/-! An unbounded case of the coverage direction, Theorem 3.1 of Mayne,
Shapiro and Van Cott. If only the two outside entries of a sorted digit
list differ from their reflected partners, its only genuine two-cycle
has the indicated orientation. -/
namespace KaprekarRuns
open OMA.S_oeis_a164734

def outer (a b t k : ℕ) : Runs := [(a,1),(b,k),(a+t+1,1)]
def firstWord (t k : ℕ) : Runs := [(9-t,1),(9,k),(t,1)]

theorem first_step {x a b t k : ℕ}
    (p : (Nat.digits 10 x).Perm (expand (outer a b t k)))
    (h₁ : a ≤ b) (h₂ : b ≤ a+t+1) (ht : t ≤ 8) :
    kap x = value (firstWord t k) := by
  apply difference p
  · simp [outer, List.pairwise_cons] <;> omega
  · have h : ((9-t : ℕ) : ℤ) = 9 - (t:ℤ) := by omega
    simp [outer, firstWord, weight, List.reverse_cons, h]
    ring

private theorem checked_short : ∀ t : Fin 9, ∀ k : Fin 4,
    let y := value (firstWord t.val k.val)
    kap (kap y) = y → kap y ≠ y → kap y = 53955 ∧ y = 59994 := by
  decide +kernel

theorem kap_first_zero (k : ℕ) : kap (value (firstWord 0 k)) = 0 := by
  let r : Runs := [(9,k),(9,1)]
  have eq : value (firstWord 0 k) = value r := by
    have h : weight (firstWord 0 k) = weight r := by
      simp [firstWord, r, weight]
      ring
    rw [weight_eq, weight_eq] at h
    omega
  have hd := digits_value (r := [(9,k)]) (last := 9) (by simp) (by decide) (by decide)
  rw [eq]
  change kap (value r) = value []
  apply difference (r := r)
  · exact hd ▸ List.Perm.refl _
  · simp [r, List.pairwise_cons]
  · simp [r, weight, List.reverse_cons]
    ring

def secondWord (s j : ℕ) : Runs :=
  [(s+1,1),(9-s,1),(9,j+2),(s-1,1),(9-s,1)]

theorem second_step {t j : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 8) :
    kap (value (firstWord t (j+4))) = value (secondWord (min t (9-t)) j) := by
  let s := min t (9-t)
  let r : Runs := [(s,1),(9-s,1),(9,j+4)]
  have hd := digits_value (r := [(9-t,1),(9,j+4)]) (last := t)
    (by simp; omega) (by omega) (by omega)
  apply difference (r := r)
  · rw [show Nat.digits 10 (value (firstWord t (j+4))) = expand (firstWord t (j+4)) from hd]
    apply List.perm_iff_count.mpr
    intro d
    rw [count_expand, count_expand]
    dsimp [r, s, firstWord]
    rcases le_total t (9-t) with h | h
    · rw [min_eq_left h]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · rw [min_eq_right h]
      rw [show 9 - (9 - t) = t by omega]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  · simp [r, s, List.pairwise_cons] <;> omega
  · change weight r = weight r.reverse + weight (secondWord s j)
    have hs : 1 ≤ s ∧ s ≤ 4 := by dsimp [s]; omega
    have h₁ : ((9-s : ℕ) : ℤ) = 9-(s:ℤ) := by omega
    have h₂ : ((s-1 : ℕ) : ℤ) = (s:ℤ)-1 := by omega
    simp [r, secondWord, weight, List.reverse_cons, pow_add, h₁, h₂]
    ring

theorem second_sparse {s j : ℕ} (hs : 1 ≤ s) (hs' : s ≤ 4) (d : ℕ) :
    ((Nat.digits 10 (value (secondWord s j))).count d) < j+4 := by
  have hd := digits_value (r := [(s+1,1),(9-s,1),(9,j+2),(s-1,1)]) (last := 9-s)
    (by simp; omega) (by omega) (by omega)
  rw [show Nat.digits 10 (value (secondWord s j)) = expand (secondWord s j) from hd, count_expand]
  simp only [secondWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  split_ifs <;> omega

theorem only_one_unequal_pair {x a b t k : ℕ}
    (p : (Nat.digits 10 x).Perm (expand (outer a b t k)))
    (h₁ : a ≤ b) (h₂ : b ≤ a+t+1) (hd : a+t+1 < 10)
    (hcycle : kap (kap x) = x) (hproper : x ≠ kap x) :
    x = 53955 ∧ kap x = 59994 := by
  have ht : t ≤ 8 := by omega
  have hy := first_step p h₁ h₂ ht
  have hx : kap (value (firstWord t k)) = x := by rwa [← hy]
  by_cases hk : k < 4
  · have h := checked_short ⟨t, by omega⟩ ⟨k,hk⟩
    change (kap (kap (value (firstWord t k))) = value (firstWord t k)) →
      kap (value (firstWord t k)) ≠ value (firstWord t k) →
      kap (value (firstWord t k)) = 53955 ∧ value (firstWord t k) = 59994 at h
    rw [hx, ← hy] at h
    exact h rfl hproper
  by_cases hz : t = 0
  · subst t
    rw [kap_first_zero] at hx
    subst x
    exact False.elim (hproper (by decide))
  obtain ⟨j, rfl⟩ : ∃ j, k = j+4 := ⟨k-4, by omega⟩
  let s := min t (9-t)
  have hs : 1 ≤ s ∧ s ≤ 4 := by dsimp [s]; omega
  have hh := second_step (j:=j) (show 1 ≤ t by omega) ht
  have eqx : x = value (secondWord s j) := hx.symm.trans hh
  have hcount := p.count_eq b
  rw [count_expand, eqx] at hcount
  have hlt := second_sparse (j:=j) hs.1 hs.2 b
  simp only [outer, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true] at hcount
  omega

end KaprekarRuns

namespace KaprekarRuns
open OMA.S_oeis_a164734

def unordered (x y a b : ℕ) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)
def listed (x y : ℕ) : Prop :=
  unordered x y 53955 59994 ∨
  (∃ j, unordered x y (value (wordA j)) (value (wordB j))) ∨
  ∃ e i r, unordered x y (value (imageWord e (r+i+1) r)) (value (imageWord e r (r+i+1)))

def sameDigits (x y : ℕ) := (Nat.digits 10 x).Perm (Nat.digits 10 y)

def listedHistogram (x : ℕ) : Prop :=
    sameDigits x 53955 ∨ sameDigits x 59994 ∨
    (∃ j, sameDigits x (value (wordA j)) ∨ sameDigits x (value (wordB j))) ∨
    ∃ e t s, sameDigits x (value (imageWord e t s))

theorem kap_same_digits {x u : ℕ} (h : sameDigits x u) : kap x = kap u := by
  have forOrder (rel : ℕ → ℕ → Prop) [DecidableRel rel] [IsTotal ℕ rel]
      [IsTrans ℕ rel] [IsAntisymm ℕ rel] :
      (Nat.digits 10 x).insertionSort rel = (Nat.digits 10 u).insertionSort rel :=
    ((List.perm_insertionSort rel _).trans (h.trans (List.perm_insertionSort rel _).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
  simp only [kap,forOrder (· ≤ ·),forOrder (· ≥ ·)]

theorem recover {x u v : ℕ} (hx : kap (kap x) = x)
    (hu : kap u=v) (hv : kap v=u) (h : sameDigits x u) : x=u ∧ kap x=v := by
  have h' := (kap_same_digits h).trans hu
  exact ⟨hx.symm.trans ((congrArg kap h').trans hv),h'⟩

private theorem unordered_symm {x y a b : ℕ} (h : unordered x y a b) : unordered y x a b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

theorem listed_symm {x y : ℕ} (h : listed x y) : listed y x := by
  rcases h with h | ⟨j,h⟩ | ⟨e,i,r,h⟩
  · exact Or.inl (unordered_symm h)
  · exact Or.inr (Or.inl ⟨j,unordered_symm h⟩)
  · exact Or.inr (Or.inr ⟨e,i,r,unordered_symm h⟩)

theorem of_listedHistogram {x : ℕ} (hc : kap (kap x) = x) (hp : x ≠ kap x)
    (h : listedHistogram x) : listed x (kap x) := by
  have five : kap 53955 = 59994 ∧ kap 59994 = 53955 := by decide +kernel
  rcases h with h | h | ⟨j,h | h⟩ | ⟨e,t,s,h⟩
  · exact Or.inl (Or.inl (recover hc five.1 five.2 h))
  · exact Or.inl (Or.inr (recover hc five.2 five.1 h))
  · exact Or.inr (Or.inl ⟨j,Or.inl (recover hc (odd_cycle j).1 (odd_cycle j).2.1 h)⟩)
  · exact Or.inr (Or.inl ⟨j,Or.inr (recover hc (odd_cycle j).2.1 (odd_cycle j).1 h)⟩)
  · have pair := shared_cycle e t s
    obtain ⟨hx,hy⟩ := recover hc pair.1 pair.2.1 h
    rcases lt_trichotomy t s with small | eq | large
    · obtain ⟨i,hs⟩ : ∃ i, s=t+i+1 := ⟨s-t-1,by omega⟩
      subst s
      exact Or.inr (Or.inr ⟨e,i,t,Or.inr ⟨hx,hy⟩⟩)
    · subst s
      exact False.elim (hp (hx.trans hy.symm))
    · obtain ⟨i,ht⟩ : ∃ i, t=s+i+1 := ⟨t-s-1,by omega⟩
      subst t
      exact Or.inr (Or.inr ⟨e,i,s,Or.inl ⟨hx,hy⟩⟩)

/-- The numerical classification is equivalent to membership of a single
member's histogram from each proper two-cycle. -/
theorem coverage_iff :
    (∀ x, kap (kap x) = x → x ≠ kap x → listed x (kap x)) ↔
    (∀ x, kap (kap x) = x → x ≠ kap x → listedHistogram x ∨ listedHistogram (kap x)) := by
  constructor
  · intro h x hc hp
    left
    rcases h x hc hp with (⟨hx,_⟩ | ⟨hx,_⟩) | ⟨j,⟨hx,_⟩ | ⟨hx,_⟩⟩ | ⟨e,i,r,⟨hx,_⟩ | ⟨hx,_⟩⟩ <;> rw [hx]
    · exact Or.inl (List.Perm.refl _)
    · exact Or.inr (Or.inl (List.Perm.refl _))
    · exact Or.inr (Or.inr (Or.inl ⟨j,Or.inl (List.Perm.refl _)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨j,Or.inr (List.Perm.refl _)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e,r+i+1,r,List.Perm.refl _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e,r,r+i+1,List.Perm.refl _⟩))
  · intro h x hc hp
    rcases h x hc hp with h | h
    · exact of_listedHistogram hc hp h
    · have ch := of_listedHistogram (x:=kap x) (by rw [hc]) (by rwa [hc,ne_comm]) h
      rw [hc] at ch
      exact listed_symm ch

end KaprekarRuns

namespace KaprekarRecognition
open OMA.S_oeis_a164734 KaprekarRuns
abbrev Counts := Fin 10 → ℕ
def hist (x : ℕ) : Counts := fun d => (Nat.digits 10 x).count d.val

def Five (h : Counts) : Prop :=
  h 0=0 ∧ h 1=0 ∧ h 2=0 ∧ h 3=1 ∧ h 4=0 ∧ h 5=3 ∧ h 6=0 ∧ h 7=0 ∧ h 8=0 ∧ h 9=1

def OddFamily (h : Counts) : Prop :=
  h 0=1 ∧ h 1=0 ∧ h 2=3 ∧ h 4=0 ∧ h 5=0 ∧ h 6=h 3 ∧ h 7=2 ∧ h 8=2 ∧ h 9=1 ∧ 2≤h 3

def Third (h : Counts) : Prop :=
  h 0=0 ∧ h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 9 ∧ h 5=h 9 ∧
  h 2+h 3=2*h 9 ∧ 1≤h 1 ∧ h 9≤h 2 ∧ h 1≤h 3

def recognized (h : Counts) : Prop := Five h ∨ OddFamily h ∨ Third h

theorem same_of_hist {x y : ℕ} (h : hist x=hist y) : sameDigits x y := by
  apply List.perm_iff_count.mpr
  intro d
  by_cases hd : d<10
  · exact congrFun h ⟨d,hd⟩
  have vanish (n : ℕ) : (Nat.digits 10 n).count d = 0 :=
    List.count_eq_zero.mpr (fun hm => hd (Nat.digits_lt_base (by decide) hm))
  rw [vanish,vanish]

theorem recognize {x : ℕ} (h : recognized (hist x)) : listedHistogram x := by
  rcases h with h | h | h
  · left
    apply same_of_hist
    rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    funext d
    fin_cases d <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
                          | exact h5 | exact h6 | exact h7 | exact h8 | exact h9
  · refine Or.inr (Or.inr (Or.inl ⟨hist x 3-2, Or.inr ?_⟩))
    apply same_of_hist
    rcases h with ⟨h0,h1,h2,h4,h5,h6,h7,h8,h9,hl⟩
    funext d
    change _ = (Nat.digits 10 (value (wordB _))).count d.val
    rw [(permB _).count_eq]
    fin_cases d <;> simp [count_expand,oddB] <;> omega
  · let e := hist x 1-1
    let t := hist x 2-hist x 9
    let s := hist x 3-hist x 1
    refine Or.inr (Or.inr (Or.inr ⟨e,s,t,?_⟩))
    apply same_of_hist
    rcases h with ⟨h0,h18,h27,h36,h49,h59,h239,h1,h92,h13⟩
    funext d
    change _ = (Nat.digits 10 (value (imageWord _ _ _))).count d.val
    rw [(image_perm ..).count_eq]
    fin_cases d <;> simp [count_expand,sharedHist,e,t,s] <;> omega

theorem classified {x y : ℕ} (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y)
    (h : hist x=hist y ∨ recognized (hist x) ∨ recognized (hist y)) : listed x y := by
  rcases h with h | h | h
  · exact False.elim (hp (hyx.symm.trans ((kap_same_digits (same_of_hist h)).symm.trans hxy)))
  · rw [←hxy]
    exact of_listedHistogram (by rw [hxy,hyx]) (hxy ▸ hp) (recognize h)
  · apply listed_symm
    rw [←hyx]
    exact of_listedHistogram (by rw [hyx,hxy]) (hyx ▸ hp.symm) (recognize h)

end KaprekarRecognition

namespace KaprekarCompleteCases
open KaprekarColumns KaprekarRecognition OMA.S_oeis_a164734 KaprekarRuns

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem sumTen (f : Fin 10 → ℕ) : (∑ j, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = _
  omega

private abbrev decimalRow (u : KaprekarColumns.Counts) (a b c e f g h i j k : ℕ) := u 0*a + u 1*b + u 2*c + u 3*e + u 4*f + u 5*g + u 6*h + u 7*i + u 8*j + u 9*k

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem inputRow {l : Layout} {x y : ℕ} {u : KaprekarColumns.Counts} (h : l.models x y u) (d : Fin 10) :
    hist x d = l.input.base d + decimalRow u (l.input.col 0 d) (l.input.col 1 d) (l.input.col 2 d) (l.input.col 3 d) (l.input.col 4 d) (l.input.col 5 d) (l.input.col 6 d) (l.input.col 7 d) (l.input.col 8 d) (l.input.col 9 d) := by
  have e := h.2.1 d
  change hist x d = l.input.base d + ∑ j : Fin 10, u j * l.input.col j d at e
  rw [sumTen] at e
  exact e

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem outputRow {l : Layout} {x y : ℕ} {u : KaprekarColumns.Counts} (h : l.models x y u) (d : Fin 10) :
    hist y d = l.output.base d + decimalRow u (l.output.col 0 d) (l.output.col 1 d) (l.output.col 2 d) (l.output.col 3 d) (l.output.col 4 d) (l.output.col 5 d) (l.output.col 6 d) (l.output.col 7 d) (l.output.col 8 d) (l.output.col 9 d) := by
  have e := h.2.2 d
  change hist y d = l.output.base d + ∑ j : Fin 10, u j * l.output.col j d at e
  rw [sumTen] at e
  exact e

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem zero_if_disabled {l : Layout} {x y : ℕ} {u : KaprekarColumns.Counts}
    (h : l.models x y u) {j : Fin 10} (off : ¬ l.enabled j) : u j=0 := by
  by_contra! pos
  exact off (h.1 j (by omega))

def layout2445 : Layout := ⟨0,9,3,[true,true,false,false,true,false],6⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows2445 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout2445.models x y u) :
    hist x 0 = 1 + (u 9) ∧
    hist x 1 = (u 8) ∧
    hist x 2 = (u 5) + (u 6) + (u 7) ∧
    hist x 3 = 1 + (u 3) + (u 4) ∧
    hist x 4 = 0 ∧
    hist x 5 = 0 ∧
    hist x 6 = 1 + (u 0) + (u 3) ∧
    hist x 7 = (u 4) + (u 5) ∧
    hist x 8 = (u 6) ∧
    hist x 9 = 1 + (u 7) + (u 8) + (u 9) ∧
    hist y 0 = (u 9) ∧
    hist y 1 = 1 + (u 8) ∧
    hist y 2 = 1 + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = 1 + (u 3) + (u 6) ∧
    hist y 7 = (u 7) ∧
    hist y 8 = (u 8) ∧
    hist y 9 = 1 + (u 0) + (u 9) := by
  have off1 : u 1=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off2 : u 2=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 1 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := inputRow h 0
  have y0 : hist y 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 0 + decimalRow u 0 0 0 0 0 0 0 0 1 0 := inputRow h 1
  have y1 : hist y 1 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 1 1 1 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 1 + decimalRow u 0 1 1 1 1 0 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 0 + decimalRow u 0 1 0 0 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 0 + decimalRow u 0 0 1 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 1 + decimalRow u 1 0 0 1 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 1 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 0 1 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 0 1 1 1 := inputRow h 9
  have y9 : hist y 9 = 1 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off1, off2] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout2453 : Layout := ⟨0,9,3,[true,false,true,false,true,false],6⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows2453 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout2453.models x y u) :
    hist x 0 = 1 + (u 9) ∧
    hist x 1 = (u 7) + (u 8) ∧
    hist x 2 = (u 5) + (u 6) ∧
    hist x 3 = 1 + (u 3) + (u 4) ∧
    hist x 4 = 0 ∧
    hist x 5 = 0 ∧
    hist x 6 = 1 + (u 0) + (u 3) ∧
    hist x 7 = (u 4) + (u 5) ∧
    hist x 8 = (u 6) + (u 7) ∧
    hist x 9 = 1 + (u 8) + (u 9) ∧
    hist y 0 = (u 9) ∧
    hist y 1 = 1 + (u 8) ∧
    hist y 2 = 1 + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = 1 + (u 3) + (u 6) ∧
    hist y 7 = (u 7) ∧
    hist y 8 = (u 8) ∧
    hist y 9 = 1 + (u 0) + (u 9) := by
  have off1 : u 1=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off2 : u 2=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 1 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := inputRow h 0
  have y0 : hist y 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 0 + decimalRow u 0 0 0 0 0 0 0 1 1 0 := inputRow h 1
  have y1 : hist y 1 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 1 1 0 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 1 + decimalRow u 0 1 1 1 1 0 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 0 + decimalRow u 0 1 0 0 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 0 + decimalRow u 0 0 1 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 1 + decimalRow u 1 0 0 1 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 1 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 0 1 1 0 0 := inputRow h 8
  have y8 : hist y 8 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 0 0 1 1 := inputRow h 9
  have y9 : hist y 9 = 1 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off1, off2] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout2457 : Layout := ⟨0,9,3,[false,true,true,false,true,false],6⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows2457 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout2457.models x y u) :
    hist x 0 = 1 + (u 8) + (u 9) ∧
    hist x 1 = (u 7) ∧
    hist x 2 = (u 5) + (u 6) ∧
    hist x 3 = 1 + (u 3) + (u 4) ∧
    hist x 4 = 0 ∧
    hist x 5 = 0 ∧
    hist x 6 = 1 + (u 0) + (u 3) ∧
    hist x 7 = (u 4) + (u 5) ∧
    hist x 8 = (u 6) + (u 7) + (u 8) ∧
    hist x 9 = 1 + (u 9) ∧
    hist y 0 = (u 9) ∧
    hist y 1 = 1 + (u 8) ∧
    hist y 2 = 1 + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = 1 + (u 3) + (u 6) ∧
    hist y 7 = (u 7) ∧
    hist y 8 = (u 8) ∧
    hist y 9 = 1 + (u 0) + (u 9) := by
  have off1 : u 1=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off2 : u 2=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 1 + decimalRow u 0 0 0 0 0 0 0 0 1 1 := inputRow h 0
  have y0 : hist y 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 0 + decimalRow u 0 0 0 0 0 0 0 1 0 0 := inputRow h 1
  have y1 : hist y 1 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 1 1 0 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 1 + decimalRow u 0 1 1 1 1 0 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 0 + decimalRow u 0 1 0 0 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 0 + decimalRow u 0 0 1 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 1 + decimalRow u 1 0 0 1 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 1 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 0 1 1 1 0 := inputRow h 8
  have y8 : hist y 8 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := inputRow h 9
  have y9 : hist y 9 = 1 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off1, off2] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout3778 : Layout := ⟨1,8,1,[true,true,false,false,false,true,false],5⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows3778 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout3778.models x y u) :
    hist x 0 = 0 ∧
    hist x 1 = 1 + (u 8) ∧
    hist x 2 = (u 7) ∧
    hist x 3 = (u 3) + (u 4) + (u 5) + (u 6) ∧
    hist x 4 = 1 + (u 1) + (u 2) ∧
    hist x 5 = 1 + (u 0) + (u 1) ∧
    hist x 6 = (u 2) + (u 3) ∧
    hist x 7 = (u 4) ∧
    hist x 8 = (u 5) ∧
    hist x 9 = 1 + (u 6) + (u 7) + (u 8) ∧
    hist y 0 = 1 ∧
    hist y 1 = (u 1) + (u 8) ∧
    hist y 2 = 1 + (u 2) + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = (u 3) + (u 6) ∧
    hist y 7 = (u 2) + (u 7) ∧
    hist y 8 = 2 + (u 1) + (u 8) ∧
    hist y 9 = (u 0) := by
  have off9 : u 9=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 0
  have y0 : hist y 0 = 1 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 1 + decimalRow u 0 0 0 0 0 0 0 0 1 1 := inputRow h 1
  have y1 : hist y 1 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 0 0 1 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 0 + decimalRow u 0 0 0 1 1 1 1 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 1 + decimalRow u 0 1 1 0 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 1 + decimalRow u 1 1 0 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 0 + decimalRow u 0 0 1 1 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 0 1 0 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 1 0 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 2 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 1 1 1 0 := inputRow h 9
  have y9 : hist y 9 = 0 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off9] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout3782 : Layout := ⟨1,8,1,[true,false,true,false,false,true,false],5⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows3782 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout3782.models x y u) :
    hist x 0 = 0 ∧
    hist x 1 = 1 + (u 8) ∧
    hist x 2 = (u 6) + (u 7) ∧
    hist x 3 = (u 3) + (u 4) + (u 5) ∧
    hist x 4 = 1 + (u 1) + (u 2) ∧
    hist x 5 = 1 + (u 0) + (u 1) ∧
    hist x 6 = (u 2) + (u 3) ∧
    hist x 7 = (u 4) ∧
    hist x 8 = (u 5) + (u 6) ∧
    hist x 9 = 1 + (u 7) + (u 8) ∧
    hist y 0 = 1 ∧
    hist y 1 = (u 1) + (u 8) ∧
    hist y 2 = 1 + (u 2) + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = (u 3) + (u 6) ∧
    hist y 7 = (u 2) + (u 7) ∧
    hist y 8 = 2 + (u 1) + (u 8) ∧
    hist y 9 = (u 0) := by
  have off9 : u 9=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 0
  have y0 : hist y 0 = 1 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 1 + decimalRow u 0 0 0 0 0 0 0 0 1 1 := inputRow h 1
  have y1 : hist y 1 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 0 1 1 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 0 + decimalRow u 0 0 0 1 1 1 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 1 + decimalRow u 0 1 1 0 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 1 + decimalRow u 1 1 0 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 0 + decimalRow u 0 0 1 1 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 0 1 0 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 1 1 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 2 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 0 1 1 0 := inputRow h 9
  have y9 : hist y 9 = 0 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off9] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout3790 : Layout := ⟨1,8,1,[true,false,false,true,false,true,false],5⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows3790 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout3790.models x y u) :
    hist x 0 = 0 ∧
    hist x 1 = 1 + (u 8) ∧
    hist x 2 = (u 5) + (u 6) + (u 7) ∧
    hist x 3 = (u 3) + (u 4) ∧
    hist x 4 = 1 + (u 1) + (u 2) ∧
    hist x 5 = 1 + (u 0) + (u 1) ∧
    hist x 6 = (u 2) + (u 3) ∧
    hist x 7 = (u 4) + (u 5) ∧
    hist x 8 = (u 6) ∧
    hist x 9 = 1 + (u 7) + (u 8) ∧
    hist y 0 = 1 ∧
    hist y 1 = (u 1) + (u 8) ∧
    hist y 2 = 1 + (u 2) + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = (u 3) + (u 6) ∧
    hist y 7 = (u 2) + (u 7) ∧
    hist y 8 = 2 + (u 1) + (u 8) ∧
    hist y 9 = (u 0) := by
  have off9 : u 9=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 0
  have y0 : hist y 0 = 1 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 1 + decimalRow u 0 0 0 0 0 0 0 0 1 1 := inputRow h 1
  have y1 : hist y 1 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 1 1 1 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 0 + decimalRow u 0 0 0 1 1 0 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 1 + decimalRow u 0 1 1 0 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 1 + decimalRow u 1 1 0 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 0 + decimalRow u 0 0 1 1 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 0 1 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 2 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 0 1 1 0 := inputRow h 9
  have y9 : hist y 9 = 0 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off9] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout3806 : Layout := ⟨1,8,1,[true,false,false,false,true,true,false],5⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows3806 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout3806.models x y u) :
    hist x 0 = 0 ∧
    hist x 1 = 1 + (u 8) ∧
    hist x 2 = (u 4) + (u 5) + (u 6) + (u 7) ∧
    hist x 3 = (u 3) ∧
    hist x 4 = 1 + (u 1) + (u 2) ∧
    hist x 5 = 1 + (u 0) + (u 1) ∧
    hist x 6 = (u 2) + (u 3) + (u 4) ∧
    hist x 7 = (u 5) ∧
    hist x 8 = (u 6) ∧
    hist x 9 = 1 + (u 7) + (u 8) ∧
    hist y 0 = 1 ∧
    hist y 1 = (u 1) + (u 8) ∧
    hist y 2 = 1 + (u 2) + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = (u 3) + (u 6) ∧
    hist y 7 = (u 2) + (u 7) ∧
    hist y 8 = 2 + (u 1) + (u 8) ∧
    hist y 9 = (u 0) := by
  have off9 : u 9=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 0
  have y0 : hist y 0 = 1 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 1 + decimalRow u 0 0 0 0 0 0 0 0 1 1 := inputRow h 1
  have y1 : hist y 1 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 1 1 1 1 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 0 + decimalRow u 0 0 0 1 0 0 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 1 + decimalRow u 0 1 1 0 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 1 + decimalRow u 1 1 0 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 0 + decimalRow u 0 0 1 1 1 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 0 0 1 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 0 1 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 2 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 0 1 1 0 := inputRow h 9
  have y9 : hist y 9 = 0 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off9] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout4027 : Layout := ⟨1,8,2,[true,false,true,false,true,false],5⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows4027 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout4027.models x y u) :
    hist x 0 = 0 ∧
    hist x 1 = 1 + (u 8) ∧
    hist x 2 = (u 6) + (u 7) ∧
    hist x 3 = (u 4) + (u 5) ∧
    hist x 4 = 1 + (u 2) + (u 3) ∧
    hist x 5 = (u 0) ∧
    hist x 6 = 1 + (u 2) ∧
    hist x 7 = (u 3) + (u 4) ∧
    hist x 8 = (u 5) + (u 6) ∧
    hist x 9 = 1 + (u 7) + (u 8) ∧
    hist y 0 = 0 ∧
    hist y 1 = 1 + (u 8) ∧
    hist y 2 = 1 + (u 2) + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = (u 3) + (u 6) ∧
    hist y 7 = 1 + (u 2) + (u 7) ∧
    hist y 8 = 1 + (u 8) ∧
    hist y 9 = (u 0) := by
  have off1 : u 1=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off9 : u 9=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 0
  have y0 : hist y 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 1 + decimalRow u 0 0 0 0 0 0 0 0 1 1 := inputRow h 1
  have y1 : hist y 1 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 0 1 1 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 1 + decimalRow u 0 1 1 1 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 0 + decimalRow u 1 1 0 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 1 + decimalRow u 0 0 1 0 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 1 1 0 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 1 1 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 0 1 1 0 := inputRow h 9
  have y9 : hist y 9 = 0 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off1, off9] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout4039 : Layout := ⟨1,8,2,[true,false,false,true,true,false],5⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows4039 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout4039.models x y u) :
    hist x 0 = 0 ∧
    hist x 1 = 1 + (u 8) ∧
    hist x 2 = (u 5) + (u 6) + (u 7) ∧
    hist x 3 = (u 4) ∧
    hist x 4 = 1 + (u 2) + (u 3) ∧
    hist x 5 = (u 0) ∧
    hist x 6 = 1 + (u 2) ∧
    hist x 7 = (u 3) + (u 4) + (u 5) ∧
    hist x 8 = (u 6) ∧
    hist x 9 = 1 + (u 7) + (u 8) ∧
    hist y 0 = 0 ∧
    hist y 1 = 1 + (u 8) ∧
    hist y 2 = 1 + (u 2) + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = (u 3) + (u 6) ∧
    hist y 7 = 1 + (u 2) + (u 7) ∧
    hist y 8 = 1 + (u 8) ∧
    hist y 9 = (u 0) := by
  have off1 : u 1=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off9 : u 9=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 0
  have y0 : hist y 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 1 + decimalRow u 0 0 0 0 0 0 0 0 1 1 := inputRow h 1
  have y1 : hist y 1 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 1 1 1 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 0 + decimalRow u 0 0 0 0 1 0 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 1 + decimalRow u 0 1 1 1 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 0 + decimalRow u 1 1 0 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 1 + decimalRow u 0 0 1 0 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 1 1 1 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 0 1 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 0 1 1 0 := inputRow h 9
  have y9 : hist y 9 = 0 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off1, off9] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout4075 : Layout := ⟨1,8,2,[true,false,true,false,false,true],5⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows4075 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout4075.models x y u) :
    hist x 0 = 0 ∧
    hist x 1 = 1 + (u 8) ∧
    hist x 2 = (u 6) + (u 7) ∧
    hist x 3 = (u 3) + (u 4) + (u 5) ∧
    hist x 4 = 1 + (u 2) ∧
    hist x 5 = (u 0) ∧
    hist x 6 = 1 + (u 2) + (u 3) ∧
    hist x 7 = (u 4) ∧
    hist x 8 = (u 5) + (u 6) ∧
    hist x 9 = 1 + (u 7) + (u 8) ∧
    hist y 0 = 0 ∧
    hist y 1 = 1 + (u 8) ∧
    hist y 2 = 1 + (u 2) + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = (u 3) + (u 6) ∧
    hist y 7 = 1 + (u 2) + (u 7) ∧
    hist y 8 = 1 + (u 8) ∧
    hist y 9 = (u 0) := by
  have off1 : u 1=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off9 : u 9=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 0
  have y0 : hist y 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 1 + decimalRow u 0 0 0 0 0 0 0 0 1 1 := inputRow h 1
  have y1 : hist y 1 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 0 1 1 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 0 + decimalRow u 0 0 0 1 1 1 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 1 + decimalRow u 0 1 1 0 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 0 + decimalRow u 1 1 0 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 1 + decimalRow u 0 0 1 1 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 0 1 0 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 1 1 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 0 1 1 0 := inputRow h 9
  have y9 : hist y 9 = 0 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off1, off9] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout4087 : Layout := ⟨1,8,2,[true,false,false,true,false,true],5⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows4087 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout4087.models x y u) :
    hist x 0 = 0 ∧
    hist x 1 = 1 + (u 8) ∧
    hist x 2 = (u 5) + (u 6) + (u 7) ∧
    hist x 3 = (u 3) + (u 4) ∧
    hist x 4 = 1 + (u 2) ∧
    hist x 5 = (u 0) ∧
    hist x 6 = 1 + (u 2) + (u 3) ∧
    hist x 7 = (u 4) + (u 5) ∧
    hist x 8 = (u 6) ∧
    hist x 9 = 1 + (u 7) + (u 8) ∧
    hist y 0 = 0 ∧
    hist y 1 = 1 + (u 8) ∧
    hist y 2 = 1 + (u 2) + (u 7) ∧
    hist y 3 = (u 3) + (u 6) ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = (u 4) + (u 5) ∧
    hist y 6 = (u 3) + (u 6) ∧
    hist y 7 = 1 + (u 2) + (u 7) ∧
    hist y 8 = 1 + (u 8) ∧
    hist y 9 = (u 0) := by
  have off1 : u 1=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off9 : u 9=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 0
  have y0 : hist y 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 1 + decimalRow u 0 0 0 0 0 0 0 0 1 1 := inputRow h 1
  have y1 : hist y 1 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 1 1 1 0 0 := inputRow h 2
  have y2 : hist y 2 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 0 + decimalRow u 0 0 0 1 1 0 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 1 + decimalRow u 0 1 1 0 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 0 + decimalRow u 1 1 0 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 1 + decimalRow u 0 0 1 1 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 1 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 0 1 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 1 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 0 1 1 0 := inputRow h 9
  have y9 : hist y 9 = 0 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off1, off9] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout5511 : Layout := ⟨3,6,6,[],5⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows5511 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout5511.models x y u) :
    hist x 0 = 0 ∧
    hist x 1 = 0 ∧
    hist x 2 = 0 ∧
    hist x 3 = 1 + (u 6) ∧
    hist x 4 = 0 ∧
    hist x 5 = (u 0) ∧
    hist x 6 = 0 ∧
    hist x 7 = 0 ∧
    hist x 8 = 0 ∧
    hist x 9 = 1 + (u 6) ∧
    hist y 0 = 0 ∧
    hist y 1 = 0 ∧
    hist y 2 = 0 ∧
    hist y 3 = (u 6) ∧
    hist y 4 = 1 ∧
    hist y 5 = 1 ∧
    hist y 6 = (u 6) ∧
    hist y 7 = 0 ∧
    hist y 8 = 0 ∧
    hist y 9 = (u 0) := by
  have off1 : u 1=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off2 : u 2=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off3 : u 3=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off4 : u 4=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off5 : u 5=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off7 : u 7=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off8 : u 8=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off9 : u 9=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 0
  have y0 : hist y 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 1
  have y1 : hist y 1 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 2
  have y2 : hist y 2 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 1 + decimalRow u 0 1 1 1 1 1 1 1 1 1 := inputRow h 3
  have y3 : hist y 3 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 0 + decimalRow u 0 1 0 0 0 0 0 0 0 0 := inputRow h 4
  have y4 : hist y 4 = 1 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 0 + decimalRow u 1 0 1 0 0 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 1 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 0 + decimalRow u 0 0 0 1 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 0 0 1 0 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 0 0 1 0 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 1 + decimalRow u 0 0 0 0 0 0 1 0 0 0 := inputRow h 9
  have y9 : hist y 9 = 0 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off1, off2, off3, off4, off5, off7, off8, off9] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

def layout5665 : Layout := ⟨4,5,4,[true],9⟩
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem rows5665 {x y : ℕ} {u : KaprekarColumns.Counts} (h : layout5665.models x y u) :
    hist x 0 = 0 ∧
    hist x 1 = 0 ∧
    hist x 2 = 0 ∧
    hist x 3 = 0 ∧
    hist x 4 = 1 + (u 5) ∧
    hist x 5 = 1 + (u 4) ∧
    hist x 6 = 0 ∧
    hist x 7 = 0 ∧
    hist x 8 = 0 ∧
    hist x 9 = 2 + (u 0) + (u 4) + (u 5) ∧
    hist y 0 = 0 ∧
    hist y 1 = 0 ∧
    hist y 2 = 0 ∧
    hist y 3 = 1 ∧
    hist y 4 = (u 4) + (u 5) ∧
    hist y 5 = 3 + (u 4) + (u 5) ∧
    hist y 6 = 0 ∧
    hist y 7 = 0 ∧
    hist y 8 = 0 ∧
    hist y 9 = (u 0) := by
  have off1 : u 1=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off2 : u 2=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off3 : u 3=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off6 : u 6=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off7 : u 7=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off8 : u 8=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have off9 : u 9=0 := zero_if_disabled h (by unfold Layout.enabled; decide +kernel)
  have x0 : hist x 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 0
  have y0 : hist y 0 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 1 := outputRow h 0
  have x1 : hist x 1 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 1
  have y1 : hist y 1 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 1
  have x2 : hist x 2 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 2
  have y2 : hist y 2 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 2
  have x3 : hist x 3 = 0 + decimalRow u 0 0 0 0 0 0 0 0 0 0 := inputRow h 3
  have y3 : hist y 3 = 1 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 3
  have x4 : hist x 4 = 1 + decimalRow u 0 0 0 0 0 1 1 1 1 1 := inputRow h 4
  have y4 : hist y 4 = 0 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 4
  have x5 : hist x 5 = 1 + decimalRow u 0 1 1 1 1 0 0 0 0 0 := inputRow h 5
  have y5 : hist y 5 = 3 + decimalRow u 0 0 0 0 1 1 0 0 0 0 := outputRow h 5
  have x6 : hist x 6 = 0 + decimalRow u 0 1 0 0 0 0 0 0 0 0 := inputRow h 6
  have y6 : hist y 6 = 0 + decimalRow u 0 0 0 1 0 0 1 0 0 0 := outputRow h 6
  have x7 : hist x 7 = 0 + decimalRow u 0 0 1 0 0 0 0 0 0 0 := inputRow h 7
  have y7 : hist y 7 = 0 + decimalRow u 0 0 1 0 0 0 0 1 0 0 := outputRow h 7
  have x8 : hist x 8 = 0 + decimalRow u 0 0 0 1 0 0 0 0 0 0 := inputRow h 8
  have y8 : hist y 8 = 0 + decimalRow u 0 1 0 0 0 0 0 0 1 0 := outputRow h 8
  have x9 : hist x 9 = 2 + decimalRow u 1 0 0 0 1 1 0 0 0 0 := inputRow h 9
  have y9 : hist y 9 = 0 + decimalRow u 1 0 0 0 0 0 0 0 0 1 := outputRow h 9
  simp only [decimalRow, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero ,off1, off2, off3, off6, off7, off8, off9] at x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9
  refine ⟨by simpa only [Nat.add_assoc] using x0, by simpa only [Nat.add_assoc] using x1, by simpa only [Nat.add_assoc] using x2, by simpa only [Nat.add_assoc] using x3, by simpa only [Nat.add_assoc] using x4, by simpa only [Nat.add_assoc] using x5, by simpa only [Nat.add_assoc] using x6, by simpa only [Nat.add_assoc] using x7, by simpa only [Nat.add_assoc] using x8, by simpa only [Nat.add_assoc] using x9, by simpa only [Nat.add_assoc] using y0, by simpa only [Nat.add_assoc] using y1, by simpa only [Nat.add_assoc] using y2, by simpa only [Nat.add_assoc] using y3, by simpa only [Nat.add_assoc] using y4, by simpa only [Nat.add_assoc] using y5, by simpa only [Nat.add_assoc] using y6, by simpa only [Nat.add_assoc] using y7, by simpa only [Nat.add_assoc] using y8, by simpa only [Nat.add_assoc] using y9⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2445_3778 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2445.models x y u) (hb : layout3778.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2445 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3778 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2445_3782 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2445.models x y u) (hb : layout3782.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2445 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3782 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2445_3790 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2445.models x y u) (hb : layout3790.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2445 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3790 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2445_3806 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2445.models x y u) (hb : layout3806.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2445 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3806 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2453_3778 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2453.models x y u) (hb : layout3778.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2453 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3778 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2453_3782 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2453.models x y u) (hb : layout3782.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2453 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3782 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2453_3790 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2453.models x y u) (hb : layout3790.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2453 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3790 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2453_3806 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2453.models x y u) (hb : layout3806.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2453 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3806 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2457_3778 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2457.models x y u) (hb : layout3778.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2457 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3778 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2457_3782 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2457.models x y u) (hb : layout3782.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2457 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3782 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2457_3790 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2457.models x y u) (hb : layout3790.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2457 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3790 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_2457_3806 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout2457.models x y u) (hb : layout3806.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : OddFamily (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows2457 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows3806 hb
    unfold OddFamily
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inl result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_4027_4039 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout4027.models x y u) (hb : layout4039.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : Third (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows4027 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows4039 hb
    unfold Third
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inr result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_4039_4039 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout4039.models x y u) (hb : layout4039.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : Third (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows4039 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows4039 hb
    unfold Third
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inr result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_4039_4075 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout4039.models x y u) (hb : layout4075.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : Third (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows4039 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows4075 hb
    unfold Third
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inr result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_4039_4087 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout4039.models x y u) (hb : layout4087.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : Third (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows4039 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows4087 hb
    unfold Third
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inr (Or.inr result)
  exact Or.inr (Or.inl hr)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem case_5511_5665 {x y : ℕ} {u v : KaprekarColumns.Counts}
    (ha : layout5511.models x y u) (hb : layout5665.models y x v)
    (hxy : kap x=y) (hyx : kap y=x) (hp : x≠y) : listed x y := by
  apply classified hxy hyx hp
  have result : Five (hist x) := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := rows5511 ha
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := rows5665 hb
    unfold Five
    repeat' constructor <;> omega
  have hr : recognized (hist x) := Or.inl result
  exact Or.inr (Or.inl hr)

end KaprekarCompleteCases

namespace KaprekarCompleteCases
open KaprekarColumns KaprekarRuns OMA.S_oeis_a164734


set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
private theorem family_lookups : catalogue[2445]?=some layout2445 ∧ catalogue[2453]?=some layout2453 ∧ catalogue[2457]?=some layout2457 ∧ catalogue[3778]?=some layout3778 ∧ catalogue[3782]?=some layout3782 ∧ catalogue[3790]?=some layout3790 ∧ catalogue[3806]?=some layout3806 ∧ catalogue[4027]?=some layout4027 ∧ catalogue[4039]?=some layout4039 ∧ catalogue[4075]?=some layout4075 ∧ catalogue[4087]?=some layout4087 ∧ catalogue[5511]?=some layout5511 ∧ catalogue[5665]?=some layout5665 := by decide +kernel
private theorem lookup2445 : catalogue[2445]?=some layout2445 := family_lookups.1
private theorem lookup2453 : catalogue[2453]?=some layout2453 := family_lookups.2.1
private theorem lookup2457 : catalogue[2457]?=some layout2457 := family_lookups.2.2.1
private theorem lookup3778 : catalogue[3778]?=some layout3778 := family_lookups.2.2.2.1
private theorem lookup3782 : catalogue[3782]?=some layout3782 := family_lookups.2.2.2.2.1
private theorem lookup3790 : catalogue[3790]?=some layout3790 := family_lookups.2.2.2.2.2.1
private theorem lookup3806 : catalogue[3806]?=some layout3806 := family_lookups.2.2.2.2.2.2.1
private theorem lookup4027 : catalogue[4027]?=some layout4027 := family_lookups.2.2.2.2.2.2.2.1
private theorem lookup4039 : catalogue[4039]?=some layout4039 := family_lookups.2.2.2.2.2.2.2.2.1
private theorem lookup4075 : catalogue[4075]?=some layout4075 := family_lookups.2.2.2.2.2.2.2.2.2.1
private theorem lookup4087 : catalogue[4087]?=some layout4087 := family_lookups.2.2.2.2.2.2.2.2.2.2.1
private theorem lookup5511 : catalogue[5511]?=some layout5511 := family_lookups.2.2.2.2.2.2.2.2.2.2.2.1
private theorem lookup5665 : catalogue[5665]?=some layout5665 := family_lookups.2.2.2.2.2.2.2.2.2.2.2.2

def familyIndices : List (ℕ × ℕ) := [(2445,3778), (2445,3782), (2445,3790), (2445,3806), (2453,3778), (2453,3782), (2453,3790), (2453,3806), (2457,3778), (2457,3782), (2457,3790), (2457,3806), (4027,4039), (4039,4039), (4039,4075), (4039,4087), (5511,5665)]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem classified_indices {i j : ℕ} (h : (i,j)∈familyIndices) {a b : Layout}
    (ai : catalogue[i]?=some a) (bj : catalogue[j]?=some b) {x y : ℕ} {u v : Counts}
    (ha : a.models x y u) (hb : b.models y x v) (hxy : kap x=y) (hyx : kap y=x) (hne : x≠y) :
    listed x y := by
  simp only [familyIndices,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [lookup2445,Option.some.injEq] at ai
    rw [lookup3778,Option.some.injEq] at bj
    subst a; subst b
    exact case_2445_3778 ha hb hxy hyx hne
  · rw [lookup2445,Option.some.injEq] at ai
    rw [lookup3782,Option.some.injEq] at bj
    subst a; subst b
    exact case_2445_3782 ha hb hxy hyx hne
  · rw [lookup2445,Option.some.injEq] at ai
    rw [lookup3790,Option.some.injEq] at bj
    subst a; subst b
    exact case_2445_3790 ha hb hxy hyx hne
  · rw [lookup2445,Option.some.injEq] at ai
    rw [lookup3806,Option.some.injEq] at bj
    subst a; subst b
    exact case_2445_3806 ha hb hxy hyx hne
  · rw [lookup2453,Option.some.injEq] at ai
    rw [lookup3778,Option.some.injEq] at bj
    subst a; subst b
    exact case_2453_3778 ha hb hxy hyx hne
  · rw [lookup2453,Option.some.injEq] at ai
    rw [lookup3782,Option.some.injEq] at bj
    subst a; subst b
    exact case_2453_3782 ha hb hxy hyx hne
  · rw [lookup2453,Option.some.injEq] at ai
    rw [lookup3790,Option.some.injEq] at bj
    subst a; subst b
    exact case_2453_3790 ha hb hxy hyx hne
  · rw [lookup2453,Option.some.injEq] at ai
    rw [lookup3806,Option.some.injEq] at bj
    subst a; subst b
    exact case_2453_3806 ha hb hxy hyx hne
  · rw [lookup2457,Option.some.injEq] at ai
    rw [lookup3778,Option.some.injEq] at bj
    subst a; subst b
    exact case_2457_3778 ha hb hxy hyx hne
  · rw [lookup2457,Option.some.injEq] at ai
    rw [lookup3782,Option.some.injEq] at bj
    subst a; subst b
    exact case_2457_3782 ha hb hxy hyx hne
  · rw [lookup2457,Option.some.injEq] at ai
    rw [lookup3790,Option.some.injEq] at bj
    subst a; subst b
    exact case_2457_3790 ha hb hxy hyx hne
  · rw [lookup2457,Option.some.injEq] at ai
    rw [lookup3806,Option.some.injEq] at bj
    subst a; subst b
    exact case_2457_3806 ha hb hxy hyx hne
  · rw [lookup4027,Option.some.injEq] at ai
    rw [lookup4039,Option.some.injEq] at bj
    subst a; subst b
    exact case_4027_4039 ha hb hxy hyx hne
  · rw [lookup4039,Option.some.injEq] at ai
    rw [lookup4039,Option.some.injEq] at bj
    subst a; subst b
    exact case_4039_4039 ha hb hxy hyx hne
  · rw [lookup4039,Option.some.injEq] at ai
    rw [lookup4075,Option.some.injEq] at bj
    subst a; subst b
    exact case_4039_4075 ha hb hxy hyx hne
  · rw [lookup4039,Option.some.injEq] at ai
    rw [lookup4087,Option.some.injEq] at bj
    subst a; subst b
    exact case_4039_4087 ha hb hxy hyx hne
  · rw [lookup5511,Option.some.injEq] at ai
    rw [lookup5665,Option.some.injEq] at bj
    subst a; subst b
    exact case_5511_5665 ha hb hxy hyx hne

end KaprekarCompleteCases

namespace KaprekarCount
open OMA.S_oeis_a164734 KaprekarRuns

/-- One label for each unordered cycle in the three reported families. -/
abbrev Code := Unit ⊕ (ℕ ⊕ (ℕ × ℕ × ℕ))

def pair : Code → ℕ × ℕ
  | .inl _ => (53955,59994)
  | .inr (.inl j) => (value (wordA j),value (wordB j))
  | .inr (.inr (i,e,r)) => (value (imageWord e (r+i+1) r),value (imageWord e r (r+i+1)))

def size : Code → ℕ
  | .inl _ => 5
  | .inr (.inl j) => 13+2*j
  | .inr (.inr (i,e,r)) => 16+7*i+9*e+14*r

def small (p : Code) := min (pair p).1 (pair p).2
def large (p : Code) := max (pair p).1 (pair p).2

theorem arrows (p : Code) :
    kap (pair p).1 = (pair p).2 ∧ kap (pair p).2 = (pair p).1 ∧ (pair p).1 ≠ (pair p).2 := by
  rcases p with ⟨⟩ | j | ⟨i,e,r⟩
  · change kap 53955=59994 ∧ kap 59994=53955 ∧ (53955 : ℕ)≠59994
    decide +kernel
  · exact odd_cycle j
  · obtain ⟨h₁,h₂,h₃⟩ := shared_cycle e (r+i+1) r
    exact ⟨h₁,h₂,fun h => by have he := h₃.mp h; omega⟩

theorem lengths (p : Code) :
    (Nat.digits 10 (pair p).1).length = size p ∧ (Nat.digits 10 (pair p).2).length = size p := by
  rcases p with ⟨⟩ | j | ⟨i,e,r⟩
  · change (Nat.digits 10 53955).length=5 ∧ (Nat.digits 10 59994).length=5
    decide +kernel
  · exact odd_length j
  · refine ⟨third_length e i r, ?_⟩
    change (Nat.digits 10 (value (imageWord e r (r+i+1)))).length = 16+7*i+9*e+14*r
    rw [image_length]
    omega

theorem order_pair (p : Code) :
    (small p = (pair p).1 ∧ large p = (pair p).2) ∨
      (small p = (pair p).2 ∧ large p = (pair p).1) := by
  rcases Nat.le_total (pair p).1 (pair p).2 with h | h
  · exact Or.inl ⟨min_eq_left h,max_eq_right h⟩
  · exact Or.inr ⟨min_eq_right h,max_eq_left h⟩

theorem ordered_arrows (p : Code) :
    kap (small p) = large p ∧ kap (large p) = small p ∧ small p < large p := by
  obtain ⟨h₁,h₂,hn⟩ := arrows p
  rcases order_pair p with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb]
  · exact ⟨h₁,h₂,lt_of_le_of_ne (by rw [← ha]; exact min_le_right ..) hn⟩
  · exact ⟨h₂,h₁,lt_of_le_of_ne (by rw [← ha]; exact min_le_left ..) hn.symm⟩

theorem ordered_lengths (p : Code) :
    (Nat.digits 10 (small p)).length = size p ∧ (Nat.digits 10 (large p)).length = size p := by
  obtain ⟨h₁,h₂⟩ := lengths p
  rcases order_pair p with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb]
  · exact ⟨h₁,h₂⟩
  · exact ⟨h₂,h₁⟩

theorem pair_eq_of_small_eq {p q : Code} (h : small p = small q) :
    unordered (pair p).1 (pair p).2 (pair q).1 (pair q).2 := by
  have hm : large p = large q := by rw [← (ordered_arrows p).1, h, (ordered_arrows q).1]
  rcases order_pair p with ⟨pa,pb⟩ | ⟨pa,pb⟩ <;>
    rcases order_pair q with ⟨qa,qb⟩ | ⟨qa,qb⟩ <;>
    rw [pa,qa] at h <;> rw [pb,qb] at hm <;> first
    | exact Or.inl ⟨h,hm⟩
    | exact Or.inl ⟨hm,h⟩
    | exact Or.inr ⟨h,hm⟩
    | exact Or.inr ⟨hm,h⟩

theorem small_injective : Function.Injective small := by
  intro p q h
  have hs : size p = size q := by rw [← (ordered_lengths p).1,h,(ordered_lengths q).1]
  have hp := pair_eq_of_small_eq h
  rcases p with ⟨⟩ | j | ⟨i,e,r⟩ <;> rcases q with ⟨⟩ | j' | ⟨i',e',r'⟩ <;> simp only [size] at hs
  · rfl
  · omega
  · omega
  · omega
  · congr 2; omega
  · rcases hp with ⟨_,h₂⟩ | ⟨_,h₂⟩ <;> exact ((distinct_families _ _ _ _) h₂).elim
  · omega
  · rcases hp with ⟨_,h₂⟩ | ⟨h₂,_⟩ <;> exact ((distinct_families _ _ _ _) h₂.symm).elim
  · have first : (pair (.inr (.inr (i,e,r)))).1 = (pair (.inr (.inr (i',e',r')))).1 ∨
          (pair (.inr (.inr (i,e,r)))).1 = (pair (.inr (.inr (i',e',r')))).2 := hp.imp And.left And.left
    obtain ⟨rfl,rfl,rfl⟩ := unordered_third_injective first
    rfl

def fullCoverage := ∀ x, kap (kap x) = x → x ≠ kap x → listed x (kap x)

theorem code_of_listed {x : ℕ} (hx : x < kap x) (h : listed x (kap x)) :
    ∃ p, small p = x := by
  have choose (p : Code) (hp : unordered x (kap x) (pair p).1 (pair p).2) : ∃ p, small p = x := by
    refine ⟨p,?_⟩
    rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> unfold small <;> rw [← ha,← hb]
    · exact min_eq_left hx.le
    · exact min_eq_right hx.le
  rcases h with h | ⟨j,h⟩ | ⟨e,i,r,h⟩
  · exact choose (.inl ()) h
  · exact choose (.inr (.inl j)) h
  · exact choose (.inr (.inr (i,e,r))) h

def candidates (n : ℕ) : Finset Code :=
  ({()} : Finset Unit).disjSum ((Finset.range (n+1)).disjSum
    ((Finset.range (n+1)) ×ˢ ((Finset.range (n+1)) ×ˢ (Finset.range (n+1)))))

theorem candidate_of_size {p : Code} {n : ℕ} (h : size p=n) : p∈candidates n := by
  rcases p with ⟨⟩ | j | ⟨i,e,r⟩ <;> simp [candidates,size] at * <;> omega

theorem digits_interval (n x : ℕ) :
    x∈Finset.Ico (10^(n-1)) (10^n) ↔ (Nat.digits 10 x).length=n ∧ 0<n := by
  rw [Finset.mem_Ico, ← Nat.digits_length_le_iff (by decide : 1<10),
      ← Nat.lt_digits_length_iff (by decide : 1<10)]
  omega

theorem positive_size (p : Code) : 0 < size p := by
  rcases p with ⟨⟩ | j | ⟨i,e,r⟩ <;> dsimp [size] <;> omega

theorem known_subset (n : ℕ) :
    ((candidates n).filter fun p => size p=n).image small ⊆
      (Finset.Ico (10^(n-1)) (10^n)).filter
        (fun x => kap x∈Finset.Ico (10^(n-1)) (10^n) ∧ x<kap x ∧ kap (kap x)=x) := by
  intro x hx
  simp only [Finset.mem_image,Finset.mem_filter] at hx
  obtain ⟨p,⟨_,rfl⟩,rfl⟩ := hx
  obtain ⟨ha,hb,hl⟩ := ordered_arrows p
  obtain ⟨la,lb⟩ := ordered_lengths p
  simp only [Finset.mem_filter,digits_interval,ha]
  exact ⟨⟨la,positive_size p⟩,⟨lb,positive_size p⟩,hl,hb⟩

theorem family_count_le (n : ℕ) :
    ((candidates n).filter fun p => size p=n).card ≤ a n := by
  rw [← Finset.card_image_of_injective _ small_injective]
  exact Finset.card_le_card (known_subset n)

theorem count_of_coverage (cover : fullCoverage) (n : ℕ) :
    a n = ((candidates n).filter fun p => size p=n).card := by
  unfold a
  rw [← Finset.card_image_of_injective _ small_injective]
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_image,digits_interval]
  constructor
  · rintro ⟨⟨hx,_⟩,_,hl,hc⟩
    obtain ⟨p,rfl⟩ := code_of_listed hl (cover x hc hl.ne)
    have h : size p=n := (ordered_lengths p).1.symm.trans hx
    exact ⟨p,⟨candidate_of_size h,h⟩,rfl⟩
  · rintro ⟨p,⟨_,rfl⟩,rfl⟩
    obtain ⟨ha,hb,hl⟩ := ordered_arrows p
    obtain ⟨la,lb⟩ := ordered_lengths p
    rw [ha]
    exact ⟨⟨la,positive_size p⟩,⟨lb,positive_size p⟩,hl,hb⟩

end KaprekarCount

/-! Transfer of Yukihiro Kimura’s three-family generating function to
Chai Wah Wu’s formula and recurrence. The registered definitions and exact
target are due to Sudharsan Rajendiran. -/

namespace KaprekarFamilies

open PowerSeries OMA.S_oeis_a164734

def FamilyIdentity : Prop :=
  (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - X ^ 2) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) =
      X ^ 5 * ((1 - X ^ 2) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) +
        X ^ 13 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) + X ^ 16 * (1 - X ^ 2)

def WuIdentity : Prop :=
  (PowerSeries.mk fun n => (a n : ℚ)) *
        (X ^ 30 - X ^ 23 - X ^ 21 - X ^ 16 + X ^ 14 + X ^ 9 + X ^ 7 - 1) =
      X * (-X ^ 40 - X ^ 38 - X ^ 36 + X ^ 33 - X ^ 32 + 2 * X ^ 31 - X ^ 30 + 2 * X ^ 29 - X ^ 28 +
        X ^ 27 + X ^ 25 - X ^ 24 + 2 * X ^ 23 - X ^ 22 + 2 * X ^ 21 - 2 * X ^ 20 + X ^ 19 - X ^ 16 -
        X ^ 15 - X ^ 14 + X ^ 13 - X ^ 12 + X ^ 11 - X ^ 4)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem wu_of_family (h : FamilyIdentity) : WuIdentity := by
  unfold FamilyIdentity at h
  unfold WuIdentity
  have hne : (1 - X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro he
    have hz := congrArg (constantCoeff (R := ℚ)) he
    norm_num at hz
  apply mul_right_cancel₀ hne
  linear_combination -h

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem recurrence_of_wu (h : WuIdentity) :
  ∀ n : ℕ, 41 < n →
      (a n : ℤ) = a (n - 7) + a (n - 9) + a (n - 14) - a (n - 16) - a (n - 21) - a (n - 23) +
        a (n - 30) := by
  intro n hn
  unfold WuIdentity at h
  have shifted : (X : ℚ⟦X⟧) * (-X ^ 40 - X ^ 38 - X ^ 36 + X ^ 33 - X ^ 32 + 2 * X ^ 31 - X ^ 30 + 2 * X ^ 29 - X ^ 28 +
        X ^ 27 + X ^ 25 - X ^ 24 + 2 * X ^ 23 - X ^ 22 + 2 * X ^ 21 - 2 * X ^ 20 + X ^ 19 - X ^ 16 -
        X ^ 15 - X ^ 14 + X ^ 13 - X ^ 12 + X ^ 11 - X ^ 4) =
      -X ^ 41 - X ^ 39 - X ^ 37 + X ^ 34 - X ^ 33 + 2 * X ^ 32 - X ^ 31 + 2 * X ^ 30 - X ^ 29 +
        X ^ 28 + X ^ 26 - X ^ 25 + 2 * X ^ 24 - X ^ 23 + 2 * X ^ 22 - 2 * X ^ 21 + X ^ 20 - X ^ 17 -
        X ^ 16 - X ^ 15 + X ^ 14 - X ^ 13 + X ^ 12 - X ^ 5 := by ring
  rw [shifted] at h
  have hc := congrArg (coeff (R := ℚ) n) h
  simp (disch := omega) [mul_add, mul_sub, two_mul, coeff_mul_X_pow', coeff_X_pow] at hc
  simp [(show 7 ≤ n by omega), (show 9 ≤ n by omega), (show 14 ≤ n by omega),
    (show 16 ≤ n by omega), (show 21 ≤ n by omega), (show 23 ≤ n by omega),
    (show 30 ≤ n by omega), (show n ≠ 41 by omega), (show n ≠ 39 by omega),
    (show n ≠ 37 by omega), (show n ≠ 34 by omega), (show n ≠ 33 by omega),
    (show n ≠ 32 by omega), (show n ≠ 31 by omega), (show n ≠ 30 by omega),
    (show n ≠ 29 by omega), (show n ≠ 28 by omega), (show n ≠ 26 by omega),
    (show n ≠ 25 by omega), (show n ≠ 24 by omega), (show n ≠ 23 by omega),
    (show n ≠ 22 by omega), (show n ≠ 21 by omega), (show n ≠ 20 by omega),
    (show n ≠ 17 by omega), (show n ≠ 16 by omega), (show n ≠ 15 by omega),
    (show n ≠ 14 by omega), (show n ≠ 13 by omega), (show n ≠ 12 by omega),
    (show n ≠ 5 by omega)] at hc
  exact_mod_cast (show (a n : ℚ) = a (n - 7) + a (n - 9) + a (n - 14) -
    a (n - 16) - a (n - 21) - a (n - 23) + a (n - 30) by linarith)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem target_of_family (h : FamilyIdentity) : type_of% @OMA.S_oeis_a164734.main :=
  ⟨recurrence_of_wu (wu_of_family h), wu_of_family h, h⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem five_digit_cycle : kap 53955 = 59994 ∧ kap 59994 = 53955 := by decide +kernel


end KaprekarFamilies

namespace KaprekarFamilies

open OMA.S_oeis_a164734

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem thirteen_digit_cycle : kap 8733209876622 = 9665429654331 ∧ kap 9665429654331 = 8733209876622 := by decide +kernel

/-- The outgoing borrow when subtracting two equal-length sorted digit runs. -/
def borrow (a b : ℕ) (incoming : Bool) : Bool := decide (a < b + incoming.toNat)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem borrow_stable (a b : ℕ) (incoming : Bool) :
    borrow a b (borrow a b incoming) = borrow a b incoming := by
  rcases lt_trichotomy a b with h | h | h
  · have tr (v : Bool) : borrow a b v = true := by
      apply decide_eq_true
      omega
    rw [tr, tr]
  · subst b
    cases incoming <;> simp [borrow]
  · have fl (v : Bool) : borrow a b v = false := by
      apply decide_eq_false
      cases v <;> simp <;> omega
    rw [fl, fl]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
/-- A nonempty block of a fixed digit pair has the same final borrow as
its first position. -/
theorem borrow_over_run (a b k : ℕ) (incoming : Bool) :
    (borrow a b)^[k+1] incoming = borrow a b incoming := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, borrow_stable]


end KaprekarFamilies

namespace KaprekarFamilies

open PowerSeries OMA.S_oeis_a164734

/-- The series for an arbitrary number of parts, each of size d. -/
def ray (d : ℕ) : ℚ⟦X⟧ := mk fun n => if d ∣ n then 1 else 0

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem ray_mul (d : ℕ) (hd : 0 < d) : ray d * (1-X^d) = 1 := by
  ext n
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', ray, coeff_mk, coeff_one]
  by_cases hn : n = 0
  · subst n
    simp [show ¬ d ≤ 0 by omega]
  by_cases hle : d ≤ n
  · have eq : d ∣ n-d ↔ d ∣ n := by
      constructor
      · intro h
        simpa [Nat.sub_add_cancel hle] using dvd_add h (dvd_refl d)
      · intro h
        exact Nat.dvd_sub h (dvd_refl d)
    simp [hle, eq, hn]
  · have hnd : ¬ d ∣ n := fun h => hle (Nat.le_of_dvd (by omega) h)
    simp [hle, hnd, hn]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
/-- It suffices to count the three families by their independent length
increments. No inversion of a formal series is required. -/
theorem target_of_counting_series
    (h : (mk fun n => (a n : ℚ)) =
        X^5 + X^13 * ray 2 + X^16 * ray 7 * ray 9 * ray 14) :
    type_of% @OMA.S_oeis_a164734.main := by
  apply target_of_family
  unfold FamilyIdentity
  rw [h]
  let d : ℚ⟦X⟧ := (1-X^2)*(1-X^7)*(1-X^9)*(1-X^14)
  let t : ℚ⟦X⟧ := (1-X^7)*(1-X^9)*(1-X^14)
  calc
    _ = X^5*d + X^13*(ray 2*(1-X^2))*t +
        X^16*(1-X^2)*(ray 7*(1-X^7))*(ray 9*(1-X^9))*(ray 14*(1-X^14)) := by
      dsimp [d,t]
      ring
    _ = _ := by rw [ray_mul 2 (by decide), ray_mul 7 (by decide), ray_mul 9 (by decide),
                      ray_mul 14 (by decide)]
                simp [d,t]


end KaprekarFamilies

namespace KaprekarCount
open OMA.S_oeis_a164734 KaprekarFamilies PowerSeries
open scoped PowerSeries

/-- Equality of the coefficients needed to extract a specified degree. -/
def agree (n : ℕ) (f g : ℚ⟦X⟧) := ∀ k ≤ n, coeff k f = coeff k g

theorem agree_add {n} {f g u v : ℚ⟦X⟧} (hf : agree n f g) (hu : agree n u v) :
    agree n (f+u) (g+v) := by
  intro k hk
  simp only [map_add,hf k hk,hu k hk]

theorem agree_mul {n} {f g u v : ℚ⟦X⟧} (hf : agree n f g) (hu : agree n u v) :
    agree n (f*u) (g*v) := by
  intro k hk
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h : p.1+p.2=k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf _ (by omega), hu _ (by omega)]

noncomputable def partialRay (n d : ℕ) : ℚ⟦X⟧ := ∑ j ∈ Finset.range (n+1), X^(d*j)

theorem agree_ray (n d : ℕ) (hd : 0<d) : agree n (ray d) (partialRay n d) := by
  intro k hk
  simp only [ray,partialRay,coeff_mk,map_sum,coeff_X_pow]
  by_cases h : d ∣ k
  · rcases h with ⟨j,rfl⟩
    have hj : j≤n := (Nat.le_mul_of_pos_left j hd).trans hk
    rw [if_pos (dvd_mul_right d j),Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      exact if_neg (fun eq => hb (Nat.eq_of_mul_eq_mul_left hd eq.symm))
    · simp [Finset.mem_range,show j<n+1 by omega]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (fun he => h ⟨j,he⟩)

theorem polynomial_of_codes (n : ℕ) :
    (∑ p ∈ candidates n, (X : ℚ⟦X⟧)^(size p)) =
      X^5 + X^13 * partialRay n 2 + X^16 * partialRay n 7 * partialRay n 9 * partialRay n 14 := by
  let R := Finset.range (n+1)
  have shift (a d : ℕ) : (∑ j ∈ R, (X : ℚ⟦X⟧)^(a+d*j)) = X^a * partialRay n d := by
    simp [R,partialRay,Finset.mul_sum,pow_add]
  have inner (i : ℕ) :
      (∑ e ∈ R, ∑ r ∈ R, (X : ℚ⟦X⟧)^(16+7*i+9*e+14*r)) = X^(16+7*i)*partialRay n 9*partialRay n 14 := by
    simp only [shift]
    rw [←Finset.sum_mul,shift]
  have triple :
      (∑ i ∈ R, ∑ e ∈ R, ∑ r ∈ R, (X : ℚ⟦X⟧)^(16+7*i+9*e+14*r)) =
        X^16*partialRay n 7*partialRay n 9*partialRay n 14 := by
    simp only [inner]
    rw [←Finset.sum_mul,←Finset.sum_mul,shift]
  simp only [candidates,Finset.sum_disjSum,Finset.sum_singleton,Finset.sum_product,size]
  change X^5 + ((∑ j ∈ R, (X : ℚ⟦X⟧)^(13+2*j)) +
    (∑ i ∈ R, ∑ e ∈ R, ∑ r ∈ R, (X : ℚ⟦X⟧)^(16+7*i+9*e+14*r))) = _
  rw [triple,shift,add_assoc]


theorem counting_series_of_coverage (cover : fullCoverage) :
    (mk fun n => (a n : ℚ)) = X^5 + X^13 * ray 2 + X^16 * ray 7 * ray 9 * ray 14 := by
  ext n
  have same (f : ℚ⟦X⟧) : agree n f f := fun _ _ => rfl
  have h := agree_add (agree_add (same (X^5)) (agree_mul (same (X^13)) (agree_ray n 2 (by decide))))
      (agree_mul (agree_mul (agree_mul (same (X^16)) (agree_ray n 7 (by decide))) (agree_ray n 9 (by decide))) (agree_ray n 14 (by decide)))
  rw [coeff_mk,h n le_rfl,← polynomial_of_codes,count_of_coverage cover]
  rw [Finset.card_filter, Nat.cast_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_X_pow]
  by_cases he : size p=n
  · simp [he]
  · simp [he,Ne.symm he]

/-- The registered recurrence and both series identities now need only the
unrestricted coverage of the numerical two-cycles. -/
theorem target_of_coverage (cover : fullCoverage) : type_of% @OMA.S_oeis_a164734.main :=
  target_of_counting_series (counting_series_of_coverage cover)

end KaprekarCount

namespace KaprekarCompact
open KaprekarColumns KaprekarPlanes KaprekarFixedData KaprekarCompleteCases KaprekarCount KaprekarRuns OMA.S_oeis_a164734

def activeIDs : List ℕ := [1576,1577,1578,1579,1584,1585,1586,1587,1640,1641,1642,1643,1648,1649,1650,1651,1672,1673,1674,1675,1680,1681,1682,1683,1768,1769,1770,1771,1776,1777,1778,1779,1800,1801,1802,1803,1808,1809,1810,1811,1864,1865,1866,1867,1872,1873,1874,1875,2445,2453,2457,3235,3236,3237,3247,3248,3249,3253,3254,3255,3256,3257,3258,3778,3782,3790,3806,4027,4030,4039,4042,4075,4078,4087,4090,5511,5665,5667]
def activeMask := joined (activeIDs.map (fun j => 2^j))
def namedPair (i j : ℕ) := familyIndices.contains (i,j) || familyIndices.contains (j,i) || fixedAt i j
def namedRow (r : RowCert) := r.remaining.isEmpty || (decide (r.sources &&& activeMask=r.sources) &&
  activeIDs.all (fun i => !r.sources.testBit i || r.remaining.all (fun j => namedPair i j)))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem names_of_row {r : RowCert} {i j : ℕ} (h : namedRow r=true) (inside : r.sources.testBit i=true)
    (rem : j∈r.remaining) : (i,j)∈familyIndices ∨ (j,i)∈familyIndices ∨ fixedAt i j=true := by
  have nonempty : r.remaining ≠ [] := fun e => by simpa [e] using rem
  simp only [namedRow,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨sub,spec⟩ := h.resolve_left nonempty
  have hit := congrArg (fun n : ℕ => n.testBit i) sub
  simp only [Nat.testBit_and,inside,Bool.true_and] at hit
  obtain ⟨_,m,hbit⟩ := (joined_at _ i).mp hit
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
  have ki : k=i := by simpa [Nat.testBit_two_pow,eq_comm] using hbit
  have iv := List.all_eq_true.mp spec i (ki ▸ hk)
  simp only [inside,Bool.not_true,Bool.false_or] at iv
  simpa only [namedPair,Bool.or_eq_true,List.contains_iff_mem,or_assoc] using List.all_eq_true.mp iv j rem

def compatible (a b : Band) := !(a.shape.edge b.shape && b.shape.edge a.shape) ||
    decide (b.sources &&& a.partners=b.sources)
def chapterOk (b : Band) (rows : List RowCert) := decide (b.sources &&& joined (rows.map RowCert.sources)=b.sources) &&
  rows.all (fun r => rowOk b r && namedRow r)
def regionOk (n : ℕ) := let r := atPlane n; decide (r.modulus=0) && plainValid r

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem regions_sound (allOk : (List.range 81).all regionOk=true) (k : ℕ) : valid geo (atPlane k)=true := by
  have h {n : ℕ} (hn : n<81) : valid geo (atPlane n)=true := by
    have h := List.all_eq_true.mp allOk n (List.mem_range.mpr hn)
    simp only [regionOk,Bool.and_eq_true,decide_eq_true_eq] at h
    exact geometric_valid h.1 h.2
  by_cases hk : k<81
  · exact h hk
  · have eq : k=(k-81)+81 := by omega
    rw [eq]
    exact h (n:=0) (by decide)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem location {i : ℕ} {a : Layout} (ok : (List.range 61).all sampleWindow=true)
    (ai : catalogue[i]?=some a) : origin a i=true := by
  have hi := (List.getElem?_eq_some_iff.mp ai).1
  rw [catalogue_size] at hi
  have win := List.all_eq_true.mp ok (i/96) (List.mem_range.mpr (by omega))
  apply List.all_eq_true.mp win (a,i)
  apply List.mem_zipIdx_iff_le_and_getElem?_sub.mpr
  constructor
  · dsimp; omega
  · change ((catalogue.drop (96*(i/96))).take 96)[i-96*(i/96)]?=some a
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,show 96*(i/96)+(i-96*(i/96))=i by omega]
    exact ai

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem global_classification (book : List (Band × List RowCert))
    (bandEq : book.map Prod.fst=bands)
    (geoOk : (List.range 61).all sampleWindow=true) (planesOk : (List.range 81).all regionOk=true)
    (bandsOk : bands.all (fun a => bands.all (compatible a))=true)
    (bookOk : book.all (fun br => chapterOk br.1 br.2)=true)
    {i j : ℕ} {a b : Layout} (ai : catalogue[i]?=some a) (bj : catalogue[j]?=some b)
    {x y : ℕ} {u v : Counts} (ha : a.models x y u) (hb : b.models y x v) :
    (i,j)∈familyIndices ∨ (j,i)∈familyIndices ∨ fixedAt i j=true := by
  have al := location geoOk ai
  have bl := location geoOk bj
  simp only [origin,Bool.and_eq_true,decide_eq_true_eq] at al bl
  have am := List.mem_of_getElem? ai
  have bm := List.mem_of_getElem? bj
  have ab := block_edge_sound am bm ha hb
  have ba := block_edge_sound bm am hb ha
  have cp := List.all_eq_true.mp (List.all_eq_true.mp bandsOk (owns a) (owns_mem a)) (owns b) (owns_mem b)
  simp only [compatible,al.2.1,bl.2.1,ab,ba,Bool.and_self,Bool.not_true,Bool.false_or,decide_eq_true_eq] at cp
  have target := congrArg (fun n : ℕ => n.testBit j) cp
  simp only [Nat.testBit_and,bl.2.2,Bool.true_and] at target
  have member := owns_mem a
  rw [←bandEq] at member
  obtain ⟨⟨band,rs⟩,present,eq⟩ := List.mem_map.mp member
  change band=owns a at eq
  subst band
  have chapter := List.all_eq_true.mp bookOk _ present
  simp only [chapterOk,Bool.and_eq_true,decide_eq_true_eq] at chapter
  have fi := congrArg (fun n : ℕ => n.testBit i) chapter.1
  simp only [Nat.testBit_and,al.2.2,Bool.true_and] at fi
  obtain ⟨_,m,src⟩ := (joined_at _ i).mp fi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  obtain ⟨rk,named⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp chapter.2 r hr)
  exact names_of_row named src (residual rk src target (regions_sound planesOk) al.1 bl.1 ha hb)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem conclude (book : List (Band × List RowCert)) (bandEq : book.map Prod.fst=bands)
    (geoOk : (List.range 61).all sampleWindow=true) (planesOk : (List.range 81).all regionOk=true)
    (bandsOk : bands.all (fun a => bands.all (compatible a))=true)
    (bookOk : book.all (fun br => chapterOk br.1 br.2)=true) : type_of% @OMA.S_oeis_a164734.main := by
  apply target_of_coverage
  intro x hc hp
  obtain ⟨a,ma,u,ha⟩ := cycle_models hc hp
  have hc' : kap (kap (kap x))=kap x := congrArg kap hc
  have hp' : kap x ≠ kap (kap x) := by simpa only [hc] using hp.symm
  obtain ⟨b,mb,v,hb'⟩ := cycle_models hc' hp'
  have hb : b.models (kap x) x v := by simpa only [hc] using hb'
  obtain ⟨i,hi,ai⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨j,hj,bj⟩ := List.mem_iff_getElem.mp mb
  have aget : catalogue[i]?=some a := by simp [hi,ai]
  have bget : catalogue[j]?=some b := by simp [hj,bj]
  rcases global_classification book bandEq geoOk planesOk bandsOk bookOk aget bget ha hb with fam | fam | fix
  · exact classified_indices fam aget bget ha hb rfl hc hp
  · exact listed_symm (classified_indices fam bget aget hb ha hc rfl hp.symm)
  · apply KaprekarRecognition.classified rfl hc hp (Or.inl ?_)
    exact fixed_at fix aget bget ha hb

end KaprekarCompact

namespace KaprekarCompact
open KaprekarPacked
def chapter0 : List RowCert := [⟨0x3,[],[]⟩]
def chapter1 : List RowCert := [⟨0x3c,[],[]⟩]
def chapter2 : List RowCert := [⟨0x1c0,[],[]⟩]
def chapter3 : List RowCert := [⟨0x1fe00,[],[]⟩]
def chapter4 : List RowCert := [⟨0x7e0000,[],[]⟩]
def chapter5 : List RowCert := [⟨0x7800000,[],[]⟩]
def chapter6 : List RowCert := [⟨0x7fff8000000,[],[]⟩]
def chapter7 : List RowCert := [⟨(0xfff <<< 43),[],[]⟩]
def chapter8 : List RowCert := [⟨(0xff <<< 55),[],[]⟩]
def chapter9 : List RowCert := [⟨(0x1f <<< 63),[],[]⟩]
def chapter10 : List RowCert := [⟨(0xffffffff <<< 68),[],[]⟩]
def chapter11 : List RowCert := [⟨(0xffffff <<< 100),[],[]⟩]
def chapter12 : List RowCert := [⟨(0xffff <<< 124),[],[]⟩]
def chapter13 : List RowCert := [⟨(0x3ff <<< 140),[],[]⟩]
def chapter14 : List RowCert := [⟨(0x3f <<< 150),[],[]⟩]
def chapter15 : List RowCert := [⟨(((1 <<< 64)-1) <<< 156),[],[]⟩]
def chapter16 : List RowCert := [⟨(0xffffffffffff <<< 220),[],[]⟩]
def chapter17 : List RowCert := [⟨(0xffffffff <<< 268),[],[]⟩]
def chapter18 : List RowCert := [⟨(0xfffff <<< 300),[],[]⟩]
def chapter19 : List RowCert := [⟨(0xfff <<< 320),[],[]⟩]
def chapter20 : List RowCert := [⟨(0x7f <<< 332),[],[]⟩]
def chapter21 : List RowCert := [⟨(((1 <<< 128)-1) <<< 339),[],[]⟩]
def chapter22 : List RowCert := [⟨(((1 <<< 96)-1) <<< 467),[],[]⟩]
def chapter23 : List RowCert := [⟨(((1 <<< 64)-1) <<< 563),[],[]⟩]
def chapter24 : List RowCert := [⟨(0xffffffffff <<< 627),[],[]⟩]
def chapter25 : List RowCert := [⟨(0xffffff <<< 667),[],[]⟩]
def chapter26 : List RowCert := [⟨(0x3fff <<< 691),[],[]⟩]
def chapter27 : List RowCert := [⟨(0xff <<< 705),[],[]⟩]
def chapter28 : List RowCert := [⟨(0x3 <<< 713),[1],[]⟩,⟨(0xc0000000c000c0cfc0000000c000c0cfc000c0cfc0cfc0cf <<< 715),[9],[]⟩,⟨(0xc000c0cf0000c0cf00cf0f300000c0cf00cf0f3000cf0f300f300f3 <<< 719),[7,13],[]⟩,⟨(0x3 <<< 727),[13,41],[]⟩,⟨(0x10000000000000001000000010001 <<< 743),[0,17,48],[]⟩,⟨(0x18001800000018000000000010001800000000001000000010001 <<< 744),[17,18],[]⟩,⟨(0x1100000011 <<< 767),[6,16,67,82,92,116,125],[]⟩,⟨(0x1100000011 <<< 768),[12,16,18,82,92,116,124],[]⟩,⟨(0x100000001 <<< 773),[6,16,67,92,116,136],[]⟩,⟨(0x100000001 <<< 774),[12,16,18,92,116,136],[]⟩,⟨(0x3000000000000000300000003 <<< 775),[12,138],[]⟩,⟨(0x1011 <<< 815),[6,16,54,67,78,81,93],[]⟩,⟨(0x1011 <<< 816),[12,16,18,54,78,80,93],[]⟩,⟨(0x1 <<< 821),[6,16,54,67,80,136],[]⟩,⟨(0x1 <<< 822),[12,16,18,54,80,136],[]⟩,⟨(0x3000000f3030000f303000000000000f303 <<< 823),[12,66],[]⟩,⟨(0x11 <<< 829),[6,16,67,122,136],[]⟩,⟨(0x11 <<< 830),[12,16,18,122,136],[]⟩,⟨(0x51 <<< 863),[6,16,50,67,79,83,100],[]⟩,⟨(0x51 <<< 864),[12,16,18,50,79,83,100],[]⟩,⟨(0x45004505100045051 <<< 879),[6,16,51,55,57,67,117],[]⟩,⟨(0x4505100045051 <<< 880),[12,16,18,51,55,56,117],[]⟩,⟨(0x45 <<< 940),[12,16,18,50,51,55,117],[]⟩,⟨(0xcf0f3 <<< 943),[39],[]⟩,⟨(0x1 <<< 953),[6,16,51,55,57,67,83],[]⟩,⟨(0x1 <<< 954),[12,16,18,50,51,55,83],[]⟩,⟨(0xf <<< 963),[45],[]⟩,⟨(0x3 <<< 967),[18,41],[]⟩]
def chapter29 : List RowCert := [⟨(0x70000000000070000070071ff <<< 969),[2],[]⟩,⟨(0x8000008008240000008008240008240241 <<< 978),[4,13,72],[]⟩,⟨(0x6c3 <<< 979),[4,15],[]⟩,⟨(0x6c30000000006c30006c3003 <<< 990),[13,26],[]⟩,⟨(0x241000000000241000241001 <<< 992),[19,26,86],[]⟩,⟨(0x60000060061b00000060061b00061b <<< 997),[4,9,13],[]⟩,⟨(0x7ffffc7fc7007fc7007000007fc7007000007 <<< 1014),[22],[]⟩,⟨(0x60061b00061b00000000061b <<< 1044),[5,9,13],[]⟩,⟨(0x200209000209000000000209 <<< 1046),[9,86],[]⟩]
def chapter30 : List RowCert := [⟨(0xf0000000f000f0fff <<< 1161),[2],[]⟩,⟨(0x5505 <<< 1173),[13,26,43,52],[]⟩,⟨(0x1101 <<< 1174),[13,26,52],[]⟩,⟨(0x1101 <<< 1176),[43,86],[]⟩,⟨(0x1 <<< 1189),[13,41,52,60],[]⟩,⟨(0x1 <<< 1190),[13,22,41,60],[]⟩,⟨(0x1101000011010001 <<< 1191),[22,86],[]⟩,⟨(0x11010001 <<< 1192),[46,60,66],[]⟩,⟨(0x10117000707700007077 <<< 1197),[6,9,13,52],[]⟩,⟨(0x8089000101100001011 <<< 1200),[9,86],[]⟩,⟨(0x110100001101 <<< 1205),[13,46,52,60],[]⟩,⟨(0x1101 <<< 1206),[13,22,46,60],[]⟩,⟨(0xd000d0000000d <<< 1221),[6,37,68],[]⟩,⟨(0x1 <<< 1222),[6,138],[]⟩,⟨(0x1101 <<< 1238),[13,22,43,46],[]⟩,⟨(0x1101 <<< 1240),[43,46,66],[]⟩,⟨(0x1 <<< 1254),[12,41,60,66],[]⟩,⟨(0x1011 <<< 1262),[6,9,13,22],[]⟩,⟨(0x1011 <<< 1264),[6,9,19,22],[]⟩,⟨(0x1 <<< 1270),[12,60,66,68,144],[]⟩,⟨(0xdd <<< 1277),[37,45],[]⟩,⟨(0x11 <<< 1278),[12,45,60,66,144],[]⟩,⟨(0xf <<< 1285),[12,138],[]⟩]
def chapter31 : List RowCert := [⟨(0x1f0001f07fff <<< 1289),[2],[]⟩,⟨(0x200840008401 <<< 1304),[6,13,39,72],[]⟩,⟨(0x8000008401 <<< 1305),[13,46,52,60],[]⟩,⟨(0x8401 <<< 1306),[13,39,46],[]⟩,⟨(0x200840008401 <<< 1307),[39,86],[]⟩,⟨(0x8401 <<< 1308),[19,39,46],[]⟩,⟨(0x13 <<< 1324),[6,110],[]⟩,⟨(0x840100001 <<< 1326),[22,86],[]⟩,⟨(0x18c0300001 <<< 1327),[46,60,66],[]⟩,⟨(0x8021 <<< 1335),[6,9,13,52],[]⟩,⟨(0x8021 <<< 1336),[6,9,13,39],[]⟩,⟨(0x8021 <<< 1338),[6,9,19,39],[]⟩,⟨(0x1 <<< 1345),[13,22,46,60],[]⟩,⟨(0x21 <<< 1354),[13,45,52,60],[]⟩,⟨(0x21 <<< 1355),[13,22,45,60],[]⟩,⟨(0x1d <<< 1364),[6,37,68],[]⟩,⟨(0x1 <<< 1365),[6,138],[]⟩]
def chapter32 : List RowCert := [⟨(0x3f03ffff <<< 1369),[2],[]⟩,⟨(0x41001 <<< 1387),[10,13,72],[]⟩,⟨(0x1 <<< 1388),[15,21,52,68,74,102,109],[]⟩,⟨(0x1 <<< 1389),[15,21,22,43,68],[]⟩,⟨(0x841001 <<< 1390),[22,86],[]⟩,⟨(0x3 <<< 1391),[21,43,66,68],[]⟩,⟨(0x41 <<< 1400),[15,21,52,74,102,104,109],[]⟩,⟨(0x41 <<< 1401),[15,21,22,43,104],[]⟩,⟨(0xc3 <<< 1403),[21,43,66,90],[]⟩,⟨(0x1 <<< 1411),[15,21,41,52,74,130],[]⟩,⟨(0x1 <<< 1412),[15,21,22,41,74,130],[]⟩,⟨(0x7 <<< 1414),[10,138],[]⟩]
def chapter33 : List RowCert := [⟨(0x1fffff <<< 1417),[2],[]⟩,⟨(0x1 <<< 1438),[6,13,72],[]⟩,⟨(0x1 <<< 1439),[13,46,52,60],[]⟩,⟨(0x1 <<< 1440),[6,22,43,68],[]⟩,⟨(0x1 <<< 1441),[22,86],[]⟩,⟨(0x7 <<< 1442),[6,138],[]⟩]
def chapter34 : List RowCert := [⟨(0xff <<< 1445),[2],[]⟩,⟨(0x7 <<< 1453),[6,9,52,68],[]⟩,⟨(0x1 <<< 1456),[6,9,22,68],[]⟩,⟨(0x1 <<< 1457),[9,86],[]⟩,⟨(0x7 <<< 1458),[6,138],[]⟩]
def chapter35 : List RowCert := [⟨(0x7 <<< 1461),[6,13,72],[]⟩,⟨(0xb <<< 1464),[6,9,52,68],[]⟩,⟨(0x1 <<< 1466),[6,9,23,86],[]⟩,⟨(0x3 <<< 1468),[6,23,138],[]⟩]
def chapter36 : List RowCert := [⟨(0x3 <<< 1470),[1],[]⟩,⟨((expand 6 0x48400088400108fc0cfc0cfcfff05000887c0000000c000c0cf07 0) <<< 1472),[0,7,15],[]⟩,⟨(0xf303 <<< 1484),[0,7,110],[]⟩,⟨(0x3000000000000000300000003000303000000000000000003000000030003030000000003000303000003030003 <<< 1500),[0,31,70],[]⟩,⟨(0x500000000000000000000000000000005000000000000000500000005 <<< 1528),[0,5,48],[]⟩,⟨((expand 6 0x50000088400109100000005030008878808000088080008000009 0) <<< 1529),[0,17,18],[]⟩,⟨((expand 6 0x885001085001888000c820008870300003300000000030030330033030e 0) <<< 1532),[0,12,19],[]⟩,⟨(0x5 <<< 1576),[0,5,8,13,16,30,68],[1576,1577,1578,1579,1584,1585,1586,1587,1640,1641,1642,1643,1648,1649,1650,1651,1672,1673,1674,1675,1680,1681,1682,1683,1768,1769,1770,1771,1776,1777,1778,1779,1800,1801,1802,1803,1808,1809,1810,1811,1864,1865,1866,1867,1872,1873,1874,1875]⟩,⟨(0x5 <<< 1577),[0,6,8,16,18,30,68],[1576,1577,1578,1579,1584,1585,1586,1587,1640,1641,1642,1643,1648,1649,1650,1651,1672,1673,1674,1675,1680,1681,1682,1683,1768,1769,1770,1771,1776,1777,1778,1779,1800,1801,1802,1803,1808,1809,1810,1811,1864,1865,1866,1867,1872,1873,1874,1875]⟩,⟨(0x5050000000000000000000000000000050500000000000005 <<< 1584),[0,5,8,13,16,30,96,137],[1576,1577,1578,1579,1584,1585,1586,1587,1640,1641,1642,1643,1648,1649,1650,1651,1672,1673,1674,1675,1680,1681,1682,1683,1768,1769,1770,1771,1776,1777,1778,1779,1800,1801,1802,1803,1808,1809,1810,1811,1864,1865,1866,1867,1872,1873,1874,1875]⟩,⟨(0x5050000000000000000000000000000050500000000000005 <<< 1585),[0,6,8,16,18,30,96,137],[1576,1577,1578,1579,1584,1585,1586,1587,1640,1641,1642,1643,1648,1649,1650,1651,1672,1673,1674,1675,1680,1681,1682,1683,1768,1769,1770,1771,1776,1777,1778,1779,1800,1801,1802,1803,1808,1809,1810,1811,1864,1865,1866,1867,1872,1873,1874,1875]⟩,⟨(0x1000000010000000000000001 <<< 1590),[0,5,8,13,16,62,136],[]⟩,⟨(0x1000000010000000000000001 <<< 1591),[0,6,8,16,18,62,136],[]⟩,⟨(0x33030003000000003303000300000003000000000000000033030003000000030000000000000003 <<< 1594),[12,19,34],[]⟩,⟨(0x505000000000000050500000000000000000000000000000505 <<< 1672),[0,5,8,13,16,30,63,126],[1576,1577,1578,1579,1584,1585,1586,1587,1640,1641,1642,1643,1648,1649,1650,1651,1672,1673,1674,1675,1680,1681,1682,1683,1768,1769,1770,1771,1776,1777,1778,1779,1800,1801,1802,1803,1808,1809,1810,1811,1864,1865,1866,1867,1872,1873,1874,1875]⟩,⟨(0x505000000000000050500000000000000000000000000000505 <<< 1673),[0,6,8,16,18,30,63,126],[1576,1577,1578,1579,1584,1585,1586,1587,1640,1641,1642,1643,1648,1649,1650,1651,1672,1673,1674,1675,1680,1681,1682,1683,1768,1769,1770,1771,1776,1777,1778,1779,1800,1801,1802,1803,1808,1809,1810,1811,1864,1865,1866,1867,1872,1873,1874,1875]⟩,⟨(0x1101000011010001000000001101000100000000000000000000000011010001 <<< 1693),[0,12,48],[]⟩,⟨(0x4000404500004045000000000000404500000000000000000000000000004045 <<< 1696),[0,5,9,13],[]⟩,⟨(0x4000404500004045000000000000404500000000000000000000000000004045 <<< 1697),[0,6,9,18],[]⟩,⟨(0x33303000300000003000000000000000300000000000000000000000000000003 <<< 1722),[22],[]⟩,⟨(0x1000000000000000100000001 <<< 1782),[0,5,8,13,16,97,127],[]⟩,⟨(0x1000000000000000100000001 <<< 1783),[0,6,8,16,18,97,127],[]⟩,⟨(0xc0cf00cf0f3 <<< 1924),[0,39],[]⟩,⟨(0x33030003 <<< 1948),[18,41],[]⟩,⟨(0x3 <<< 1968),[0,45],[]⟩]
def chapter37 : List RowCert := [⟨(0xa071fa0020970020970071ff0020970071ff0071ff0071ff0020970071ff0071ff0071ff0071ff0071ff0071ff0071ff <<< 1982),[1,2],[]⟩,⟨(0x6c30000000000000000000006c30000000006c3000000000fc7 <<< 1991),[1,4,15],[]⟩,⟨(0x6c3003 <<< 2003),[1,4,48],[]⟩,⟨(0x241000000000000000000000241000000000000000241001 <<< 2005),[1,19,26],[]⟩,⟨(0x28028b40028b40b45000028b40b45000b45005000000028b40b45000b45005000000b45005000005 <<< 2027),[0,37],[]⟩,⟨(0x20800800000b61801800000061801800001a41001000000061801800001a41001000000241001000001 <<< 2028),[1,19,41],[]⟩,⟨(0x241 <<< 2041),[1,26,94],[]⟩,⟨(0x7000000000000000000000007000000000000000000000007 <<< 2075),[1,12,19,98],[]⟩,⟨(0x361801800001a41001000000241001000001000000000000241001000001 <<< 2125),[1,12,48],[]⟩,⟨(0x1000000000000000000000001 <<< 2136),[1,4,19,31,87,148],[]⟩,⟨(0x9000000000000000000000009 <<< 2142),[1,4,19,87,120,148],[]⟩,⟨(0x1000000000000000000000003000000000000000000000003 <<< 2168),[1,12,138],[]⟩,⟨(0x241 <<< 2280),[1,39],[]⟩,⟨(0x5 <<< 2327),[1,12,87,94],[]⟩,⟨(0x1 <<< 2328),[1,12,19,87,120,148],[]⟩,⟨(0x3f <<< 2333),[1,12,87,90],[]⟩,⟨(0x1 <<< 2364),[1,4,19,98],[]⟩]
def chapter38 : List RowCert := [⟨(0xb002022f000f0fff000f0fff000f0fff000f0fff000f0fff000f0fff000f0fff <<< 2366),[1,2],[]⟩,⟨(0x330300000000000033030000000000007707 <<< 2378),[1,4,15],[]⟩,⟨(0x1101 <<< 2381),[1,26,76],[]⟩,⟨(0x33030003 <<< 2394),[1,4,48],[]⟩,⟨(0xc0c000c0000000c8808000800000000880800080000000b3030003 <<< 2396),[1,19,41],[]⟩,⟨(0xd0dd00dd0d0000dd0d000d00000000dd0d000d0000000d <<< 2426),[0,37],[]⟩,⟨(0x80000000000000000000000000001101 <<< 2444),[1,4,87,94],[]⟩,⟨(0x1 <<< 2445),[1,4,19,31,87,106,146],[3778,3782,3790,3806]⟩,⟨(0x1 <<< 2453),[1,4,19,87,112,120,146],[3778,3782,3790,3806]⟩,⟨(0x1 <<< 2457),[1,4,19,87,112,120,150],[3778,3782,3790,3806]⟩,⟨(0xf <<< 2490),[1,12,19,98],[]⟩,⟨(0x3303 <<< 2508),[1,4,76,87],[]⟩,⟨(0x3303000300000003 <<< 2556),[1,12,48],[]⟩,⟨(0x11 <<< 2579),[1,4,87,90],[]⟩,⟨(0x3 <<< 2614),[1,12,138],[]⟩,⟨(0x1 <<< 2620),[1,4,19,98],[]⟩]
def chapter39 : List RowCert := [⟨(0xb801f07fff0001f07fff0001f07fff0001f07fff <<< 2622),[1,2],[]⟩,⟨(0xef41d <<< 2637),[1,39],[]⟩,⟨(0x180000000000000008401 <<< 2638),[1,4,15],[]⟩,⟨(0x9cc1300013 <<< 2657),[1,4,110],[]⟩,⟨(0x20080000800000000098c0300003 <<< 2659),[1,19,41],[]⟩,⟨(0xef41d0001d000000001d <<< 2697),[0,37],[]⟩,⟨(0x5 <<< 2719),[1,4,94,142],[]⟩,⟨(0x1 <<< 2720),[1,4,19,31,142,148],[]⟩,⟨(0x63 <<< 2727),[1,4,15,104],[]⟩,⟨(0x7 <<< 2729),[1,4,90,142],[]⟩,⟨(0x7 <<< 2734),[1,4,64,82,90],[]⟩,⟨(0x1 <<< 2773),[1,4,138],[]⟩,⟨(0x1 <<< 2780),[1,4,19,98],[]⟩]
def chapter40 : List RowCert := [⟨(0x8003f03ffff00003f03ffff <<< 2782),[1,2],[]⟩,⟨(0x41001 <<< 2800),[1,10,13,72],[]⟩,⟨(0x3003 <<< 2801),[1,10,13,114],[]⟩,⟨(0x7007 <<< 2803),[1,10,19,114],[]⟩,⟨(0x3 <<< 2819),[1,21,104],[]⟩,⟨(0x7 <<< 2821),[1,21,90],[]⟩,⟨(0xcf3033000033 <<< 2824),[1,10,48],[]⟩,⟨(0xc3003000003 <<< 2826),[1,19,41],[]⟩,⟨(0x3d <<< 2872),[0,37],[]⟩]
def chapter41 : List RowCert := [⟨(0xbe0007f01fffff <<< 2878),[1,2],[]⟩,⟨(0x204001 <<< 2899),[1,4,15],[]⟩,⟨(0x66cc033 <<< 2900),[1,4,48],[]⟩,⟨(0x3 <<< 2902),[1,4,9,76],[]⟩,⟨(0x183 <<< 2916),[1,4,9,90],[]⟩,⟨(0x1 <<< 2932),[1,4,110],[]⟩]
def chapter42 : List RowCert := [⟨(0xbf7f7fff <<< 2934),[1,2],[]⟩,⟨(0x8101 <<< 2949),[1,4,48],[]⟩]
def chapter43 : List RowCert := [⟨(0x2feff <<< 2966),[1,2],[]⟩,⟨(0x101 <<< 2974),[1,4,48],[]⟩]
def chapter44 : List RowCert := [⟨(0x2ff <<< 2984),[1,2],[]⟩,⟨(0x1 <<< 2992),[1,4,43,48],[]⟩]
def chapter45 : List RowCert := [⟨(0x3 <<< 2994),[],[]⟩]
def chapter46 : List RowCert := [⟨(0xf <<< 2996),[],[]⟩]
def chapter47 : List RowCert := [⟨(0x7 <<< 3000),[],[]⟩]
def chapter48 : List RowCert := [⟨(0xff <<< 3003),[],[]⟩]
def chapter49 : List RowCert := [⟨(0x3f <<< 3011),[],[]⟩]
def chapter50 : List RowCert := [⟨(0xf <<< 3017),[],[]⟩]
def chapter51 : List RowCert := [⟨(0xffff <<< 3021),[],[]⟩]
def chapter52 : List RowCert := [⟨(0xfff <<< 3037),[],[]⟩]
def chapter53 : List RowCert := [⟨(0xff <<< 3049),[],[]⟩]
def chapter54 : List RowCert := [⟨(0x1f <<< 3057),[],[]⟩]
def chapter55 : List RowCert := [⟨(0xffffffff <<< 3062),[],[]⟩]
def chapter56 : List RowCert := [⟨(0xffffff <<< 3094),[],[]⟩]
def chapter57 : List RowCert := [⟨(0xffff <<< 3118),[],[]⟩]
def chapter58 : List RowCert := [⟨(0x3ff <<< 3134),[],[]⟩]
def chapter59 : List RowCert := [⟨(0x3f <<< 3144),[],[]⟩]
def chapter60 : List RowCert := [⟨(((1 <<< 64)-1) <<< 3150),[2],[]⟩]
def chapter61 : List RowCert := [⟨(0x100104b <<< 3214),[72],[]⟩,⟨(0x1 <<< 3216),[132],[]⟩,⟨(0x3 <<< 3218),[7,13],[]⟩,⟨(0xc00c3 <<< 3221),[7,9],[]⟩,⟨(0xc00c3 <<< 3223),[13,26],[]⟩,⟨(0x8240241 <<< 3225),[86],[]⟩,⟨(0xc3003 <<< 3232),[9,26],[]⟩,⟨(0x41001 <<< 3235),[13,47],[3235,3236,3237,3247,3248,3249,3253,3254,3255,3256,3257,3258]⟩,⟨(0xc3003 <<< 3236),[18,47],[3235,3236,3237,3247,3248,3249,3253,3254,3255,3256,3257,3258]⟩,⟨(0x7 <<< 3256),[9,47],[3235,3236,3237,3247,3248,3249,3253,3254,3255,3256,3257,3258]⟩,⟨(0x7 <<< 3259),[12,19],[]⟩]
def chapter62 : List RowCert := [⟨(0xf <<< 3262),[7,9],[]⟩,⟨(0x5 <<< 3266),[26,43],[]⟩,⟨(0x8181 <<< 3267),[13,132],[]⟩,⟨(0x89091 <<< 3269),[86],[]⟩,⟨(0x707 <<< 3270),[9,26],[]⟩,⟨(0x1 <<< 3277),[18,132],[]⟩,⟨(0x5 <<< 3283),[43,46],[]⟩,⟨(0xb <<< 3286),[9,46],[]⟩,⟨(0xf <<< 3290),[22,47,137],[]⟩]
def chapter63 : List RowCert := [⟨(0x423 <<< 3294),[72],[]⟩,⟨(0x3 <<< 3296),[13,16],[]⟩,⟨(0x631 <<< 3298),[65],[]⟩,⟨(0x1 <<< 3300),[13,40,62],[]⟩,⟨(0x1 <<< 3301),[13,39,40],[]⟩,⟨(0x3 <<< 3305),[9,13,40],[]⟩,⟨(0x3 <<< 3309),[10,13,35,40],[]⟩,⟨(0x1 <<< 3311),[10,35,86],[]⟩,⟨(0x1 <<< 3312),[10,18,35,46],[]⟩,⟨(0x1 <<< 3313),[10,35,46,134],[]⟩]
def chapter64 : List RowCert := [⟨(0x43 <<< 3314),[72],[]⟩,⟨(0x3 <<< 3316),[15,33,132],[]⟩,⟨(0x3 <<< 3318),[35,66],[]⟩,⟨(0x3 <<< 3321),[15,104,132],[]⟩,⟨(0x3 <<< 3323),[66,123],[]⟩,⟨(0x1 <<< 3325),[66,104],[]⟩]
def chapter65 : List RowCert := [⟨(0x3 <<< 3326),[72],[]⟩,⟨(0x3 <<< 3328),[5,13,132],[]⟩,⟨(0x3 <<< 3330),[35,65],[]⟩,⟨(0x1 <<< 3332),[10,44,140],[]⟩]
def chapter66 : List RowCert := [⟨(0x3 <<< 3333),[2,5],[]⟩,⟨(0xf <<< 3335),[7,13,21],[]⟩,⟨(0xc000c0cf0000c0cf00cf0f3 <<< 3339),[7,11,23],[]⟩,⟨(0x300000003000303 <<< 3341),[7,9],[]⟩,⟨(0x5100045051005101 <<< 3347),[5,8,23,27,53],[]⟩,⟨(0x5100045051005101 <<< 3348),[6,8,23,27,42,53],[]⟩,⟨(0x3fff3f303f3030003f3030003 <<< 3363),[22],[]⟩,⟨(0xc0cf00cf <<< 3415),[23,27,53,55],[]⟩]
def chapter67 : List RowCert := [⟨(0x7 <<< 3461),[2],[]⟩,⟨(0x200000200209 <<< 3464),[5,72],[]⟩,⟨(0x30030de0030de0de7b <<< 3465),[13,33],[]⟩,⟨(0x241 <<< 3472),[28,86,100,115],[]⟩,⟨(0xffffc7fc7007fc7007 <<< 3482),[34],[]⟩,⟨(0x200209000209 <<< 3490),[65,86],[]⟩,⟨(0x7 <<< 3554),[22],[]⟩]
def chapter68 : List RowCert := [⟨(((1 <<< 64)-1) <<< 3557),[],[]⟩]
def chapter69 : List RowCert := [⟨(0xffffffffff <<< 3621),[],[]⟩]
def chapter70 : List RowCert := [⟨(0xffffff <<< 3661),[],[]⟩]
def chapter71 : List RowCert := [⟨(0x3fff <<< 3685),[],[]⟩]
def chapter72 : List RowCert := [⟨(0xff <<< 3699),[],[]⟩]
def chapter73 : List RowCert := [⟨(0x30000000000000003000000030003033f <<< 3707),[7,13,21],[]⟩,⟨(0xc0000000c000c0cf00000000c000c0cf0000c0cf00cf0f3 <<< 3713),[5,7,11,15],[]⟩,⟨(0x1000000000000000000001 <<< 3721),[3,5,13,31,40,53,81,105,115],[]⟩,⟨(0x1 <<< 3722),[3,14,27,31,36,40,49,53,81,91,95,99,147,149,151],[]⟩,⟨(0x1011000010110011 <<< 3729),[3,5,13,31,40,53,73,91,105,115],[]⟩,⟨(0x10001 <<< 3730),[3,14,27,31,36,38,40,49,53,77,95,99,147,149,151],[]⟩,⟨(0x1010001 <<< 3734),[3,14,27,31,36,38,40,49,53,77,95,99,107,113,149],[]⟩,⟨(0x1000000010001 <<< 3735),[3,5,8,13,23,27,40,53,73,91,105,115],[]⟩,⟨(0x1010001 <<< 3736),[3,14,27,30,36,40,53,99,113,121],[]⟩,⟨(0x300f0f303fff3f303fff3f303f3030003fff3f303f3030003f3030003 <<< 3737),[12,18],[]⟩,⟨(0x100000001 <<< 3759),[3,5,8,13,23,27,40,53,73,105,115,125],[]⟩,⟨(0x100000001 <<< 3763),[2,3,5,13,40,73,105,115,125],[]⟩,⟨(0x100000001 <<< 3764),[2,3,14,27,38,40,77,99,121],[]⟩,⟨(0x1011 <<< 3778),[3,14,27,31,36,38,40,49,53,77,95,99,149],[2445,2453,2457]⟩,⟨(0x101 <<< 3784),[3,14,23,27,38,40,53,77,99,121],[]⟩,⟨(0x1 <<< 3806),[3,8,14,23,27,36,40,53,65,81,89,95],[2445,2453,2457]⟩,⟨(0x1 <<< 3807),[3,5,13,23,27,30,40,53,81,105],[]⟩,⟨(0x1 <<< 3808),[8,14,23,27,40,53,65,81,89,121],[]⟩,⟨(0x1 <<< 3811),[2,3,5,13,30,40,81,105],[]⟩,⟨(0x101 <<< 3812),[2,3,14,40,65,81,89,121],[]⟩,⟨(0x1 <<< 3819),[2,3,5,9,13,30,40,81,105],[]⟩,⟨(0x1000000010001011 <<< 3841),[5,13,20,31,53],[]⟩,⟨(0x1 <<< 3842),[8,14,23,27,40,49,79,83,86,101,108,143],[]⟩,⟨(0x101 <<< 3846),[8,14,23,27,40,49,53,79,83,86,101,143],[]⟩,⟨(0x101 <<< 3847),[5,13,20,23,27,53],[]⟩,⟨(0x101 <<< 3848),[8,14,23,27,30,40,49,53,79,83,86,101],[]⟩,⟨(0x1000000010001 <<< 3859),[2,5,13,20],[]⟩,⟨(0x1 <<< 3860),[2,3,14,30,40,49,79,83,86],[]⟩,⟨(0x100000001 <<< 3870),[6,8,23,27,53,65,86],[]⟩,⟨(0x100000001 <<< 3871),[5,13,20,23,40,51,57],[]⟩,⟨(0x100000001 <<< 3872),[23,27,53,55,65,86],[]⟩,⟨(0x100010100000101 <<< 3876),[2,65,86],[]⟩,⟨(0x1000100000001 <<< 3883),[2,5,9,13,20,40,51],[]⟩,⟨(0xc0cf <<< 3933),[12,18,39],[]⟩,⟨(0xf303 <<< 3945),[12,17,18],[]⟩,⟨(0x3 <<< 3955),[3,12,18,45],[]⟩]
def chapter74 : List RowCert := [⟨(0x1000000000001000001001003 <<< 3963),[2,72],[]⟩,⟨(0x1 <<< 3965),[13,132],[]⟩,⟨(0x9 <<< 3966),[5,72],[]⟩,⟨(0x1b <<< 3967),[7,13,33],[]⟩,⟨(0x6c00000000006c00006c06c3 <<< 3972),[4,15,33],[]⟩,⟨(0x40041 <<< 3974),[3,28,31,75,86],[]⟩,⟨(0x1 <<< 3976),[2,114],[]⟩,⟨(0x1 <<< 3977),[2,43],[]⟩,⟨(0x1001 <<< 3983),[3,26,28,75,86],[]⟩,⟨(0x240000240241000000240241000241001 <<< 3984),[33,37],[]⟩,⟨(0x1001 <<< 3985),[14,28,31,32,36,88,128,151,154,156],[]⟩,⟨(0x1000001001 <<< 3986),[14,18,37,108],[]⟩,⟨(0x1000003800003800003000003800003000003 <<< 3988),[2,9],[]⟩,⟨(0x3000000000003000003 <<< 3999),[2,13,26],[]⟩,⟨(0x1 <<< 4001),[2,18,26],[]⟩,⟨(0x1 <<< 4003),[14,28,31,32,36,88,128,154,160],[]⟩,⟨(0x1009000001 <<< 4004),[14,28,37],[]⟩,⟨(0x1 <<< 4006),[28,32,35,36,88,130],[]⟩,⟨(0x1 <<< 4007),[3,28,37,130],[]⟩,⟨(0x2fc7fc7fc7007fc7007000007fc7007000007 <<< 4008),[12,29],[]⟩,⟨(0x9000000000009 <<< 4016),[65,86],[]⟩,⟨(0x1 <<< 4021),[14,28,31,32,36,131,151,155,156,159],[]⟩,⟨(0x1000000000001 <<< 4025),[2,65],[]⟩,⟨(0x1 <<< 4027),[3,14,27,28,31,32,36,38,131,155,158],[4027,4030,4039,4042,4075,4078,4087,4090]⟩,⟨(0x1 <<< 4030),[3,14,27,28,32,35,36,38,131,155,158],[4027,4030,4039,4042,4075,4078,4087,4090]⟩,⟨(0x1 <<< 4039),[3,14,27,28,31,32,36,38,131,152,157,161],[4027,4030,4039,4042,4075,4078,4087,4090]⟩,⟨(0x1 <<< 4042),[3,14,27,28,32,35,36,38,131,150,152,161],[4027,4030,4039,4042,4075,4078,4087,4090]⟩,⟨(0x1 <<< 4043),[3,28,37,82],[]⟩,⟨(0x5005000005000000000005 <<< 4047),[2,37],[]⟩,⟨(0x1000000000001 <<< 4048),[2,4,27,35],[]⟩,⟨(0x1 <<< 4069),[27,28,31,32,38,75,89,153,159],[]⟩,⟨(0x240241 <<< 4070),[18,37,75],[]⟩,⟨(0x1 <<< 4075),[3,27,28,31,32,38,75,89,158],[4027,4030,4039,4042,4075,4078,4087,4090]⟩,⟨(0x1 <<< 4078),[3,27,28,32,35,38,75,89,158],[4027,4030,4039,4042,4075,4078,4087,4090]⟩,⟨(0x1 <<< 4087),[3,27,28,31,32,38,75,89,152,157],[4027,4030,4039,4042,4075,4078,4087,4090]⟩,⟨(0x1 <<< 4090),[3,27,28,32,35,38,75,89,150,152],[4027,4030,4039,4042,4075,4078,4087,4090]⟩,⟨(0x9 <<< 4111),[4,28,65],[]⟩,⟨(0x9 <<< 4112),[37,39],[]⟩,⟨(0x1 <<< 4120),[2,39],[]⟩,⟨(0x7 <<< 4143),[2,12,29],[]⟩,⟨(0x5 <<< 4152),[2,4,29],[]⟩]
def chapter75 : List RowCert := [⟨(0x300030307000303070307070f <<< 4155),[13,132],[]⟩,⟨(0x30000000300030307 <<< 4159),[4,15,33],[]⟩,⟨(0x8000000000000001 <<< 4162),[65,86],[]⟩,⟨(0x18001818100018181018101 <<< 4166),[18,132],[]⟩,⟨(0x1000101 <<< 4169),[4,29,86],[]⟩,⟨(0x1000101 <<< 4170),[4,29,36,46,84,106,109],[]⟩,⟨(0x1000101000001010001 <<< 4183),[31,33,37],[]⟩,⟨(0x1010001 <<< 4184),[4,16,29,31,79,88,145],[]⟩,⟨(0x3000000030003 <<< 4185),[14,18,31,37,108],[]⟩,⟨(0x1000300000003 <<< 4209),[14,28,31,37],[]⟩,⟨(0x1000100000001 <<< 4211),[33,37,68],[]⟩,⟨(0x1 <<< 4212),[4,16,29,35,79,88,121],[]⟩,⟨(0x1 <<< 4213),[14,28,37,68,130],[]⟩,⟨(0x1 <<< 4214),[3,18,37,88,100,110],[]⟩,⟨(0x4ff0f000f0000000f <<< 4215),[12,19],[]⟩,⟨(0x1 <<< 4226),[4,29,31,65],[]⟩,⟨(0x1000101 <<< 4232),[4,14,16,27,29,31,79,145],[]⟩,⟨(0x10001 <<< 4244),[3,4,16,27,29,68,79,121],[]⟩,⟨(0x1 <<< 4245),[14,28,37,68],[]⟩,⟨(0x1 <<< 4246),[3,4,28,37,100,110],[]⟩,⟨(0x1 <<< 4258),[14,31,37,94],[]⟩,⟨(0x1 <<< 4261),[14,37,68,90],[]⟩,⟨(0x1 <<< 4262),[14,37,68,94],[]⟩,⟨(0x1 <<< 4267),[27,33,35,37],[]⟩,⟨(0x1 <<< 4268),[2,4,16,27,29,35,79,121],[]⟩,⟨(0x1 <<< 4269),[2,4,27,35,37],[]⟩,⟨(0x1 <<< 4270),[4,14,27,37,94],[]⟩,⟨(0x3 <<< 4279),[2,4,19],[]⟩,⟨(0x1 <<< 4282),[2,4,15],[]⟩]
def chapter76 : List RowCert := [⟨(0x10000100003 <<< 4283),[2,72],[]⟩,⟨(0x18000180603 <<< 4285),[13,132],[]⟩,⟨(0x18000180601 <<< 4287),[18,132],[]⟩,⟨(0x21 <<< 4288),[5,72],[]⟩,⟨(0x318000000001 <<< 4289),[4,15,33],[]⟩,⟨(0x1 <<< 4290),[4,5,15,39],[]⟩,⟨(0x1 <<< 4291),[65,86],[]⟩,⟨(0x1 <<< 4292),[4,29,31,65],[]⟩,⟨(0xc03 <<< 4298),[31,33,110],[]⟩,⟨(0x200840008401 <<< 4300),[4,29,86],[]⟩,⟨(0x840008401 <<< 4301),[4,29,36,46,74,109,119],[]⟩,⟨(0x401 <<< 4302),[20,31,74,110],[]⟩,⟨(0x3 <<< 4313),[4,15,33,110],[]⟩,⟨(0x1 <<< 4317),[4,20,29,74,110],[]⟩,⟨(0x840100001 <<< 4318),[24,33,37,75],[]⟩,⟨(0x840100001 <<< 4319),[4,14,24,29],[]⟩,⟨(0x840100001 <<< 4320),[18,24,37,75],[]⟩,⟨(0xc0300003 <<< 4321),[14,24,37,58],[]⟩,⟨(0x1 <<< 4332),[4,14,31,74,134],[]⟩,⟨(0x1 <<< 4337),[4,20,29,74,134],[]⟩,⟨(0x80003 <<< 4343),[2,4,15],[]⟩,⟨(0x1 <<< 4346),[2,4,20,29,74,140],[]⟩,⟨(0x1 <<< 4347),[2,4,64,74,101,134],[]⟩,⟨(0x3 <<< 4356),[3,24,37,58,100],[]⟩,⟨(0x7 <<< 4358),[2,4,19],[]⟩,⟨(0x1 <<< 4361),[12,19],[]⟩]
def chapter77 : List RowCert := [⟨(0x1000003 <<< 4363),[2,72],[]⟩,⟨(0xc01801803 <<< 4365),[13,132],[]⟩,⟨(0x2c01801803 <<< 4367),[18,132],[]⟩,⟨(0x1 <<< 4369),[15,32,72],[]⟩,⟨(0x3 <<< 4370),[15,21,32,75],[]⟩,⟨(0x1 <<< 4372),[65,86],[]⟩,⟨(0x1 <<< 4373),[19,31,32,65],[]⟩,⟨(0x41 <<< 4374),[19,21,32,114],[]⟩,⟨(0x1 <<< 4375),[72,132],[]⟩,⟨(0x3003 <<< 4381),[15,21,24,32],[]⟩,⟨(0x1001 <<< 4383),[19,21,32,86],[]⟩,⟨(0x87007 <<< 4384),[19,21,24,32],[]⟩,⟨(0x1 <<< 4392),[2,18,114],[]⟩,⟨(0x1 <<< 4405),[2,20,31,37],[]⟩,⟨(0x1 <<< 4406),[2,4,19],[]⟩,⟨(0x9 <<< 4407),[19,20,37,75],[]⟩,⟨(0x1 <<< 4408),[2,4,19,20,37],[]⟩,⟨(0x1 <<< 4409),[3,4,19,20,37],[]⟩]
def chapter78 : List RowCert := [⟨(0x3 <<< 4411),[2,72],[]⟩,⟨(0x6003 <<< 4413),[13,132],[]⟩,⟨(0x16003 <<< 4415),[18,132],[]⟩,⟨(0x1 <<< 4417),[2,18,114],[]⟩,⟨(0x81 <<< 4418),[5,72],[]⟩,⟨(0x3 <<< 4419),[4,15,33],[]⟩,⟨(0x1 <<< 4421),[65,86],[]⟩,⟨(0x1 <<< 4422),[4,24,29,65],[]⟩,⟨(0x83 <<< 4423),[4,14,29,114],[]⟩,⟨(0x3 <<< 4432),[9,33,110],[]⟩,⟨(0x1 <<< 4434),[4,29,86],[]⟩,⟨(0x1 <<< 4435),[2,9,31],[]⟩,⟨(0x1 <<< 4436),[2,31,74,110],[]⟩,⟨(0x1 <<< 4437),[20,31,74,110],[]⟩,⟨(0x1 <<< 4438),[2,9,74,110],[]⟩]
def chapter79 : List RowCert := [⟨(0xf <<< 4439),[13,132],[]⟩,⟨(0xb <<< 4443),[18,132],[]⟩,⟨(0x1 <<< 4445),[2,24],[]⟩,⟨(0x87 <<< 4447),[2,9,31],[]⟩,⟨(0x1 <<< 4450),[65,86],[]⟩,⟨(0x1 <<< 4451),[2,31,65],[]⟩,⟨(0x1 <<< 4452),[2,31,43],[]⟩,⟨(0x1 <<< 4453),[4,29,43,46],[]⟩]
def chapter80 : List RowCert := [⟨(0x3 <<< 4455),[2,72],[]⟩,⟨(0x3 <<< 4457),[4,15,33],[]⟩,⟨(0x1 <<< 4459),[31,43,86],[]⟩,⟨(0x1 <<< 4460),[17,29,31,65],[]⟩,⟨(0x1 <<< 4461),[2,18,114],[]⟩,⟨(0x1 <<< 4462),[4,14,29,114],[]⟩,⟨(0x1 <<< 4463),[2,9,114],[]⟩]
def chapter81 : List RowCert := [⟨(0x3 <<< 4464),[],[]⟩]
def chapter82 : List RowCert := [⟨(0xf <<< 4466),[],[]⟩]
def chapter83 : List RowCert := [⟨(0x7 <<< 4470),[],[]⟩]
def chapter84 : List RowCert := [⟨(0xff <<< 4473),[],[]⟩]
def chapter85 : List RowCert := [⟨(0x3f <<< 4481),[],[]⟩]
def chapter86 : List RowCert := [⟨(0xf <<< 4487),[],[]⟩]
def chapter87 : List RowCert := [⟨(0xffff <<< 4491),[],[]⟩]
def chapter88 : List RowCert := [⟨(0x7 <<< 4507),[7],[]⟩,⟨(0x3f <<< 4510),[26],[]⟩,⟨(0x7 <<< 4516),[47,136],[]⟩]
def chapter89 : List RowCert := [⟨(0xff <<< 4519),[10],[]⟩]
def chapter90 : List RowCert := [⟨(0x7 <<< 4527),[13,40],[]⟩,⟨(0x1 <<< 4530),[86],[]⟩,⟨(0x1 <<< 4531),[11,18,44],[]⟩]
def chapter91 : List RowCert := [⟨(0x33f3fff <<< 4532),[7],[]⟩,⟨(0x3f303 <<< 4546),[22],[]⟩]
def chapter92 : List RowCert := [⟨(0x4b2df <<< 4564),[5],[]⟩,⟨(0xda69 <<< 4569),[7],[]⟩,⟨(0x1 <<< 4585),[16],[]⟩,⟨(0x3 <<< 4586),[30],[]⟩]
def chapter93 : List RowCert := [⟨(0x337 <<< 4588),[25,33],[]⟩,⟨(0x181 <<< 4591),[65],[]⟩,⟨(0x1 <<< 4594),[30,86],[]⟩,⟨(0x1 <<< 4595),[25,30,121],[]⟩,⟨(0xf <<< 4600),[22],[]⟩]
def chapter94 : List RowCert := [⟨(0x3ff <<< 4604),[],[]⟩]
def chapter95 : List RowCert := [⟨(0x3f <<< 4614),[],[]⟩]
def chapter96 : List RowCert := [⟨(0x30003033f <<< 4620),[7,21],[]⟩,⟨(0x3 <<< 4626),[3,40,47,69,91,130],[]⟩,⟨(0x101 <<< 4630),[3,40,47,69,73,91,105],[]⟩,⟨(0x101 <<< 4631),[14,40,44,47,69,91],[]⟩,⟨(0x303 <<< 4632),[40,47,82,91,116],[]⟩,⟨(0x3fff3f303f303 <<< 4634),[22],[]⟩,⟨(0x1 <<< 4644),[40,47,54,78,91],[]⟩,⟨(0x1 <<< 4645),[40,47,65,78,91],[]⟩,⟨(0xf <<< 4654),[10,40,44,47,69,100],[]⟩,⟨(0x303 <<< 4660),[10,40,44,47,69],[]⟩]
def chapter97 : List RowCert := [⟨(0x7 <<< 4684),[13,33],[]⟩,⟨(0x60061b <<< 4687),[5,21],[]⟩,⟨(0x200209 <<< 4689),[21,69,86],[]⟩,⟨(0xffffc7fc7 <<< 4693),[34],[]⟩,⟨(0x7 <<< 4729),[22],[]⟩]
def chapter98 : List RowCert := [⟨(0xffffffff <<< 4732),[],[]⟩]
def chapter99 : List RowCert := [⟨(0xfffff <<< 4764),[],[]⟩]
def chapter100 : List RowCert := [⟨(0xfff <<< 4784),[],[]⟩]
def chapter101 : List RowCert := [⟨(0x7f <<< 4796),[],[]⟩]
def chapter102 : List RowCert := [⟨(0x3 <<< 4803),[7,21],[]⟩,⟨(0xc0000000c000c0cf <<< 4805),[11,61],[]⟩,⟨(0x11 <<< 4809),[42,61,108,128],[]⟩,⟨(0x10001011 <<< 4810),[14,61,108],[]⟩,⟨(0x3303 <<< 4815),[42,61,103,139],[]⟩,⟨(0x30ccfccc3ffc3c003ffc3c003f303 <<< 4817),[12,18,42],[]⟩,⟨(0x1 <<< 4821),[42,61,108,131],[]⟩,⟨(0x1 <<< 4837),[42,61,75,108],[]⟩,⟨(0x33 <<< 4839),[3,42,61,75,87],[]⟩,⟨(0x30333000303300003033 <<< 4841),[12,18,108],[]⟩,⟨(0x1 <<< 4851),[42,61,75,78],[]⟩,⟨(0x1 <<< 4852),[61,65],[]⟩,⟨(0xc000c0cf <<< 4869),[20,61],[]⟩,⟨(0xf3 <<< 4921),[12,17,28],[]⟩]
def chapter103 : List RowCert := [⟨(0x7 <<< 4931),[13,33],[]⟩,⟨(0x60000060061b <<< 4934),[5,13,26],[]⟩,⟨(0x1 <<< 4936),[4,25,75,86,108],[]⟩,⟨(0x1 <<< 4939),[4,25,75,86,87],[]⟩,⟨(0x41 <<< 4940),[36,37,102,108,128,133],[]⟩,⟨(0x40041 <<< 4941),[17,18,25,32,36,42,61,108],[]⟩,⟨(0x40041 <<< 4942),[14,18,23,37,133],[]⟩,⟨(0x1 <<< 4945),[4,75,86,94],[]⟩,⟨(0x1 <<< 4949),[5,25,37,102,118,133],[]⟩,⟨(0x1001 <<< 4950),[14,17,18,25,36,42,107,111,118,133,135,141],[]⟩,⟨(0x41001 <<< 4951),[18,23,37,118,133],[]⟩,⟨(0x7ffffc7fc7007fc7007 <<< 4952),[12,28],[]⟩,⟨(0x1000001 <<< 4957),[65,86],[]⟩,⟨(0x1 <<< 4958),[15,36,37,42,108,133,155],[]⟩,⟨(0x41 <<< 4961),[5,23,25,37,42,118,133],[]⟩,⟨(0x1 <<< 4968),[4,14,18,36,42,111,118,120,135,141,144],[]⟩,⟨(0x1 <<< 4982),[5,23,37,75,87,133],[]⟩,⟨(0x1 <<< 4983),[17,18,25,32,36,42,61,89,108],[]⟩,⟨(0x209 <<< 4984),[18,23,37,75,133],[]⟩,⟨(0x41 <<< 4985),[23,37,75,118,133],[]⟩,⟨(0x1 <<< 4986),[14,17,18,36,42,75,85,87,89,118,133],[]⟩,⟨(0x1 <<< 4992),[4,14,18,36,42,75,87,120,144],[]⟩,⟨(0x5 <<< 5003),[23,37,39,133],[]⟩,⟨(0x1 <<< 5004),[4,18,23,36,65,78,85,87,133],[]⟩]
def chapter104 : List RowCert := [⟨(0x1 <<< 5027),[5,72],[]⟩,⟨(0x3 <<< 5028),[5,114],[]⟩,⟨(0x180000001 <<< 5030),[6,65],[]⟩,⟨(0x30003033 <<< 5031),[5,11,84],[]⟩,⟨(0x1011 <<< 5033),[6,58,75,86],[]⟩,⟨(0x11 <<< 5034),[6,74,75,84,106,146],[]⟩,⟨(0x1000101 <<< 5039),[5,25,37,74,79],[]⟩,⟨(0x1000101 <<< 5040),[4,14,36,41,58,147],[]⟩,⟨(0x3033003303 <<< 5041),[14,37,58],[]⟩,⟨(0x1 <<< 5046),[4,6,75,84,106,157],[]⟩,⟨(0x1010001 <<< 5051),[25,37,79,103],[]⟩,⟨(0x10001 <<< 5052),[4,36,41,58,103,107],[]⟩,⟨(0xff0f000f <<< 5055),[24],[]⟩,⟨(0x1 <<< 5076),[4,6,14,58,94,107],[]⟩,⟨(0x7 <<< 5087),[4,12,23,59,120],[]⟩,⟨(0x1 <<< 5090),[4,12,13,59],[]⟩]
def chapter105 : List RowCert := [⟨(0x1 <<< 5091),[5,46,72],[]⟩,⟨(0x180633 <<< 5092),[5,25,46],[]⟩,⟨(0x1 <<< 5094),[6,65,86],[]⟩,⟨(0x1 <<< 5095),[6,18,46,65],[]⟩,⟨(0x21 <<< 5098),[6,58,75,86],[]⟩,⟨(0x8021 <<< 5099),[4,6,46,59],[]⟩,⟨(0x21 <<< 5100),[20,58,74,110],[]⟩,⟨(0xffc1f <<< 5106),[24],[]⟩,⟨(0x1 <<< 5113),[4,86,134],[]⟩,⟨(0x1 <<< 5115),[4,14,134],[]⟩,⟨(0xb <<< 5126),[4,12,19,42,119],[]⟩,⟨(0x1 <<< 5128),[4,12,19,35,42],[]⟩,⟨(0x1 <<< 5130),[4,12,13,19,119],[]⟩]
def chapter106 : List RowCert := [⟨(0x1 <<< 5131),[68,72],[]⟩,⟨(0x3 <<< 5132),[15,21,68,75],[]⟩,⟨(0x3 <<< 5134),[11,65,68],[]⟩,⟨(0x1 <<< 5136),[21,68,78,134],[]⟩,⟨(0xfff <<< 5137),[24],[]⟩,⟨(0x1 <<< 5149),[20,37,48,80],[]⟩,⟨(0x1 <<< 5150),[4,17,19,75,119],[]⟩,⟨(0xf <<< 5151),[4,19,20,37,74],[]⟩]
def chapter107 : List RowCert := [⟨(0x7f <<< 5155),[24],[]⟩,⟨(0x3 <<< 5162),[5,25,46],[]⟩,⟨(0x1 <<< 5164),[6,9,86],[]⟩,⟨(0x1 <<< 5165),[4,6,46,59],[]⟩,⟨(0x1 <<< 5166),[4,14,134],[]⟩,⟨(0x1 <<< 5167),[14,46,84,110],[]⟩,⟨(0x1 <<< 5168),[4,9,134],[]⟩]
def chapter108 : List RowCert := [⟨(0x1 <<< 5169),[44,61,72],[]⟩,⟨(0x1 <<< 5170),[5,46,89],[]⟩,⟨(0x1 <<< 5171),[4,5,11,15],[]⟩,⟨(0x1 <<< 5172),[61,86,114],[]⟩,⟨(0x1 <<< 5173),[61,65,68],[]⟩,⟨(0x7 <<< 5174),[4,48,61,114],[]⟩]
def chapter109 : List RowCert := [⟨(0x3 <<< 5177),[],[]⟩]
def chapter110 : List RowCert := [⟨(0xf <<< 5179),[],[]⟩]
def chapter111 : List RowCert := [⟨(0x7 <<< 5183),[],[]⟩]
def chapter112 : List RowCert := [⟨(0xff <<< 5186),[],[]⟩]
def chapter113 : List RowCert := [⟨(0x7 <<< 5194),[10],[]⟩,⟨(0x7 <<< 5197),[34,96],[]⟩]
def chapter114 : List RowCert := [⟨(0x3 <<< 5200),[5],[]⟩,⟨(0x3 <<< 5202),[60],[]⟩]
def chapter115 : List RowCert := [⟨(0xffff <<< 5204),[],[]⟩]
def chapter116 : List RowCert := [⟨(0xfff <<< 5220),[],[]⟩]
def chapter117 : List RowCert := [⟨(0x3 <<< 5232),[5,60],[]⟩,⟨(0x3 <<< 5234),[18,60],[]⟩,⟨(0xf <<< 5236),[22],[]⟩]
def chapter118 : List RowCert := [⟨(0x1f <<< 5240),[],[]⟩]
def chapter119 : List RowCert := [⟨(0xffffffff <<< 5245),[],[]⟩]
def chapter120 : List RowCert := [⟨(0xffffff <<< 5277),[],[]⟩]
def chapter121 : List RowCert := [⟨(0xffff <<< 5301),[],[]⟩]
def chapter122 : List RowCert := [⟨(0x3ff <<< 5317),[],[]⟩]
def chapter123 : List RowCert := [⟨(0x3f <<< 5327),[],[]⟩]
def chapter124 : List RowCert := [⟨(((1 <<< 64)-1) <<< 5333),[],[]⟩]
def chapter125 : List RowCert := [⟨(0x1f8e07 <<< 5397),[10],[]⟩,⟨(0x200209 <<< 5400),[37,67,133],[]⟩,⟨(0x200209 <<< 5401),[18,47,133],[]⟩,⟨(0x200209 <<< 5402),[18,37,133],[]⟩,⟨(0xfc7007 <<< 5418),[24],[]⟩,⟨(0x1c0e3f <<< 5424),[45],[]⟩]
def chapter126 : List RowCert := [⟨(0xf <<< 5445),[132],[]⟩,⟨(0xd0dd <<< 5449),[37,69],[]⟩,⟨(0x1 <<< 5450),[4,69,92],[]⟩,⟨(0x101 <<< 5454),[18,47,69],[]⟩,⟨(0xff0f <<< 5457),[24],[]⟩,⟨(0xb <<< 5473),[4,58,78],[]⟩,⟨(0x1 <<< 5475),[12,58],[]⟩]
def chapter127 : List RowCert := [⟨(0x1f <<< 5477),[45],[]⟩,⟨(0x3ff <<< 5482),[24],[]⟩,⟨(0x1 <<< 5492),[10,89],[]⟩,⟨(0x1 <<< 5493),[12,19],[]⟩,⟨(0x7 <<< 5494),[19,101],[]⟩]
def chapter128 : List RowCert := [⟨(0x3f <<< 5497),[24],[]⟩,⟨(0x1 <<< 5503),[15,101,132],[]⟩,⟨(0xd <<< 5504),[19,25,101],[]⟩,⟨(0x1 <<< 5505),[37,132],[]⟩,⟨(0x1 <<< 5508),[13,19,101],[]⟩]
def chapter129 : List RowCert := [⟨(0x3 <<< 5509),[5,10],[]⟩,⟨(0x1 <<< 5511),[68,86],[5665]⟩,⟨(0x1 <<< 5512),[68,74,132],[]⟩,⟨(0x1 <<< 5513),[11,48],[]⟩,⟨(0x3 <<< 5514),[48,132],[]⟩]
def chapter130 : List RowCert := [⟨(0x3 <<< 5516),[],[]⟩]
def chapter131 : List RowCert := [⟨(0xf <<< 5518),[],[]⟩]
def chapter132 : List RowCert := [⟨(0x7 <<< 5522),[],[]⟩]
def chapter133 : List RowCert := [⟨(0xff <<< 5525),[],[]⟩]
def chapter134 : List RowCert := [⟨(0x3f <<< 5533),[],[]⟩]
def chapter135 : List RowCert := [⟨(0xf <<< 5539),[],[]⟩]
def chapter136 : List RowCert := [⟨(0xffff <<< 5543),[],[]⟩]
def chapter137 : List RowCert := [⟨(0xfff <<< 5559),[],[]⟩]
def chapter138 : List RowCert := [⟨(0xff <<< 5571),[],[]⟩]
def chapter139 : List RowCert := [⟨(0x1f <<< 5579),[],[]⟩]
def chapter140 : List RowCert := [⟨(0xffffffff <<< 5584),[],[]⟩]
def chapter141 : List RowCert := [⟨(0x1 <<< 5616),[34,105,122],[]⟩,⟨(0x3 <<< 5617),[12,34,122],[]⟩,⟨(0x1c0e3f <<< 5619),[45],[]⟩,⟨(0xfc7 <<< 5625),[22],[]⟩]
def chapter142 : List RowCert := [⟨(0xffff <<< 5640),[],[]⟩]
def chapter143 : List RowCert := [⟨(0x23 <<< 5656),[16],[]⟩,⟨(0x7 <<< 5658),[24],[]⟩,⟨(0x7 <<< 5662),[69],[]⟩,⟨(0x1 <<< 5665),[18,75],[5511]⟩]
def chapter144 : List RowCert := [⟨(0x1 <<< 5666),[5],[]⟩,⟨(0x1 <<< 5667),[36],[5667]⟩,⟨(0xf <<< 5668),[37],[]⟩]
def chapter145 : List RowCert := [⟨(0x3 <<< 5672),[],[]⟩]
def chapter146 : List RowCert := [⟨(0xf <<< 5674),[],[]⟩]
def chapter147 : List RowCert := [⟨(0x7 <<< 5678),[],[]⟩]
def chapter148 : List RowCert := [⟨(0xff <<< 5681),[],[]⟩]
def chapter149 : List RowCert := [⟨(0x3f <<< 5689),[],[]⟩]
def chapter150 : List RowCert := [⟨(0xf <<< 5695),[],[]⟩]
def chapter151 : List RowCert := [⟨(0xffff <<< 5699),[],[]⟩]
def chapter152 : List RowCert := [⟨(0xfff <<< 5715),[],[]⟩]
def chapter153 : List RowCert := [⟨(0xff <<< 5727),[],[]⟩]
def chapter154 : List RowCert := [⟨(0x1f <<< 5735),[],[]⟩]
def chapter155 : List RowCert := [⟨(0x3 <<< 5740),[],[]⟩]
def chapter156 : List RowCert := [⟨(0xf <<< 5742),[],[]⟩]
def chapter157 : List RowCert := [⟨(0x7 <<< 5746),[],[]⟩]
def chapter158 : List RowCert := [⟨(0xff <<< 5749),[],[]⟩]
def chapter159 : List RowCert := [⟨(0x3f <<< 5757),[],[]⟩]
def chapter160 : List RowCert := [⟨(0xf <<< 5763),[],[]⟩]
def chapter161 : List RowCert := [⟨(0x3 <<< 5767),[],[]⟩]
def chapter162 : List RowCert := [⟨(0xf <<< 5769),[],[]⟩]
def chapter163 : List RowCert := [⟨(0x7 <<< 5773),[],[]⟩]
def chapter164 : List RowCert := [⟨(0x3 <<< 5776),[],[]⟩]
def bookPart0 : List (Band × List RowCert) := [(band0,chapter0),(band1,chapter1),(band2,chapter2),(band3,chapter3),(band4,chapter4),(band5,chapter5),(band6,chapter6),(band7,chapter7),(band8,chapter8),(band9,chapter9),(band10,chapter10),(band11,chapter11),(band12,chapter12),(band13,chapter13),(band14,chapter14),(band15,chapter15)]
def bookPart1 : List (Band × List RowCert) := [(band16,chapter16),(band17,chapter17),(band18,chapter18),(band19,chapter19),(band20,chapter20),(band21,chapter21),(band22,chapter22),(band23,chapter23),(band24,chapter24),(band25,chapter25),(band26,chapter26),(band27,chapter27),(band28,chapter28),(band29,chapter29),(band30,chapter30),(band31,chapter31)]
def bookPart2 : List (Band × List RowCert) := [(band32,chapter32),(band33,chapter33),(band34,chapter34),(band35,chapter35),(band36,chapter36),(band37,chapter37),(band38,chapter38),(band39,chapter39),(band40,chapter40),(band41,chapter41),(band42,chapter42),(band43,chapter43),(band44,chapter44),(band45,chapter45),(band46,chapter46),(band47,chapter47)]
def bookPart3 : List (Band × List RowCert) := [(band48,chapter48),(band49,chapter49),(band50,chapter50),(band51,chapter51),(band52,chapter52),(band53,chapter53),(band54,chapter54),(band55,chapter55),(band56,chapter56),(band57,chapter57),(band58,chapter58),(band59,chapter59),(band60,chapter60),(band61,chapter61),(band62,chapter62),(band63,chapter63)]
def bookPart4 : List (Band × List RowCert) := [(band64,chapter64),(band65,chapter65),(band66,chapter66),(band67,chapter67),(band68,chapter68),(band69,chapter69),(band70,chapter70),(band71,chapter71),(band72,chapter72),(band73,chapter73),(band74,chapter74),(band75,chapter75),(band76,chapter76),(band77,chapter77),(band78,chapter78),(band79,chapter79)]
def bookPart5 : List (Band × List RowCert) := [(band80,chapter80),(band81,chapter81),(band82,chapter82),(band83,chapter83),(band84,chapter84),(band85,chapter85),(band86,chapter86),(band87,chapter87),(band88,chapter88),(band89,chapter89),(band90,chapter90),(band91,chapter91),(band92,chapter92),(band93,chapter93),(band94,chapter94),(band95,chapter95)]
def bookPart6 : List (Band × List RowCert) := [(band96,chapter96),(band97,chapter97),(band98,chapter98),(band99,chapter99),(band100,chapter100),(band101,chapter101),(band102,chapter102),(band103,chapter103),(band104,chapter104),(band105,chapter105),(band106,chapter106),(band107,chapter107),(band108,chapter108),(band109,chapter109),(band110,chapter110),(band111,chapter111)]
def bookPart7 : List (Band × List RowCert) := [(band112,chapter112),(band113,chapter113),(band114,chapter114),(band115,chapter115),(band116,chapter116),(band117,chapter117),(band118,chapter118),(band119,chapter119),(band120,chapter120),(band121,chapter121),(band122,chapter122),(band123,chapter123),(band124,chapter124),(band125,chapter125),(band126,chapter126),(band127,chapter127)]
def bookPart8 : List (Band × List RowCert) := [(band128,chapter128),(band129,chapter129),(band130,chapter130),(band131,chapter131),(band132,chapter132),(band133,chapter133),(band134,chapter134),(band135,chapter135),(band136,chapter136),(band137,chapter137),(band138,chapter138),(band139,chapter139),(band140,chapter140),(band141,chapter141),(band142,chapter142),(band143,chapter143)]
def bookPart9 : List (Band × List RowCert) := [(band144,chapter144),(band145,chapter145),(band146,chapter146),(band147,chapter147),(band148,chapter148),(band149,chapter149),(band150,chapter150),(band151,chapter151),(band152,chapter152),(band153,chapter153),(band154,chapter154),(band155,chapter155),(band156,chapter156),(band157,chapter157),(band158,chapter158),(band159,chapter159)]
def bookPart10 : List (Band × List RowCert) := [(band160,chapter160),(band161,chapter161),(band162,chapter162),(band163,chapter163),(band164,chapter164)]
def book := bookPart0 ++ bookPart1 ++ bookPart2 ++ bookPart3 ++ bookPart4 ++ bookPart5 ++ bookPart6 ++ bookPart7 ++ bookPart8 ++ bookPart9 ++ bookPart10
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem book_bands : book.map Prod.fst=bands := by rfl
end KaprekarCompact

namespace KaprekarCompact
open KaprekarColumns KaprekarPlanes
set_option maxRecDepth 150000 in
set_option maxHeartbeats 25000000 in
theorem verified : type_of% @OMA.S_oeis_a164734.main := by
  have locations0 : ([0,1,2,3] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations1 : ([4,5,6,7] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations2 : ([8,9,10,11] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations3 : ([12,13,14,15] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations4 : ([16,17,18,19] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations5 : ([20,21,22,23] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations6 : ([24,25,26,27] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations7 : ([28,29,30,31] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations8 : ([32,33,34,35] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations9 : ([36,37,38,39] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations10 : ([40,41,42,43] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations11 : ([44,45,46,47] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations12 : ([48,49,50,51] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations13 : ([52,53,54,55] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations14 : ([56,57,58,59] : List ℕ).all sampleWindow=true := by decide +kernel
  have locations15 : ([60] : List ℕ).all sampleWindow=true := by decide +kernel
  have locationssplit : List.range 61 = [0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13,14,15] ++ [16,17,18,19] ++ [20,21,22,23] ++ [24,25,26,27] ++ [28,29,30,31] ++ [32,33,34,35] ++ [36,37,38,39] ++ [40,41,42,43] ++ [44,45,46,47] ++ [48,49,50,51] ++ [52,53,54,55] ++ [56,57,58,59] ++ [60] := by decide +kernel
  have locations : (List.range 61).all sampleWindow=true := by
    simp only [locationssplit,List.all_append,locations0,locations1,locations2,locations3,locations4,locations5,locations6,locations7,locations8,locations9,locations10,locations11,locations12,locations13,locations14,locations15,Bool.and_self]
  have prices0 : ([0,1,2,3,4,5,6,7,8,9] : List ℕ).all regionOk=true := by decide +kernel
  have prices1 : ([10,11,12,13,14,15,16,17,18,19] : List ℕ).all regionOk=true := by decide +kernel
  have prices2 : ([20,21,22,23,24,25,26,27,28,29] : List ℕ).all regionOk=true := by decide +kernel
  have prices3 : ([30,31,32,33,34,35,36,37,38,39] : List ℕ).all regionOk=true := by decide +kernel
  have prices4 : ([40,41,42,43,44,45,46,47,48,49] : List ℕ).all regionOk=true := by decide +kernel
  have prices5 : ([50,51,52,53,54,55,56,57,58,59] : List ℕ).all regionOk=true := by decide +kernel
  have prices6 : ([60,61,62,63,64,65,66,67,68,69] : List ℕ).all regionOk=true := by decide +kernel
  have prices7 : ([70,71,72,73,74,75,76,77,78,79] : List ℕ).all regionOk=true := by decide +kernel
  have prices8 : ([80] : List ℕ).all regionOk=true := by decide +kernel
  have pricessplit : List.range 81 = [0,1,2,3,4,5,6,7,8,9] ++ [10,11,12,13,14,15,16,17,18,19] ++ [20,21,22,23,24,25,26,27,28,29] ++ [30,31,32,33,34,35,36,37,38,39] ++ [40,41,42,43,44,45,46,47,48,49] ++ [50,51,52,53,54,55,56,57,58,59] ++ [60,61,62,63,64,65,66,67,68,69] ++ [70,71,72,73,74,75,76,77,78,79] ++ [80] := by decide +kernel
  have prices : (List.range 81).all regionOk=true := by
    simp only [pricessplit,List.all_append,prices0,prices1,prices2,prices3,prices4,prices5,prices6,prices7,prices8,Bool.and_self]
  have edges : bands.all (fun a => bands.all (compatible a))=true := by decide +kernel
  have c0 : bookPart0.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have c1 : bookPart1.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have c2 : bookPart2.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have c3 : bookPart3.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have c4 : bookPart4.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have c5 : bookPart5.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have c6 : bookPart6.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have c7 : bookPart7.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have c8 : bookPart8.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have c9 : bookPart9.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have c10 : bookPart10.all (fun br => chapterOk br.1 br.2)=true := by decide +kernel
  have rows : book.all (fun br => chapterOk br.1 br.2)=true := by
    simp only [book,List.all_append,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,Bool.and_self]
  exact conclude book book_bands locations prices edges rows
end KaprekarCompact

theorem OMA.solution : type_of% @OMA.S_oeis_a164734.main := KaprekarCompact.verified
