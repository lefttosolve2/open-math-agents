import OMAStatements.S_oeis_a339753
import Mathlib

/-!
# The 494th English letter occurrence

This proves the conjectured 494th term of Claudio Meller and Hans Havermann's
OEIS A339753. In the American English name of the stated number, the letter
a reaches occurrence number 1,001,001,001,001,998. Counting across all letters
and removing simultaneous hits gives exactly 494 distinct positive indices.

For a letter and a prefix of the integers, record its total frequency, the
number of names omitting it, and its surplus occurrences past the first in
each name. Total frequency plus omissions equals prefix length plus surplus.
All three counts are monotone. Values at the two ends of an interval therefore
give four sufficient inequalities for excluding the entire interval.
Recursive bisection enumerates the remaining singletons exactly.

Read the English spelling three decimal digits at a time. The complete and
incomplete blocks separately give exact prefix frequencies and omissions.
Sixteen-bit slots encode prefix counts for the 1000 possible base words.
For each letter the kernel verifies every slot against the spelling and
checks the interval enumeration. The lists are per-letter results. Their
union is what the rank counts. Havermann's published 493 terms agree with
the independent computation; the Lean proof derives every entry from the
catalogue definitions.

Source: https://oeis.org/A339753
Comparison table: https://oeis.org/A339753/b339753.txt
-/

namespace OMA.EnglishCounts
open OMA.S_oeis_a339753

def pref (f : ℕ → ℕ) (q : ℕ) := ∑ k ∈ Finset.range q, f k

theorem block_split (f : ℕ → ℕ) (w q : ℕ) :
    pref f (q*w) = ∑ i ∈ Finset.range q, pref (fun j => f (i*w+j)) w := by
  induction q with
  | zero => simp [pref]
  | succ q ih =>
    rw [Nat.succ_mul,Finset.sum_range_succ,← ih]
    exact Finset.sum_range_add f (q*w) w

theorem div_part (f : ℕ → ℕ) (w q r : ℕ) (hw : 0 < w) (hr : r ≤ w) :
    pref (fun k => f ((q*w+k)/w)) r = r * f q := by
  unfold pref
  calc
    _ = ∑ _k ∈ Finset.range r, f q := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := (Finset.mem_range.mp hk).trans_le hr
      change f ((q*w+k)/w) = f q
      rw [Nat.add_comm (q*w) k,Nat.add_mul_div_right k q hw,Nat.div_eq_of_lt h,Nat.zero_add]
    _ = _ := by simp

theorem mod_part (f : ℕ → ℕ) (w q r : ℕ) (hr : r ≤ w) :
    pref (fun k => f ((q*w+k)%w)) r = pref f r := by
  apply Finset.sum_congr rfl
  intro k hk
  simp [Nat.mod_eq_of_lt ((Finset.mem_range.mp hk).trans_le hr)]

theorem div_prefix (f : ℕ → ℕ) (n w : ℕ) (hw : 0 < w) :
    pref (fun k => f (k/w)) n = w * pref f (n/w) + n%w * f (n/w) := by
  let q := n/w
  let r := n%w
  have h : n=q*w+r := (Nat.div_add_mod' n w).symm
  calc
    _ = pref (fun k => f (k/w)) (q*w+r) := congrArg _ h
    _ = pref (fun k => f (k/w)) (q*w) + pref (fun j => f ((q*w+j)/w)) r :=
      Finset.sum_range_add _ _ _
    _ = _ := by
      rw [div_part _ _ _ _ hw (Nat.mod_lt _ hw).le,block_split]
      simp only [div_part f w _ w hw le_rfl]
      simp only [pref,Finset.mul_sum,q]

theorem mod_prefix (f : ℕ → ℕ) (n w : ℕ) (hw : 0 < w) :
    pref (fun k => f (k%w)) n = (n/w)*pref f w + pref f (n%w) := by
  let q := n/w
  let r := n%w
  have h : n=q*w+r := (Nat.div_add_mod' n w).symm
  calc
    _ = pref (fun k => f (k%w)) (q*w+r) := congrArg _ h
    _ = pref (fun k => f (k%w)) (q*w) + pref (fun j => f ((q*w+j)%w)) r :=
      Finset.sum_range_add _ _ _
    _ = _ := by
      rw [mod_part _ _ _ _ (Nat.mod_lt _ hw).le,block_split]
      simp only [mod_part f w _ w le_rfl, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rfl

def groupHits (c : Char) (j d : ℕ) := (groupWord j d).count c

def positionTotal (c : Char) (j n : ℕ) : ℕ :=
  let w := 1000^j
  let q := n/w
  w*(q/1000*pref (groupHits c j) 1000 + pref (groupHits c j) (q%1000)) +
    n%w*groupHits c j (q%1000)

def fast (c : Char) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, n => positionTotal c j n + n/(1000^j)*fast c j (1000^j) + fast c j (n%(1000^j))

theorem fast_correct (c : Char) (j n : ℕ) :
    pref (fun k => (spell j k).count c) n = fast c j n := by
  induction j generalizing n with
  | zero => simp [pref,spell,fast]
  | succ j ih =>
    have hw : 0 < 1000^j := by positivity
    change (∑ k ∈ Finset.range n, (groupWord j (k/1000^j%1000) ++ spell j (k%1000^j)).count c) = _
    simp only [List.count_append,Finset.sum_add_distrib]
    change pref (fun k => groupHits c j (k/1000^j%1000)) n + pref (fun k => (spell j (k%1000^j)).count c) n = _
    rw [div_prefix (fun u => groupHits c j (u%1000)) n _ hw,mod_prefix (groupHits c j) _ 1000 (by decide),
      mod_prefix (fun k => (spell j k).count c) n _ hw,ih,ih]
    exact (Nat.add_assoc _ _ _).symm

theorem cumulative_fast (c : Char) (n : ℕ) : cumulative c n = fast c 6 (n+1) :=
  fast_correct c 6 (n+1)

end OMA.EnglishCounts

namespace OMA.EnglishCounts
open OMA.S_oeis_a339753

theorem small_no_a (i : ℕ) (hi : i < 20) : (small[i]?.getD default).count 'a' = 0 := by
  interval_cases i <;> decide

theorem tens_no_a (i : ℕ) (hi : i < 10) : (tens[i]?.getD default).count 'a' = 0 := by
  interval_cases i <;> decide

theorem a_group (j d : ℕ) (hd : d < 1000) : groupHits 'a' j d =
    if d = 0 then 0 else (scales.getD j []).count 'a' := by
  by_cases hz : d = 0
  · simp [groupHits,groupWord,hz]
  · simp only [groupHits,groupWord,if_neg hz,List.count_append]
    have h₁ : d/100 < 20 := by omega
    have h₂ : d%100/10 < 10 := by omega
    have h₃ : d%100%10 < 20 := by omega
    split <;> split <;> rename_i h <;>
      simp_all [List.count_append,small_no_a,tens_no_a]

theorem pref_nonzero (k v : ℕ) :
    pref (fun d => if d=0 then 0 else v) k = (k-1)*v := by
  induction k with
  | zero => simp [pref]
  | succ k ih =>
    change (∑ d ∈ Finset.range (k+1), if d=0 then 0 else v) = _
    rw [Finset.sum_range_succ]
    change pref _ k + _ = _
    rw [ih]
    cases k <;> simp [Nat.succ_mul]

theorem a_table (j k : ℕ) (hk : k ≤ 1000) :
    pref (groupHits 'a' j) k = (k-1)*(scales.getD j []).count 'a' := by
  rw [← pref_nonzero]
  apply Finset.sum_congr rfl
  intro d hd
  exact a_group j d ((Finset.mem_range.mp hd).trans_le hk)

def fastA : ℕ → ℕ → ℕ
  | 0,_ => 0
  | j+1,n =>
    let w := 1000^j
    let q := n/w
    let v := (scales.getD j []).count 'a'
    w*(q/1000*(999*v) + (q%1000-1)*v) + n%w*(if q%1000=0 then 0 else v) +
      q*fastA j w + fastA j (n%w)

theorem fast_a (j n : ℕ) : fast 'a' j n = fastA j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [fast,fastA,positionTotal,ih,a_table _ _ le_rfl,
      a_table _ _ (Nat.mod_lt _ (by decide : 0<1000)).le, a_group _ _ (Nat.mod_lt _ (by decide : 0<1000))]

theorem target_letter : letterHit 1001001001001998 'a' := by
  unfold letterHit
  simp only [cumulative_fast,fast_a]
  decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts
open OMA.S_oeis_a339753

def absent (n : ℕ) : ℕ := if n=0 then 1 else 0

theorem absent_add (a b : ℕ) : absent (a+b) = absent a * absent b := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [absent,ha,hb]

theorem pref_block_mul (u v : ℕ → ℕ) {w q r : ℕ} (hw : 0 < w) (hr : r ≤ w) :
    pref (fun k => u (k/w) * v (k%w)) (q*w+r) =
      pref u q * pref v w + u q * pref v r := by
  have one (a t : ℕ) (ht : t ≤ w) :
      pref (fun k => u ((a*w+k)/w) * v ((a*w+k)%w)) t = u a * pref v t := by
    simp only [pref,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have h := (Finset.mem_range.mp hk).trans_le ht
    change u ((a*w+k)/w) * v ((a*w+k)%w) = _
    rw [Nat.mul_add_mod_of_lt h,Nat.add_comm (a*w) k,Nat.add_mul_div_right k a hw,Nat.div_eq_of_lt h]
    simp
  change (∑ k ∈ Finset.range (q*w+r), u (k/w) * v (k%w)) = _
  rw [Finset.sum_range_add]
  change pref _ (q*w) + pref _ r = _
  rw [block_split,one q r hr]
  apply congrArg (· + u q * pref v r)
  change (∑ i ∈ Finset.range q, pref (fun k => u ((i*w+k)/w) * v ((i*w+k)%w)) w) = _
  rw [show pref u q * pref v w = ∑ i ∈ Finset.range q, u i * pref v w from Finset.sum_mul ..]
  exact Finset.sum_congr rfl (fun i _ => one i w le_rfl)

def blanks (c : Char) (j n : ℕ) := pref (fun k => absent ((spell j k).count c)) n

theorem blanks_step (c : Char) (j n : ℕ) (hn : n ≤ 1000^(j+1)) :
    blanks c (j+1) n =
      pref (fun d => absent (groupHits c j d)) (n/1000^j) * blanks c j (1000^j) +
      absent (groupHits c j (n/1000^j%1000)) * blanks c j (n%1000^j) := by
  let w := 1000^j
  have hw : 0 < w := by dsimp [w]; positivity
  have hq : n/w ≤ 1000 := (Nat.div_le_div_right (show n ≤ 1000*w by simpa [pow_succ,w,Nat.mul_comm] using hn)).trans_eq (Nat.mul_div_cancel _ hw)
  have hf : blanks c (j+1) n = pref (fun k => absent (groupHits c j (k/w%1000)) * absent ((spell j (k%w)).count c)) n := by
    unfold blanks pref
    apply Finset.sum_congr rfl
    intro k _
    simp only [spell,List.count_append,absent_add,groupHits,w]
  rw [hf]
  have heq := pref_block_mul (fun d => absent (groupHits c j (d%1000))) (fun k => absent ((spell j k).count c))
    (q := n/w) (r := n%w) hw (Nat.mod_lt n hw).le
  rw [Nat.div_add_mod'] at heq
  rw [heq]
  congr 2
  apply Finset.sum_congr rfl
  intro d hd
  dsimp only
  rw [Nat.mod_eq_of_lt ((Finset.mem_range.mp hd).trans_le hq)]

def frequencies (c : Char) (n : ℕ) := pref (fun k => (name k).count c) n
def missing (c : Char) (n : ℕ) := blanks c 6 n
def surplus (c : Char) (n : ℕ) := pref (fun k => (name k).count c - 1) n

theorem pref_mono (f : ℕ → ℕ) : Monotone (pref f) := by
  intro a b h
  apply Finset.sum_le_sum_of_subset
  exact Finset.range_mono h

theorem balance (c : Char) (n : ℕ) : frequencies c n + missing c n = n + surplus c n := by
  induction n with
  | zero => simp [frequencies,missing,blanks,surplus,pref]
  | succ n ih =>
    simp only [frequencies,missing,blanks,surplus,pref,Finset.sum_range_succ] at *
    change _ + (name n).count c + (_ + absent ((name n).count c)) = _
    have hx (v : ℕ) : v + absent v = 1 + (v-1) := by cases v <;> simp [absent,Nat.add_comm]
    have h := hx ((name n).count c)
    omega

end OMA.EnglishCounts

namespace OMA.EnglishCounts
open OMA.S_oeis_a339753

structure Tallies where
  freq : ℕ
  blanks : ℕ
  extra : ℕ
  deriving DecidableEq

def trueTallies (c : Char) (n : ℕ) : Tallies := ⟨frequencies c n, missing c n, surplus c n⟩

def ruledOut (l len : ℕ) (a b : Tallies) : Bool :=
  decide (a.freq ≥ l+len-1 ∨ b.freq < l ∨ a.extra ≥ b.blanks ∨ b.extra+1 < a.blanks)

def search (eval : ℕ → Tallies) : ℕ → ℕ → ℕ → Tallies → Tallies → List ℕ
  | 0,l,len,a,b => if len=0 ∨ ruledOut l len a b then [] else [l]
  | k+1,l,len,a,b =>
    if len=0 ∨ ruledOut l len a b then [] else if len=1 then [l] else
      let h := len/2
      let middle := eval (l+h)
      search eval k l h a middle ++ search eval k (l+h) (len-h) middle b

theorem no_hit_in (c : Char) {l len n : ℕ} (hl : 1 ≤ l) (hlo : l ≤ n) (hhi : n < l+len)
    (h : ruledOut l len (trueTallies c l) (trueTallies c (l+len))) : ¬ letterHit n c := by
  intro hit
  have ha : frequencies c n < n := by
    have hp : n-1+1=n := by omega
    simpa [cumulative,hp,frequencies,pref] using hit.1
  have hb : n ≤ frequencies c (n+1) := hit.2
  have hright : n+1 ≤ l+len := by omega
  have a : frequencies c l ≤ frequencies c n := pref_mono _ hlo
  have b : frequencies c (n+1) ≤ frequencies c (l+len) := pref_mono _ hright
  have e : surplus c l ≤ surplus c n := pref_mono _ hlo
  have f : missing c n ≤ missing c (l+len) := pref_mono _ hhi.le
  have g : surplus c (n+1) ≤ surplus c (l+len) := pref_mono _ hright
  have z : missing c l ≤ missing c (n+1) := pref_mono _ (by omega)
  have h₁ := balance c n
  have h₂ := balance c (n+1)
  have hh : frequencies c l ≥ l+len-1 ∨ frequencies c (l+len) < l ∨
      surplus c l ≥ missing c (l+len) ∨ surplus c (l+len)+1 < missing c l :=
    of_decide_eq_true h
  rcases hh with h'|h'|h'|h' <;> omega

theorem singleton_hit (c : Char) {l : ℕ} (hl : 1 ≤ l) (h : ¬ ruledOut l 1 (trueTallies c l) (trueTallies c (l+1))) : letterHit l c := by
  simp only [ruledOut,trueTallies,Nat.add_sub_cancel,decide_eq_true_eq] at h
  have hp : l-1+1=l := by omega
  constructor
  · change frequencies c (l-1+1) < l
    rw [hp]; omega
  · change l ≤ frequencies c (l+1)
    omega

theorem search_spec (c : Char) (k l len n : ℕ) (hl : 1 ≤ l) (hlen : len ≤ 2^k) :
    n ∈ search (trueTallies c) k l len (trueTallies c l) (trueTallies c (l+len)) ↔
      l ≤ n ∧ n < l+len ∧ letterHit n c := by
  induction k generalizing l len with
  | zero =>
    have hsize : len ≤ 1 := by simpa using hlen
    rw [search]
    split
    · rename_i h
      simp only [List.not_mem_nil,false_iff,not_and]
      intro hp hq
      rcases h with e | e
      · omega
      · exact no_hit_in c hl hp hq e
    · rename_i h
      have e : len=1 := by by_contra hn; exact h (Or.inl (by omega))
      subst len
      have hhit := singleton_hit c hl (fun h' => h (Or.inr h'))
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨le_rfl,by omega,hhit⟩
      · rintro ⟨h₁,h₂,_⟩; omega
  | succ k ih =>
    rw [search]
    split
    · rename_i h
      simp only [List.not_mem_nil,false_iff,not_and]
      intro hp hq
      rcases h with e | e
      · omega
      · exact no_hit_in c hl hp hq e
    · rename_i h
      split
      · rename_i e
        subst len
        have hhit := singleton_hit c hl (fun h' => h (Or.inr h'))
        simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨le_rfl,by omega,hhit⟩
        · rintro ⟨h₁,h₂,_⟩; omega
      · dsimp only
        have h₁ : len/2 ≤ 2^k := by rw [pow_succ] at hlen; omega
        have h₂ : len-len/2 ≤ 2^k := by rw [pow_succ] at hlen; omega
        have heq : l+len/2+(len-len/2) = l+len := by omega
        rw [List.mem_append,ih l _ hl h₁]
        have hr := ih (l+len/2) (len-len/2) (by omega) h₂
        rw [heq] at hr
        rw [hr]
        grind

end OMA.EnglishCounts

namespace OMA.EnglishCounts
open OMA.S_oeis_a339753

structure DigitTable where
  sums : ℕ
  zeros : ℕ

def cell (packed i : ℕ) : ℕ := (packed >>> (16*i)) % 65536

def base (c : Char) (d : ℕ) := groupHits c 0 d
def sc (c : Char) (j : ℕ) := (scales.getD j []).count c

theorem group_base (c : Char) (j d : ℕ) :
    groupHits c j d = base c d + if d=0 then 0 else sc c j := by
  unfold base groupHits groupWord sc
  split <;> simp [*,List.count_append,scales,Nat.add_assoc]

def tableOK (c : Char) (t : DigitTable) : Bool :=
  cell t.sums 0 == 0 && cell t.zeros 0 == 0 &&
    (List.range 1000).all (fun d =>
      cell t.sums (d+1) == cell t.sums d + base c d &&
      cell t.zeros (d+1) == cell t.zeros d + absent (base c d))

theorem table_spec {c : Char} {t : DigitTable} (ok : tableOK c t) (k : ℕ) (hk : k ≤ 1000) :
    cell t.sums k = pref (base c) k ∧ cell t.zeros k = pref (fun d => absent (base c d)) k := by
  simp only [tableOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  induction k with
  | zero => simpa [pref] using ok.1
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ok.2 k (by omega)
    obtain ⟨i₁,i₂⟩ := ih (by omega)
    simpa [pref,Finset.sum_range_succ,i₁,i₂] using And.intro h₁ h₂

theorem table_digit {c : Char} {t : DigitTable} (ok : tableOK c t) (d : ℕ) (hd : d < 1000) :
    cell t.sums (d+1) - cell t.sums d = base c d := by
  rw [(table_spec ok _ hd).1,(table_spec ok _ hd.le).1]
  simp [pref,Finset.sum_range_succ]

def groupSum (t : DigitTable) (s q : ℕ) := cell t.sums q + (q-1)*s
def groupFree (t : DigitTable) (s q : ℕ) := if s=0 then cell t.zeros q else min q 1
def groupVal (t : DigitTable) (s d : ℕ) := cell t.sums (d+1) - cell t.sums d + if d=0 then 0 else s

theorem groupSum_spec {c : Char} {t : DigitTable} (ok : tableOK c t) (j q : ℕ) (hq : q ≤ 1000) :
    pref (groupHits c j) q = groupSum t (sc c j) q := by
  simp only [pref,group_base,Finset.sum_add_distrib,groupSum]
  exact congrArg₂ (·+·) (table_spec ok q hq).1.symm (pref_nonzero q (sc c j))

theorem groupVal_spec {c : Char} {t : DigitTable} (ok : tableOK c t) (j d : ℕ) (hd : d < 1000) :
    groupHits c j d = groupVal t (sc c j) d := by
  rw [group_base,groupVal,table_digit ok d hd]

theorem groupFree_spec {c : Char} {t : DigitTable} (ok : tableOK c t) (j q : ℕ) (hq : q ≤ 1000) :
    pref (fun d => absent (groupHits c j d)) q = groupFree t (sc c j) q := by
  by_cases h : sc c j = 0
  · simpa [groupFree,group_base,h] using (table_spec ok q hq).2.symm
  · unfold groupFree
    rw [if_neg h]
    have hg (d : ℕ) : absent (groupHits c j d) = if d=0 then 1 else 0 := by
      by_cases hz : d=0
      · simp [hz,groupHits,groupWord,absent]
      · simp [group_base,hz,absent,h]
    simp only [pref,hg]
    cases q <;> simp

end OMA.EnglishCounts

namespace OMA.EnglishCounts
open OMA.S_oeis_a339753

theorem counts_step (c : Char) (j n : ℕ) (hn : n ≤ 1000^(j+1)) :
    fast c (j+1) n =
      (1000^j)*pref (groupHits c j) (n/1000^j) + (n/1000^j)*fast c j (1000^j) +
      (n%1000^j)*groupHits c j (n/1000^j%1000) + fast c j (n%1000^j) := by
  let w := 1000^j
  have hw : 0 < w := by dsimp [w]; positivity
  have hq : n/w ≤ 1000 := (Nat.div_le_div_right (show n ≤ 1000*w by simpa [pow_succ,w,Nat.mul_comm] using hn)).trans_eq (Nat.mul_div_cancel _ hw)
  have eq (q : ℕ) (hq : q ≤ 1000) : q/1000 * pref (groupHits c j) 1000 + pref (groupHits c j) (q%1000) = pref (groupHits c j) q := by
    rcases eq_or_lt_of_le hq with rfl|h
    · simp [pref]
    · simp [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  rw [fast,positionTotal]
  rw [eq _ hq]
  dsimp only [w]
  ac_rfl

def full (c : Char) (t : DigitTable) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | j+1 =>
    let v := full c t j
    let s := sc c j
    (1000^j*groupSum t s 1000 + 1000*v.1,groupFree t s 1000*v.2)

theorem full_spec {c : Char} {t : DigitTable} (ok : tableOK c t) (j : ℕ) :
    full c t j = (fast c j (1000^j), blanks c j (1000^j)) := by
  induction j with
  | zero => simp [full,fast,blanks,pref,spell,absent]
  | succ j ih =>
    rw [full,ih,counts_step _ _ _ le_rfl,blanks_step _ _ _ le_rfl]
    have fast_zero (k : ℕ) : fast c k 0 = 0 := by rw [← fast_correct]; simp [pref]
    rw [← groupSum_spec ok j 1000 le_rfl,← groupFree_spec ok j 1000 le_rfl]
    simp [pow_succ,fast_zero,blanks,pref]

def quick (c : Char) (t : DigitTable) : ℕ → ℕ → ℕ × ℕ
  | 0,n => (0,n)
  | j+1,n =>
    let w := 1000^j
    let q := n/w
    let r := n%w
    let s := sc c j
    let v := full c t j
    let b := quick c t j r
    let d := groupVal t s (q%1000)
    (w*groupSum t s q + q*v.1 + r*d + b.1, groupFree t s q*v.2 + absent d*b.2)

theorem quick_spec {c : Char} {t : DigitTable} (ok : tableOK c t) (j n : ℕ) (hn : n ≤ 1000^j) :
    quick c t j n = (fast c j n,blanks c j n) := by
  induction j generalizing n with
  | zero => simp [quick,fast,blanks,pref,spell,absent]
  | succ j ih =>
    have hw : 0 < 1000^j := by positivity
    have hq : n/1000^j ≤ 1000 := (Nat.div_le_div_right (show n ≤ 1000*(1000^j) by simpa [pow_succ,Nat.mul_comm] using hn)).trans_eq (Nat.mul_div_cancel _ hw)
    rw [quick,full_spec ok,ih _ (Nat.mod_lt _ hw).le,counts_step _ _ _ hn,blanks_step _ _ _ hn,
      groupSum_spec ok _ _ hq,groupFree_spec ok _ _ hq,groupVal_spec ok _ _ (Nat.mod_lt _ (by decide : 0<1000))]

def lookup (c : Char) (t : DigitTable) (n : ℕ) : Tallies :=
  if n ≤ 1000^6 then
    let a := quick c t 6 n
    ⟨a.1,a.2,a.1+a.2-n⟩
  else trueTallies c n

theorem lookup_spec {c : Char} {t : DigitTable} (ok : tableOK c t) : lookup c t = trueTallies c := by
  funext n
  unfold lookup
  split
  · rename_i h
    rw [quick_spec ok _ _ h,← fast_correct]
    have hb := balance c n
    change Tallies.mk (frequencies c n) (missing c n) (frequencies c n + missing c n - n) = _
    rw [hb,Nat.add_sub_cancel_left]
    rfl
  · rfl

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_a : DigitTable := ⟨0x0,0x3e803e703e603e503e403e303e203e103e003df03de03dd03dc03db03da03d903d803d703d603d503d403d303d203d103d003cf03ce03cd03cc03cb03ca03c903c803c703c603c503c403c303c203c103c003bf03be03bd03bc03bb03ba03b903b803b703b603b503b403b303b203b103b003af03ae03ad03ac03ab03aa03a903a803a703a603a503a403a303a203a103a0039f039e039d039c039b039a0399039803970396039503940393039203910390038f038e038d038c038b038a0389038803870386038503840383038203810380037f037e037d037c037b037a0379037803770376037503740373037203710370036f036e036d036c036b036a0369036803670366036503640363036203610360035f035e035d035c035b035a0359035803570356035503540353035203510350034f034e034d034c034b034a0349034803470346034503440343034203410340033f033e033d033c033b033a0339033803370336033503340333033203310330032f032e032d032c032b032a0329032803270326032503240323032203210320031f031e031d031c031b031a0319031803170316031503140313031203110310030f030e030d030c030b030a030903080307030603050304030303020301030002ff02fe02fd02fc02fb02fa02f902f802f702f602f502f402f302f202f102f002ef02ee02ed02ec02eb02ea02e902e802e702e602e502e402e302e202e102e002df02de02dd02dc02db02da02d902d802d702d602d502d402d302d202d102d002cf02ce02cd02cc02cb02ca02c902c802c702c602c502c402c302c202c102c002bf02be02bd02bc02bb02ba02b902b802b702b602b502b402b302b202b102b002af02ae02ad02ac02ab02aa02a902a802a702a602a502a402a302a202a102a0029f029e029d029c029b029a0299029802970296029502940293029202910290028f028e028d028c028b028a0289028802870286028502840283028202810280027f027e027d027c027b027a0279027802770276027502740273027202710270026f026e026d026c026b026a0269026802670266026502640263026202610260025f025e025d025c025b025a0259025802570256025502540253025202510250024f024e024d024c024b024a0249024802470246024502440243024202410240023f023e023d023c023b023a0239023802370236023502340233023202310230022f022e022d022c022b022a0229022802270226022502240223022202210220021f021e021d021c021b021a0219021802170216021502140213021202110210020f020e020d020c020b020a020902080207020602050204020302020201020001ff01fe01fd01fc01fb01fa01f901f801f701f601f501f401f301f201f101f001ef01ee01ed01ec01eb01ea01e901e801e701e601e501e401e301e201e101e001df01de01dd01dc01db01da01d901d801d701d601d501d401d301d201d101d001cf01ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c201c101c001bf01be01bd01bc01bb01ba01b901b801b701b601b501b401b301b201b101b001af01ae01ad01ac01ab01aa01a901a801a701a601a501a401a301a201a101a0019f019e019d019c019b019a0199019801970196019501940193019201910190018f018e018d018c018b018a0189018801870186018501840183018201810180017f017e017d017c017b017a0179017801770176017501740173017201710170016f016e016d016c016b016a0169016801670166016501640163016201610160015f015e015d015c015b015a0159015801570156015501540153015201510150014f014e014d014c014b014a0149014801470146014501440143014201410140013f013e013d013c013b013a0139013801370136013501340133013201310130012f012e012d012c012b012a0129012801270126012501240123012201210120011f011e011d011c011b011a0119011801170116011501140113011201110110010f010e010d010c010b010a010901080107010601050104010301020101010000ff00fe00fd00fc00fb00fa00f900f800f700f600f500f400f300f200f100f000ef00ee00ed00ec00eb00ea00e900e800e700e600e500e400e300e200e100e000df00de00dd00dc00db00da00d900d800d700d600d500d400d300d200d100d000cf00ce00cd00cc00cb00ca00c900c800c700c600c500c400c300c200c100c000bf00be00bd00bc00bb00ba00b900b800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a400a300a200a100a0009f009e009d009c009b009a0099009800970096009500940093009200910090008f008e008d008c008b008a0089008800870086008500840083008200810080007f007e007d007c007b007a0079007800770076007500740073007200710070006f006e006d006c006b006a0069006800670066006500640063006200610060005f005e005d005c005b005a0059005800570056005500540053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_a : tableOK 'a' data_a := by decide +kernel

def list_a : List ℕ := [1001001001001998]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_a : search (lookup 'a' data_a) 50 1 1001001001001998 (lookup 'a' data_a 1)
    (lookup 'a' data_a 1001001001001999) = list_a := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_b : DigitTable := data_a
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_b : tableOK 'b' data_b := by decide +kernel

def list_b : List ℕ := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_b : search (lookup 'b' data_b) 50 1 1001001001001998 (lookup 'b' data_b 1)
    (lookup 'b' data_b 1001001001001999) = list_b := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_c : DigitTable := data_a
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_c : tableOK 'c' data_c := by decide +kernel

def list_c : List ℕ := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_c : search (lookup 'c' data_c) 50 1 1001001001001998 (lookup 'c' data_c 1)
    (lookup 'c' data_c 1001001001001999) = list_c := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_d : DigitTable := ⟨0x708070607040702070006fe06fc06fa06f806f606f406f206f006ee06ec06ea06e806e606e406e206e006de06dc06da06d806d606d406d206d006ce06cc06ca06c806c606c406c206c006be06bc06ba06b806b606b406b206b006ae06ac06aa06a806a606a406a206a0069e069c069a06980696069406920690068e068c068a06880686068406820680067e067c067a06780676067406720670066e066c066a06680666066406620660065e065c065a06580656065406520650064e064c064a06480646064406420640063e063c063a06380636063406320630062e062c062a06280626062406220620061e061c061a06180616061406120610060e060c060a0608060606040602060005fe05fc05fa05f805f605f405f205f005ee05ec05ea05e805e605e405e205e005de05dc05da05d805d605d405d205d005ce05cc05ca05c805c605c405c205c005be05bc05ba05b805b605b405b205b005ae05ac05aa05a805a605a405a205a0059e059c059a05980596059405920590058e058c058a05880586058405820580057e057c057a05780576057405720570056e056c056a05680566056405620560055e055c055a05580556055405520550054e054c054a05480546054405420540053e053c053a05380536053405320530052e052c052a05280526052405220520051e051c051a05180516051405120510050e050c050a0508050605040502050004fe04fc04fa04f804f604f404f204f004ee04ec04ea04e804e604e404e204e004de04dc04da04d804d604d404d204d004ce04cc04ca04c804c604c404c204c004be04bc04ba04b804b604b404b204b004ae04ac04aa04a804a604a404a204a0049e049c049a04980496049404920490048e048c048a04880486048404820480047e047c047a04780476047404720470046e046c046a04680466046404620460045e045c045a04580456045404520450044e044c044a04480446044404420440043e043c043a04380436043404320430042e042c042a04280426042404220420041e041c041a04180416041404120410040e040c040a0408040604040402040003fe03fc03fa03f803f603f403f203f003ee03ec03ea03e803e603e403e203e003de03dc03da03d803d603d403d203d003ce03cc03ca03c803c603c403c203c003be03bc03ba03b803b603b403b203b003ae03ac03aa03a803a603a403a203a0039e039c039a03980396039403920390038e038c038a03880386038403820380037e037c037a03780376037403720370036e036c036a03680366036403620360035e035c035a03580356035403520350034e034c034a03480346034403420340033e033c033a03380336033403320330032e032c032a03280326032403220320031e031c031a03180316031403120310030e030c030a0308030603040302030002fe02fc02fa02f802f602f402f202f002ee02ec02ea02e802e602e402e202e002de02dc02da02d802d602d402d202d002ce02cc02ca02c802c602c402c202c002be02bc02ba02b802b602b402b202b002ae02ac02aa02a802a602a402a202a0029e029c029a02980296029402920290028e028c028a02880286028402820280027e027c027a02780276027402720270026e026c026a02680266026402620260025e025c025a02580256025402520250024e024c024a02480246024402420240023e023c023a02380236023402320230022e022c022a02280226022402220220021e021c021a02180216021402120210020e020c020a0208020602040202020001fe01fc01fa01f801f601f401f201f001ee01ec01ea01e801e601e401e201e001de01dc01da01d801d601d401d201d001ce01cc01ca01c801c601c401c201c001be01bc01ba01b801b601b401b201b001ae01ac01aa01a801a601a401a201a0019e019c019a01980196019401920190018e018c018a01880186018401820180017e017c017a01780176017401720170016e016c016a01680166016401620160015e015c015a01580156015401520150014e014c014a01480146014401420140013e013c013a01380136013401320130012e012c012a01280126012401220120011e011c011a01180116011401120110010e010c010a0108010601040102010000fe00fc00fa00f800f600f400f200f000ee00ec00ea00e800e600e400e200e000de00dc00da00d800d600d400d200d000ce00cc00ca00c800c600c400c200c000be00bc00ba00b800b600b400b200b000ae00ac00aa00a800a600a400a200a0009e009c009a00980096009400920090008e008c008a00880086008400820080007e007c007a00780076007400720070006e006c006a00680066006400620060005e005c005a00580056005400520050004e004c004a00480046004400420040003e003c003a00380036003400320030002e002c002a00280026002400220020001e001c001a00180016001400120010000e000c000a000800060004000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640063006200610060005f005e005d005c005b005a0059005800570056005500540053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_d : tableOK 'd' data_d := by decide +kernel

def list_d : List ℕ := [198, 199]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_d : search (lookup 'd' data_d) 50 1 1001001001001998 (lookup 'd' data_d 1)
    (lookup 'd' data_d 1001001001001999) = list_d := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_e : DigitTable := ⟨0xc580c540c500c4b0c480c440c410c3c0c390c350c320c2e0c2a0c250c220c1e0c1b0c160c130c0f0c0c0c070c020bfc0bf80bf30bef0be90be50be00bdc0bd90bd60bd20bd00bcd0bcb0bc70bc50bc20bc00bbd0bba0bb60bb40bb10baf0bab0ba90ba60ba40ba10b9e0b9a0b980b950b930b8f0b8d0b8a0b880b850b820b7e0b7c0b790b770b730b710b6e0b6c0b680b640b5f0b5c0b580b550b500b4d0b490b460b410b3c0b360b320b2e0b2a0b260b220b1d0b1a0b170b140b100b0e0b0b0b090b050b030b000afe0afa0af60af10aee0aea0ae70ae20adf0adb0ad80ad40ad00acb0ac80ac40ac10abc0ab90ab50ab20aad0aa80aa20a9e0a990a950a8f0a8b0a860a820a7f0a7c0a780a760a730a710a6d0a6b0a680a660a630a600a5c0a5a0a570a550a510a4f0a4c0a4a0a470a440a400a3e0a3b0a390a350a330a300a2e0a2b0a280a240a220a1f0a1d0a190a170a140a120a0e0a0a0a050a0209fe09fb09f609f309ef09ec09e709e209dc09d809d409d009cc09c809c309c009bd09ba09b609b409b109af09ab09a909a609a4099f099a09940990098b09870981097d09780974096f096a09640960095b09570951094d09480944093e09380931092c09260921091a0915090f090a0906090208fd08fa08f608f308ee08eb08e708e408e008dc08d708d408d008cd08c808c508c108be08ba08b608b108ae08aa08a708a2089f089b089808940890088b088808840881087c087908750872086d08680862085e08590855084f084b08460842083c0836082f082a08250820081b08160810080c0808080407ff07fc07f807f507f007ed07e907e607e307e007dc07da07d707d507d107cf07cc07ca07c707c407c007be07bb07b907b507b307b007ae07aa07a607a1079e079a07970792078f078b07880786078407810780077e077d077a07790777077607740772076f076e076c076b076807670765076407620760075d075c075a075907560755075307520750074e074b074a074807470744074307410740073d073a073607340731072f072b0729072607240720071c071707140711070e070b070807040702070006fe06fb06fa06f806f706f406f306f106f006ec06e806e306e006dc06d906d406d106cd06ca06c606c206bd06ba06b606b306ae06ab06a706a4069f069a06940690068b06870681067d067806740671066e066a066806650663065f065d065a065806550652064e064c0649064706430641063e063c0639063606320630062d062b0627062506220620061d061a061606140611060f060b060906060604060005fc05f705f405f005ed05e805e505e105de05d905d405ce05ca05c605c205be05ba05b505b205af05ac05a805a605a305a1059d059b0598059605930590058c058a058705850581057f057c057a057705740570056e056b0569056505630560055e055a05560551054e054a05470542053f053b05380536053405310530052e052d052a05290527052605240522051f051e051c051b051805170515051405120510050d050c050a05090506050505030502050004fe04fb04fa04f804f704f404f304f104f004ed04ea04e604e404e104df04db04d904d604d404d004cc04c704c404c104be04bb04b804b404b204b004ae04ab04aa04a804a704a404a304a104a0049b04960490048c04870483047d047904740470046b04660460045c04570453044d044904440440043a0434042d04280422041d04160411040b0406040203fe03f903f603f203ef03ea03e703e303e003dc03d803d303d003cc03c903c403c103bd03ba03b603b203ad03aa03a603a3039e039b039703940390038c038703840380037d037803750371036e03690364035e035a03550351034b03470342033e03380332032b03260321031c03170312030c03080304030002fb02f802f402f102ec02e902e502e202df02dc02d802d602d302d102cd02cb02c802c602c302c002bc02ba02b702b502b102af02ac02aa02a602a2029d029a02960293028e028b0287028402820280027d027c027a027902760275027302720270026e026b026a026802670264026302610260025e025c025902580256025502520251024f024e024c024a02470246024402430240023f023d023c0239023602320230022d022b0227022502220220021c021802130210020d020a02070204020001fe01fc01fa01f701f601f401f301f001ef01ed01ec01e801e401df01dc01d801d501d001cd01c901c601c201be01b901b601b201af01aa01a701a301a0019b01960190018c01870183017d017901740170016d016a016601640161015f015b0159015601540151014e014a014801450143013f013d013a013801350132012e012c0129012701230121011e011c0119011601120110010d010b010701050102010000fc00f800f300f000ec00e900e400e100dd00da00d500d000ca00c600c200be00ba00b600b100ae00ab00a800a400a2009f009d00990097009400920090008e008b008a008800870084008300810080007e007c007900780076007500720071006f006e006b006800640062005f005d005900570054005200510050004e004e004d004d004b004b004a004a004900480046004600450045004300430042004200410040003e003e003d003d003b003b003a003a00390038003600360035003500330033003200320030002e002b002a002800270024002300210020001d001a0016001400120010000e000c000900080007000600040004000300030001000100000000,0x140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140013001300120012001100110010001000100010000f000f000e000e000d000d000c000c000c000c000b000b000a000a0009000900080008000800080007000700060006000500050004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040003000300020002000100010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_e : tableOK 'e' data_e := by decide +kernel

def list_e : List ℕ := [1, 3, 11]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_e : search (lookup 'e' data_e) 50 1 1001001001001998 (lookup 'e' data_e 1)
    (lookup 'e' data_e 1001001001001999) = list_e := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_f : DigitTable := ⟨0x2c602c602c602c602c602c502c402c402c402c402c402c402c402c402c402c302c202c202c202c202c202c202c202c202c202c102c002c002c002c002c002c002c002c002c002bf02be02be02be02be02be02bc02ba02b802b602b302b002ae02ac02aa02a802a702a602a502a402a202a0029f029e029d029c029c029c029c029c029b029a029a029a029a029a029a029a029a029a02990298029802980298029802980298029802980296029502950295029502950295029502950295029402930293029302930293029302930293029302920291029102910291029102910291029102910290028f028f028f028f028f028f028f028f028f028e028d028d028d028d028d028d028d028d028d028c028b028b028b028b028b02890287028502830280027d027b0279027702750274027302720271026f026d026c026b026a026902690269026902690268026702670267026702670267026702670267026602650265026502650265026502650265026502630262026202620262026202620262026202620261026002600260026002600260026002600260025f025e025e025e025e025e025e025e025e025e025d025c025c025c025c025c025c025c025c025c025b025a025a025a025a025a025a025a025a025a0259025802580258025802580256025402520250024d024a024802460244024202410240023f023e023c023a02390238023702360236023602360236023502340234023402340234023402340234023402330232023202320232023202320232023202320230022f022f022f022f022f022f022f022f022f022e022d022d022d022d022d022d022d022d022d022c022b022b022b022b022b022b022b022b022b022a022902290229022902290229022902290229022802270227022702270227022702270227022702260225022502250225022502230221021f021d021a0217021502130211020f020e020d020c020b02090207020602050204020302030203020302030202020102010201020102010201020102010201020001ff01ff01ff01ff01ff01ff01ff01ff01ff01fd01fc01fc01fc01fc01fc01fc01fc01fc01fc01fb01fa01fa01fa01fa01fa01f901f801f701f601f401f201f101f001ef01ee01ed01ec01eb01ea01e801e601e501e401e301e201e101e001df01de01dc01da01d901d801d701d601d501d401d301d201d001ce01cd01cc01cb01ca01c701c401c101be01ba01b601b301b001ad01aa01a801a601a401a2019f019c019a0198019601940193019201910190018e018c018b018a01890188018701860185018401820180017f017e017d017c017b017a0179017801750173017201710170016f016e016d016c016b016901670166016501640163016201610160015f015d015b015a01590158015701560155015401530151014f014e014d014c014b014a01490148014701450143014201410140013f013e013d013c013b0139013701360135013401330130012d012a01270123011f011c0119011601130111010f010d010b010801050103010100ff00fd00fc00fb00fa00f900f700f500f400f300f200f100f000ef00ee00ed00eb00e900e800e700e600e500e400e300e200e100de00dc00db00da00d900d800d700d600d500d400d200d000cf00ce00cd00cc00cc00cc00cc00cc00cb00ca00ca00ca00ca00ca00ca00ca00ca00ca00c900c800c800c800c800c800c800c800c800c800c700c600c600c600c600c600c600c600c600c600c500c400c400c400c400c400c200c000be00bc00b900b600b400b200b000ae00ad00ac00ab00aa00a800a600a500a400a300a200a200a200a200a200a100a000a000a000a000a000a000a000a000a0009f009e009e009e009e009e009e009e009e009e009c009b009b009b009b009b009b009b009b009b009a009900990099009900990099009900990099009800970097009700970097009700970097009700960095009500950095009500950095009500950094009300930093009300930093009300930093009200910091009100910091008f008d008b0089008600830081007f007d007b007a00790078007700750073007200710070006f006f006f006f006f006e006d006d006d006d006d006d006d006d006d006c006b006b006b006b006b006b006b006b006b00690068006800680068006800680068006800680067006600660066006600660066006600660066006500640064006400640064006400640064006400630062006200620062006200620062006200620061006000600060006000600060006000600060005f005e005e005e005e005e005c005a0058005600530050004e004c004a0048004700460045004400420040003f003e003d003c003c003c003c003c003b003a003a003a003a003a003a003a003a003a00390038003800380038003800380038003800380036003500350035003500350035003500350035003400330033003300330033003300330033003300320031003100310031003100310031003100310030002f002f002f002f002f002f002f002f002f002e002d002d002d002d002d002d002d002d002d002c002b002b002b002b002b00290027002500230020001d001b0019001700150014001300120011000f000d000c000b000a00090009000900090009000800070007000700070007000700070007000700060005000500050005000500050005000500050003000200020002000200020002000200020002000100000000000000000000,0x20001ff01fe01fd01fc01fc01fc01fb01fa01f901f801f701f601f501f401f401f401f301f201f101f001ef01ee01ed01ec01ec01ec01eb01ea01e901e801e701e601e501e401e401e401e301e201e101e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001df01de01dd01dc01dc01dc01db01da01d901d801d701d601d501d401d401d401d301d201d101d001cf01ce01cd01cc01cc01cc01cb01ca01c901c801c701c601c501c401c401c401c301c201c101c001bf01be01bd01bc01bc01bc01bb01ba01b901b801b701b601b501b401b401b401b301b201b101b001af01ae01ad01ac01ac01ac01ab01aa01a901a801a701a601a501a401a401a401a301a201a101a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a0019f019e019d019c019c019c019b019a019901980197019601950194019401940193019201910190018f018e018d018c018c018c018b018a018901880187018601850184018401840183018201810180017f017e017d017c017c017c017b017a017901780177017601750174017401740173017201710170016f016e016d016c016c016c016b016a01690168016701660165016401640164016301620161016001600160016001600160016001600160016001600160016001600160016001600160016001600160015f015e015d015c015c015c015b015a015901580157015601550154015401540153015201510150014f014e014d014c014c014c014b014a014901480147014601450144014401440143014201410140013f013e013d013c013c013c013b013a013901380137013601350134013401340133013201310130012f012e012d012c012c012c012b012a01290128012701260125012401240124012301220121012001200120012001200120012001200120012001200120012001200120012001200120012001200120011f011e011d011c011c011c011b011a011901180117011601150114011401140113011201110110010f010e010d010c010c010c010b010a0109010801070106010501040104010401030102010101000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010000ff00fe00fd00fc00fc00fc00fb00fa00f900f800f700f600f500f400f400f400f300f200f100f000ef00ee00ed00ec00ec00ec00eb00ea00e900e800e700e600e500e400e400e400e300e200e100e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000df00de00dd00dc00dc00dc00db00da00d900d800d700d600d500d400d400d400d300d200d100d000cf00ce00cd00cc00cc00cc00cb00ca00c900c800c700c600c500c400c400c400c300c200c100c000bf00be00bd00bc00bc00bc00bb00ba00b900b800b700b600b500b400b400b400b300b200b100b000af00ae00ad00ac00ac00ac00ab00aa00a900a800a700a600a500a400a400a400a300a200a100a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0009f009e009d009c009c009c009b009a009900980097009600950094009400940093009200910090008f008e008d008c008c008c008b008a008900880087008600850084008400840083008200810080007f007e007d007c007c007c007b007a007900780077007600750074007400740073007200710070006f006e006d006c006c006c006b006a00690068006700660065006400640064006300620061006000600060006000600060006000600060006000600060006000600060006000600060006000600060005f005e005d005c005c005c005b005a005900580057005600550054005400540053005200510050004f004e004d004c004c004c004b004a004900480047004600450044004400440043004200410040003f003e003d003c003c003c003b003a003900380037003600350034003400340033003200310030002f002e002d002c002c002c002b002a00290028002700260025002400240024002300220021002000200020002000200020002000200020002000200020002000200020002000200020002000200020001f001e001d001c001c001c001b001a001900180017001600150014001400140013001200110010000f000e000d000c000c000c000b000a000900080007000600050004000400040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_f : tableOK 'f' data_f := by decide +kernel

def list_f : List ℕ := [5556, 5557, 6956, 6957, 15756, 17155, 43568, 43569]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_f : search (lookup 'f' data_f) 50 1 1001001001001998 (lookup 'f' data_f 1)
    (lookup 'f' data_f 1001001001001999) = list_f := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_g : DigitTable := ⟨0x12c012c012b012b012b012b012b012b012b012b012b012a0128012701260125012401230122012101200120011f011f011f011f011f011f011f011f011f011f011e011e011e011e011e011e011e011e011e011e011d011d011d011d011d011d011d011d011d011d011c011c011c011c011c011c011c011c011c011c011b011b011b011b011b011b011b011b011b011b011a011a011a011a011a011a011a011a011a011a01190119011901190119011901190119011901190118011801180118011801180118011801180117011501140113011201110110010f010e010d010b0108010601040102010000fe00fc00fa00f800f700f500f400f300f200f100f000ef00ee00ed00ec00ea00e900e800e700e600e500e400e300e200e100df00de00dd00dc00db00da00d900d800d700d600d400d300d200d100d000cf00ce00cd00cc00cb00c900c800c700c600c500c400c300c200c100c000be00bd00bc00bb00ba00b900b800b700b600b500b300b200b100b000af00ae00ad00ac00ab00aa00a800a700a600a500a400a300a200a100a000a0009f009f009f009f009f009f009f009f009f009e009c009b009a00990098009700960095009400940093009300930093009300930093009300930093009200920092009200920092009200920092009200910091009100910091009100910091009100910090009000900090009000900090009000900090008f008f008f008f008f008f008f008f008f008f008e008e008e008e008e008e008e008e008e008e008d008d008d008d008d008d008d008d008d008d008c008c008c008c008c008c008c008c008c008c008b008b008b008b008b008b008b008b008b008a0088008700860085008400830082008100800080007f007f007f007f007f007f007f007f007f007f007e007e007e007e007e007e007e007e007e007e007d007d007d007d007d007d007d007d007d007d007c007c007c007c007c007c007c007c007c007c007b007b007b007b007b007b007b007b007b007b007a007a007a007a007a007a007a007a007a007a00790079007900790079007900790079007900790078007800780078007800780078007800780078007700770077007700770077007700770077007600740073007200710070006f006e006d006c006c006b006b006b006b006b006b006b006b006b006b006a006a006a006a006a006a006a006a006a006a00690069006900690069006900690069006900690068006800680068006800680068006800680068006700670067006700670067006700670067006700660066006600660066006600660066006600660065006500650065006500650065006500650065006400640064006400640064006400640064006400630063006300630063006300630063006300620060005f005e005d005c005b005a00590058005800570057005700570057005700570057005700570056005600560056005600560056005600560056005500550055005500550055005500550055005500540054005400540054005400540054005400540053005300530053005300530053005300530053005200520052005200520052005200520052005200510051005100510051005100510051005100510050005000500050005000500050005000500050004f004f004f004f004f004f004f004f004f004e004c004b004a00490048004700460045004400440043004300430043004300430043004300430043004200420042004200420042004200420042004200410041004100410041004100410041004100410040004000400040004000400040004000400040003f003f003f003f003f003f003f003f003f003f003e003e003e003e003e003e003e003e003e003e003d003d003d003d003d003d003d003d003d003d003c003c003c003c003c003c003c003c003c003c003b003b003b003b003b003b003b003b003b003a0038003700360035003400330032003100300030002f002f002f002f002f002f002f002f002f002f002e002e002e002e002e002e002e002e002e002e002d002d002d002d002d002d002d002d002d002d002c002c002c002c002c002c002c002c002c002c002b002b002b002b002b002b002b002b002b002b002a002a002a002a002a002a002a002a002a002a00290029002900290029002900290029002900290028002800280028002800280028002800280028002700270027002700270027002700270027002600240023002200210020001f001e001d001c001c001b001b001b001b001b001b001b001b001b001b001a001a001a001a001a001a001a001a001a001a00190019001900190019001900190019001900190018001800180018001800180018001800180018001700170017001700170017001700170017001700160016001600160016001600160016001600160015001500150015001500150015001500150015001400140014001400140014001400140014001400130013001300130013001300130013001300120010000f000e000d000c000b000a0009000800080007000700070007000700070007000700070007000600060006000600060006000600060006000600050005000500050005000500050005000500050004000400040004000400040004000400040004000300030003000300030003000300030003000300020002000200020002000200020002000200020001000100010001000100010001000100010001000000000000000000000000000000000000,0x2d902d802d802d702d602d502d402d302d202d102d002d002d002d002d002d002d002d002d002d002d002cf02cf02ce02cd02cc02cb02ca02c902c802c702c602c602c502c402c302c202c102c002bf02be02bd02bd02bc02bb02ba02b902b802b702b602b502b402b402b302b202b102b002af02ae02ad02ac02ab02ab02aa02a902a802a702a602a502a402a302a202a202a102a0029f029e029d029c029b029a029902990298029702960295029402930292029102900290028f028e028d028c028b028a028902880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028802880288028702870286028502840283028202810280027f027f027f027f027f027f027f027f027f027f027f027e027e027d027c027b027a02790278027702760275027502740273027202710270026f026e026d026c026c026b026a02690268026702660265026402630263026202610260025f025e025d025c025b025a025a02590258025702560255025402530252025102510250024f024e024d024c024b024a02490248024802470246024502440243024202410240023f023f023e023d023c023b023a02390238023702360236023502340233023202310230022f022e022e022e022e022e022e022e022e022e022e022e022d022d022c022b022a02290228022702260225022402240223022202210220021f021e021d021c021b021b021a02190218021702160215021402130212021202110210020f020e020d020c020b020a02090209020802070206020502040203020202010200020001ff01fe01fd01fc01fb01fa01f901f801f701f701f601f501f401f301f201f101f001ef01ee01ee01ed01ec01eb01ea01e901e801e701e601e501e501e401e301e201e101e001df01de01dd01dd01dd01dd01dd01dd01dd01dd01dd01dd01dd01dc01dc01db01da01d901d801d701d601d501d401d301d301d201d101d001cf01ce01cd01cc01cb01ca01ca01c901c801c701c601c501c401c301c201c101c101c001bf01be01bd01bc01bb01ba01b901b801b801b701b601b501b401b301b201b101b001af01af01ae01ad01ac01ab01aa01a901a801a701a601a601a501a401a301a201a101a0019f019e019d019d019c019b019a01990198019701960195019401940193019201910190018f018e018d018c018c018c018c018c018c018c018c018c018c018c018b018b018a01890188018701860185018401830182018201810180017f017e017d017c017b017a017901790178017701760175017401730172017101700170016f016e016d016c016b016a01690168016701670166016501640163016201610160015f015e015e015d015c015b015a01590158015701560155015501540153015201510150014f014e014d014c014c014b014a01490148014701460145014401430143014201410140013f013e013d013c013b013b013b013b013b013b013b013b013b013b013b013a013a01390138013701360135013401330132013101310130012f012e012d012c012b012a01290128012801270126012501240123012201210120011f011f011e011d011c011b011a01190118011701160116011501140113011201110110010f010e010d010d010c010b010a0109010801070106010501040104010301020101010000ff00fe00fd00fc00fb00fb00fa00f900f800f700f600f500f400f300f200f200f100f000ef00ee00ed00ec00eb00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00e900e900e800e700e600e500e400e300e200e100e000e000df00de00dd00dc00db00da00d900d800d700d700d600d500d400d300d200d100d000cf00ce00ce00cd00cc00cb00ca00c900c800c700c600c500c500c400c300c200c100c000bf00be00bd00bc00bc00bb00ba00b900b800b700b600b500b400b300b300b200b100b000af00ae00ad00ac00ab00aa00aa00a900a800a700a600a500a400a300a200a100a100a0009f009e009d009c009b009a009900990099009900990099009900990099009900990098009800970096009500940093009200910090008f008f008e008d008c008b008a00890088008700860086008500840083008200810080007f007e007d007d007c007b007a00790078007700760075007400740073007200710070006f006e006d006c006b006b006a00690068006700660065006400630062006200610060005f005e005d005c005b005a005900590058005700560055005400530052005100500050004f004e004d004c004b004a004900480048004800480048004800480048004800480048004700470046004500440043004200410040003f003e003e003d003c003b003a00390038003700360035003500340033003200310030002f002e002d002c002c002b002a00290028002700260025002400230023002200210020001f001e001d001c001b001a001a00190018001700160015001400130012001100110010000f000e000d000c000b000a00090008000800070006000500040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_g : tableOK 'g' data_g := by decide +kernel

def list_g : List ℕ := [8888888888, 9486799989, 9486799990, 9486799991, 9486799992, 9486799993, 9486799994, 9486799995, 9486799996, 9486799997, 9486799998, 9498399989, 9498399990, 9498399991, 9498399992, 9498399993, 9498399994, 9498399995, 9498399996, 9498399997, 9498399998, 9882536171, 9882536172, 9986799989, 9986799990, 9986799991, 9986799992, 9986799993, 9986799994, 9986799995, 9986799996, 9986799997, 9986799998, 9998399989, 9998399990, 9998399991, 9998399992, 9998399993, 9998399994, 9998399995, 9998399996, 9998399997, 9998399998, 18888888888, 19486799989, 19486799990, 19486799991, 19486799992, 19486799993, 19486799994, 19486799995, 19486799996, 19486799997, 19486799998, 19498399989, 19498399990, 19498399991, 19498399992, 19498399993, 19498399994, 19498399995, 19498399996, 19498399997, 19498399998, 19882536171, 19882536172, 19986799989, 19986799990, 19986799991, 19986799992, 19986799993, 19986799994, 19986799995, 19986799996, 19986799997, 19986799998, 19998399989, 19998399990, 19998399991, 19998399992, 19998399993, 19998399994, 19998399995, 19998399996, 19998399997, 19998399998, 28888888888, 29486799989, 29486799990, 29486799991, 29486799992, 29486799993, 29486799994, 29486799995, 29486799996, 29486799997, 29486799998, 29498399989, 29498399990, 29498399991, 29498399992, 29498399993, 29498399994, 29498399995, 29498399996, 29498399997, 29498399998, 29882536171, 29882536172, 29986799989, 29986799990, 29986799991, 29986799992, 29986799993, 29986799994, 29986799995, 29986799996, 29986799997, 29986799998, 29998399989, 29998399990, 29998399991, 29998399992, 29998399993, 29998399994, 29998399995, 29998399996, 29998399997, 29998399998, 38888888888, 39486799989, 39486799990, 39486799991, 39486799992, 39486799993, 39486799994, 39486799995, 39486799996, 39486799997, 39486799998, 39498399989, 39498399990, 39498399991, 39498399992, 39498399993, 39498399994, 39498399995, 39498399996, 39498399997, 39498399998, 39882536171, 39882536172, 39986799989, 39986799990, 39986799991, 39986799992, 39986799993, 39986799994, 39986799995, 39986799996, 39986799997, 39986799998, 39998399989, 39998399990, 39998399991, 39998399992, 39998399993, 39998399994, 39998399995, 39998399996, 39998399997, 39998399998, 48888888888, 49486799989, 49486799990, 49486799991, 49486799992, 49486799993, 49486799994, 49486799995, 49486799996, 49486799997, 49486799998, 49498399989, 49498399990, 49498399991, 49498399992, 49498399993, 49498399994, 49498399995, 49498399996, 49498399997, 49498399998, 49882536171, 49882536172, 49986799989, 49986799990, 49986799991, 49986799992, 49986799993, 49986799994, 49986799995, 49986799996, 49986799997, 49986799998, 49998399989, 49998399990, 49998399991, 49998399992, 49998399993, 49998399994, 49998399995, 49998399996, 49998399997, 49998399998, 58888888888, 59486799989, 59486799990, 59486799991, 59486799992, 59486799993, 59486799994, 59486799995, 59486799996, 59486799997, 59486799998, 59498399989, 59498399990, 59498399991, 59498399992, 59498399993, 59498399994, 59498399995, 59498399996, 59498399997, 59498399998, 59882536171, 59882536172, 59986799989, 59986799990, 59986799991, 59986799992, 59986799993, 59986799994, 59986799995, 59986799996, 59986799997, 59986799998, 59998399989, 59998399990, 59998399991, 59998399992, 59998399993, 59998399994, 59998399995, 59998399996, 59998399997, 59998399998, 68888888888, 69486799989, 69486799990, 69486799991, 69486799992, 69486799993, 69486799994, 69486799995, 69486799996, 69486799997, 69486799998, 69498399989, 69498399990, 69498399991, 69498399992, 69498399993, 69498399994, 69498399995, 69498399996, 69498399997, 69498399998, 69882536171, 69882536172, 69986799989, 69986799990, 69986799991, 69986799992, 69986799993, 69986799994, 69986799995, 69986799996, 69986799997, 69986799998, 69998399989, 69998399990, 69998399991, 69998399992, 69998399993, 69998399994, 69998399995, 69998399996, 69998399997, 69998399998, 78888888888, 79486799989, 79486799990, 79486799991, 79486799992, 79486799993, 79486799994, 79486799995, 79486799996, 79486799997, 79486799998, 79498399989, 79498399990, 79498399991, 79498399992, 79498399993, 79498399994, 79498399995, 79498399996, 79498399997, 79498399998, 79882536171, 79882536172, 79986799989, 79986799990, 79986799991, 79986799992, 79986799993, 79986799994, 79986799995, 79986799996, 79986799997, 79986799998, 79998399989, 79998399990, 79998399991, 79998399992, 79998399993, 79998399994, 79998399995, 79998399996, 79998399997, 79998399998]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_g : search (lookup 'g' data_g) 50 1 1001001001001998 (lookup 'g' data_g 1)
    (lookup 'g' data_g 1001001001001999) = list_g := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_h : DigitTable := ⟨0x5dc05db05d905d805d705d605d505d305d205d105d005ce05cb05c905c705c505c305c005be05bc05ba05b905b705b605b505b405b305b105b005af05ae05ad05ab05aa05a905a805a705a505a405a305a205a1059f059e059d059c059b059905980597059605950593059205910590058f058d058c058b058a0588058505830581057f057d057a057805760574057305710570056f056e056d056b056a05690568056705650564056305620561055f055e055d055c055b055905580557055605550553055205510550054e054b05490547054505430540053e053c053a053705330530052d052a052705230520051d051a0518051505130511050f050d050a050805060504050204ff04fd04fb04f904f704f404f204f004ee04ec04e904e704e504e304e104de04dc04da04d804d604d304d104cf04cd04cb04c804c604c404c204bf04bb04b804b504b204af04ab04a804a504a204a0049d049b04990497049504920490048e048c048a0487048504830481047f047c047a0478047604740471046f046d046b04690466046404620460045f045d045c045b045a045904570456045504540452044f044d044b04490447044404420440043e043d043b043a04390438043704350434043304320431042f042e042d042c042b042904280427042604250423042204210420041f041d041c041b041a04190417041604150414041304110410040f040e040c0409040704050403040103fe03fc03fa03f803f703f503f403f303f203f103ef03ee03ed03ec03eb03e903e803e703e603e503e303e203e103e003df03dd03dc03db03da03d903d703d603d503d403d303d103d003cf03ce03cd03cb03ca03c903c803c603c303c103bf03bd03bb03b803b603b403b203b103af03ae03ad03ac03ab03a903a803a703a603a503a303a203a103a0039f039d039c039b039a03990397039603950394039303910390038f038e038d038b038a03890388038703850384038303820380037d037b03790377037503720370036e036c036b036903680367036603650363036203610360035f035d035c035b035a03590357035603550354035303510350034f034e034d034b034a03490348034703450344034303420341033f033e033d033c033a0337033503330331032f032c032a0328032603250323032203210320031f031d031c031b031a03190317031603150314031303110310030f030e030d030b030a0309030803070305030403030302030102ff02fe02fd02fc02fb02f902f802f702f602f402f102ef02ed02eb02e902e602e402e202e002df02dd02dc02db02da02d902d702d602d502d402d302d102d002cf02ce02cd02cb02ca02c902c802c702c502c402c302c202c102bf02be02bd02bc02bb02b902b802b702b602b502b302b202b102b002ae02ab02a902a702a502a302a0029e029c029a02990297029602950294029302910290028f028e028d028b028a02890288028702850284028302820281027f027e027d027c027b027902780277027602750273027202710270026f026d026c026b026a0268026502630261025f025d025a025802560254025302510250024f024e024d024b024a02490248024702450244024302420241023f023e023d023c023b023902380237023602350233023202310230022e022b02290227022502230220021e021c021a021702130210020d020a02070203020001fd01fa01f801f501f301f101ef01ed01ea01e801e601e401e201df01dd01db01d901d701d401d201d001ce01cc01c901c701c501c301c101be01bc01ba01b801b601b301b101af01ad01ab01a801a601a401a2019f019b019801950192018f018b0188018501820180017d017b01790177017501720170016e016c016a0167016501630161015f015c015a0158015601540151014f014d014b01490146014401420140013f013d013c013b013a013901370136013501340132012f012d012b01290127012401220120011e011d011b011a01190118011701150114011301120111010f010e010d010c010b01090108010701060105010301020101010000ff00fd00fc00fb00fa00f900f700f600f500f400f300f100f000ef00ee00ec00e900e700e500e300e100de00dc00da00d800d700d500d400d300d200d100cf00ce00cd00cc00cb00c900c800c700c600c500c300c200c100c000bf00bd00bc00bb00ba00b900b700b600b500b400b300b100b000af00ae00ad00ab00aa00a900a800a600a300a1009f009d009b00980096009400920091008f008e008d008c008b008900880087008600850083008200810080007f007d007c007b007a00790077007600750074007300710070006f006e006d006b006a00690068006700650064006300620060005d005b00590057005500520050004e004c004b004900480047004600450043004200410040003f003d003c003b003a00390037003600350034003300310030002f002e002d002b002a00290028002800270027002700270027002600260026002600250023002200210020001f001d001c001b001a001a0019001900190019001900180018001800180018001700170017001700170016001600160016001600150015001500150015001400140014001400140013001300130013001300120012001200120011000f000e000d000c000b0009000800070006000600050005000500050005000400040004000400040003000300030003000300020002000200020002000100010001000100010000000000000000,0x40004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040003f003f003e003d003c003b003b003a0039003800380038003800380038003800380038003800380037003700360035003400330033003200310030002f002f002e002d002c002b002b002a002900280027002700260025002400230023002200210020001f001f001e001d001c001b001b001a0019001800180018001800180018001800180018001800180017001700160015001400130013001200110010000f000f000e000d000c000b000b000a000900080007000700060005000400030003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_h : tableOK 'h' data_h := by decide +kernel

def list_h : List ℕ := [243, 244, 245, 246, 247, 248]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_h : search (lookup 'h' data_h) 50 1 1001001001001998 (lookup 'h' data_h 1)
    (lookup 'h' data_h 1001001001001999) = list_h := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_i : DigitTable := ⟨0x51e051b0518051605130510050e050c050a050805060503050004fe04fb04f804f604f404f204f004ee04ec04ea04e904e704e504e404e304e204e104e004dd04da04d804d504d204d004ce04cc04ca04c804c504c204c004bd04ba04b804b604b404b204b004ae04ac04ab04a904a704a604a504a404a304a2049f049c049a0497049404920490048e048c048a048804860485048304810480047f047e047d047c047a047804770475047304720470046f046e046d046b04690468046604640463046204610460045f045c0459045704540451044f044d044b0449044704440441043f043c04390437043504330431042f042d042b042a0428042604250424042304220421041e041b0419041604130411040f040d040b040904060403040103fe03fb03f903f703f503f303f103ef03ed03ec03ea03e803e703e603e503e403e303e003dd03db03d803d503d303d103cf03cd03cb03c903c703c603c403c203c103c003bf03be03bd03bb03b903b803b603b403b303b103b003af03ae03ac03aa03a903a703a503a403a303a203a103a0039e039c039b03990397039603950394039303920390038e038d038b0389038803870386038503840383038203820381038003800380038003800380037e037c037b03790377037603750374037303720370036e036d036b0369036803670366036503640363036203620361036003600360036003600360035e035c035b0359035703560355035403530352035103500350034f034e034e034e034e034e034e034d034c034c034b034a034a034903490349034903480347034703460345034503450345034503450342033f033d033a0337033503330331032f032d032a032703250322031f031d031b031903170315031303110310030e030c030b030a0309030803070304030102ff02fc02f902f702f502f302f102ef02ec02e902e702e402e102df02dd02db02d902d702d502d302d202d002ce02cd02cc02cb02ca02c902c602c302c102be02bb02b902b702b502b302b102af02ad02ac02aa02a802a702a602a502a402a302a1029f029e029c029a0299029702960295029402920290028f028d028b028a028902880287028602830280027e027b02780276027402720270026e026b0268026602630260025e025c025a02580256025402520251024f024d024c024b024a02490248024502420240023d023a02380236023402320230022d022a0228022502220220021e021c021a02180216021402130211020f020e020d020c020b020a02070204020201ff01fc01fa01f801f601f401f201f001ee01ed01eb01e901e801e701e601e501e401e201e001df01dd01db01da01d801d701d601d501d301d101d001ce01cc01cb01ca01c901c801c701c501c301c201c001be01bd01bc01bb01ba01b901b701b501b401b201b001af01ae01ad01ac01ab01aa01a901a901a801a701a701a701a701a701a701a501a301a201a0019e019d019c019b019a019901970195019401920190018f018e018d018c018b018a0189018901880187018701870187018701870185018301820180017e017d017c017b017a017901780177017701760175017501750175017501750174017301730172017101710170017001700170016f016e016e016d016c016c016c016c016c016c016a0168016701650163016201610160015f015e015c015a01590157015501540153015201510150014f014e014e014d014c014c014c014c014c014c014a0148014701450143014201410140013f013e013c013a01390137013501340133013201310130012f012e012e012d012c012c012c012c012c012c012a0128012701250123012201210120011f011e011d011c011c011b011a011a011a011a011a011a01190118011801170116011601150115011501150114011301130112011101110111011101110111010f010d010c010a010801070106010501040103010100ff00fe00fc00fa00f900f800f700f600f500f400f300f300f200f100f100f100f100f100f100ef00ed00ec00ea00e800e700e600e500e400e300e100df00de00dc00da00d900d800d700d600d500d400d300d300d200d100d100d100d100d100d100cf00cd00cc00ca00c800c700c600c500c400c300c200c100c100c000bf00bf00bf00bf00bf00bf00be00bd00bd00bc00bb00bb00ba00ba00ba00ba00b900b800b800b700b600b600b600b600b600b600b400b200b100af00ad00ac00ab00aa00a900a800a600a400a300a1009f009e009d009c009b009a0099009800980097009600960096009600960096009400920091008f008d008c008b008a008900880086008400830081007f007e007d007c007b007a0079007800780077007600760076007600760076007400720071006f006d006c006b006a006900680067006600660065006400640064006400640064006300620062006100600060005f005f005f005f005e005d005d005c005b005b005b005b005b005b0059005700560054005200510050004f004e004d004b00490048004600440043004200410040003f003e003d003d003c003b003b003b003b003b003b0039003700360034003200310030002f002e002d002b00290028002600240023002200210020001f001e001d001d001c001b001b001b001b001b001b0019001700160014001200110010000f000e000d000c000b000b000a00090009000900090009000900080007000700060005000500040004000400040003000200020001000000000000000000000000,0xae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ad00ad00ad00ac00ab00aa00a900a800a800a800a800a800a800a800a800a800a800a800a800a800a800a800a800a800a800a800a800a800a800a800a700a700a700a600a500a400a300a200a200a200a200a200a200a200a200a200a200a200a200a200a100a100a100a0009f009e009d009c009c009c009b009b009b009a009a0099009800970097009700960096009600950094009300920091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009100910091009000900090008f008e008d008c008b008b008b008b008b008b008b008b008b008b008b008b008b008b008b008b008b008b008b008b008b008b008b008a008a008a008900880087008600850085008500850085008500850085008500850085008500850084008400840083008200810080007f007f007f007e007e007e007d007d007c007b007a007a007a007900790079007800770076007500740074007400740074007400740074007400740074007400740074007400740074007400740074007400740074007300730073007200710070006f006e006e006e006e006e006e006e006e006e006e006e006e006e006e006e006e006e006e006e006e006e006e006e006d006d006d006c006b006a00690068006800680068006800680068006800680068006800680068006700670067006600650064006300620062006200610061006100600060005f005e005d005d005d005c005c005c005b005a0059005800570057005700570057005700570057005700570057005700570057005700570057005700570057005700570057005600560056005500540053005200510051005100510051005100510051005100510051005100510051005100510051005100510051005100510051005000500050004f004e004d004c004b004b004b004b004b004b004b004b004b004b004b004b004b004a004a004a00490048004700460045004500450044004400440043004300420041004000400040003f003f003f003e003d003c003b003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003900390039003800370036003500340034003400340034003400340034003400340034003400340034003400340034003400340034003400340034003300330033003200310030002f002e002e002e002e002e002e002e002e002e002e002e002e002e002d002d002d002c002b002a0029002800280028002700270027002600260025002400230023002300220022002200210020001f001e001d001d001d001d001d001d001d001d001d001d001d001d001d001d001d001d001d001d001d001d001d001d001d001c001c001c001b001a001900180017001700170017001700170017001700170017001700170017001700170017001700170017001700170017001700160016001600150014001300120011001100110011001100110011001100110011001100110011001000100010000f000e000d000c000b000b000b000a000a000a000900090008000700060006000600050005000500040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_i : tableOK 'i' data_i := by decide +kernel

def list_i : List ℕ := [559]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_i : search (lookup 'i' data_i) 50 1 1001001001001998 (lookup 'i' data_i 1)
    (lookup 'i' data_i 1001001001001999) = list_i := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_j : DigitTable := data_a
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_j : tableOK 'j' data_j := by decide +kernel

def list_j : List ℕ := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_j : search (lookup 'j' data_j) 50 1 1001001001001998 (lookup 'j' data_j 1)
    (lookup 'j' data_j 1001001001001999) = list_j := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_k : DigitTable := data_a
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_k : tableOK 'k' data_k := by decide +kernel

def list_k : List ℕ := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_k : search (lookup 'k' data_k) 50 1 1001001001001998 (lookup 'k' data_k 1)
    (lookup 'k' data_k 1001001001001999) = list_k := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_l : DigitTable := ⟨0x1400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400130012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120012001200120011001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010000f000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000d000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000b000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a00090008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080007000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000600060006000500040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400030002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020001000000000000000000000000000000000000000000000000,0x3d403d303d203d103d003cf03ce03cd03cc03cb03ca03c903c803c703c603c503c403c303c203c103c003bf03be03bd03bc03bb03ba03b903b803b703b603b503b403b303b203b103b003af03ae03ad03ac03ab03aa03a903a803a703a603a503a403a303a203a103a0039f039e039d039c039b039a0399039803970396039503940393039203910390038f038e038d038c038b038a0389038803870386038503840383038203810380037f037e037d037d037d037c037b037a0379037803770376037503740373037203710370036f036e036d036c036b036a0369036803670366036503640363036203610360035f035e035d035c035b035a0359035803570356035503540353035203510350034f034e034d034c034b034a0349034803470346034503440343034203410340033f033e033d033c033b033a0339033803370336033503340333033203310330032f032e032d032c032b032a0329032803270326032503240323032203210320031f031e031d031c031b031b031b031a0319031803170316031503140313031203110310030f030e030d030c030b030a030903080307030603050304030303020301030002ff02fe02fd02fc02fb02fa02f902f802f702f602f502f402f302f202f102f002ef02ee02ed02ec02eb02ea02e902e802e702e602e502e402e302e202e102e002df02de02dd02dc02db02da02d902d802d702d602d502d402d302d202d102d002cf02ce02cd02cc02cb02ca02c902c802c702c602c502c402c302c202c102c002bf02be02bd02bc02bb02ba02b902b902b902b802b702b602b502b402b302b202b102b002af02ae02ad02ac02ab02aa02a902a802a702a602a502a402a302a202a102a0029f029e029d029c029b029a0299029802970296029502940293029202910290028f028e028d028c028b028a0289028802870286028502840283028202810280027f027e027d027c027b027a0279027802770276027502740273027202710270026f026e026d026c026b026a0269026802670266026502640263026202610260025f025e025d025c025b025a025902580257025702570256025502540253025202510250024f024e024d024c024b024a0249024802470246024502440243024202410240023f023e023d023c023b023a0239023802370236023502340233023202310230022f022e022d022c022b022a0229022802270226022502240223022202210220021f021e021d021c021b021a0219021802170216021502140213021202110210020f020e020d020c020b020a020902080207020602050204020302020201020001ff01fe01fd01fc01fb01fa01f901f801f701f601f501f501f501f401f301f201f101f001ef01ee01ed01ec01eb01ea01e901e801e701e601e501e401e301e201e101e001df01de01dd01dc01db01da01d901d801d701d601d501d401d301d201d101d001cf01ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c201c101c001bf01be01bd01bc01bb01ba01b901b801b701b601b501b401b301b201b101b001af01ae01ad01ac01ab01aa01a901a801a701a601a501a401a301a201a101a0019f019e019d019c019b019a019901980197019601950194019301930193019201910190018f018e018d018c018b018a0189018801870186018501840183018201810180017f017e017d017c017b017a0179017801770176017501740173017201710170016f016e016d016c016b016a0169016801670166016501640163016201610160015f015e015d015c015b015a0159015801570156015501540153015201510150014f014e014d014c014b014a0149014801470146014501440143014201410140013f013e013d013c013b013a013901380137013601350134013301320131013101310130012f012e012d012c012b012a0129012801270126012501240123012201210120011f011e011d011c011b011a0119011801170116011501140113011201110110010f010e010d010c010b010a010901080107010601050104010301020101010000ff00fe00fd00fc00fb00fa00f900f800f700f600f500f400f300f200f100f000ef00ee00ed00ec00eb00ea00e900e800e700e600e500e400e300e200e100e000df00de00dd00dc00db00da00d900d800d700d600d500d400d300d200d100d000cf00cf00cf00ce00cd00cc00cb00ca00c900c800c700c600c500c400c300c200c100c000bf00be00bd00bc00bb00ba00b900b800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a400a300a200a100a0009f009e009d009c009b009a0099009800970096009500940093009200910090008f008e008d008c008b008a0089008800870086008500840083008200810080007f007e007d007c007b007a0079007800770076007500740073007200710070006f006e006d006d006d006c006b006a0069006800670066006500640063006200610060005f005e005d005c005b005a0059005800570056005500540053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000b000b000a0009000800070006000500040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_l : tableOK 'l' data_l := by decide +kernel

def list_l : List ℕ := [1921566, 1921567]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_l : search (lookup 'l' data_l) 50 1 1001001001001998 (lookup 'l' data_l 1)
    (lookup 'l' data_l 1001001001001999) = list_l := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_m : DigitTable := data_a
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_m : tableOK 'm' data_m := by decide +kernel

def list_m : List ℕ := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_m : search (lookup 'm' data_m) 50 1 1001001001001998 (lookup 'm' data_m 1)
    (lookup 'm' data_m 1001001001001999) = list_m := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_n : DigitTable := ⟨0x884087d08780872086d08680863085e08590853084e084908460842083f083c083908360833082f082c08260822081d081908150811080d08090804080007fb07f807f407f107ee07eb07e807e507e107de07d907d607d207cf07cc07c907c607c307bf07bc07b707b407b007ad07aa07a707a407a1079d079a07950792078e078b078807850782077f077b07780772076e076907650761075d075907550750074c07460742073d073907350731072d072a07260722071d071a071607130710070d070a07070703070006fb06f806f406f106ee06eb06e806e506e106de06db06da06d806d706d606d506d406d306d106d006cc06ca06c706c506c306c106bf06bd06ba06b806b506b406b206b106b006af06ae06ad06ab06aa06a706a606a406a306a206a106a0069f069d069c06990698069606950694069306920691068f068e068b068a06880687068606850684068306810680067c067a0677067506730671066f066d066a066806640662065f065d065b06590657065606540652064f064e064c064b064a06490648064706450644063e063a06350631062d062906250621061c061806140612060f060d060b0609060706050602060005fb05f805f405f105ee05eb05e805e505e105de05da05d805d505d305d105cf05cd05cb05c805c605c205c005bd05bb05b905b705b505b305b005ae05aa05a805a505a305a1059f059d059b0598059605920590058d058b05890587058505830580057e057905760572056f056c056905660563055f055c055705540550054d054a054705440542053f053c0538053605330531052f052d052b052905260524051f051c051805150512050f050c05090505050204ff04fe04fc04fb04fa04f904f804f704f504f404f004ee04eb04e904e704e504e304e104de04dc04d904d804d604d504d404d304d204d104cf04ce04cb04ca04c804c704c604c504c404c304c104c004bd04bc04ba04b904b804b704b604b504b304b204af04ae04ac04ab04aa04a904a804a704a504a404a0049e049b04990497049504930491048e048c0488048604830481047f047d047b047a04780476047304720470046f046e046d046c046b0469046804630460045c0459045604530450044d04490446044304420440043f043e043d043c043b0439043804340432042f042d042b04290427042504220420041d041c041a0419041804170416041504130412040f040e040c040b040a040904080407040504040401040003fe03fd03fc03fb03fa03f903f703f603f303f203f003ef03ee03ed03ec03eb03e903e803e403e203df03dd03db03d903d703d503d203d003cc03ca03c703c503c303c103bf03be03bc03ba03b703b603b403b303b203b103b003af03ad03ac03a703a403a0039d039a039703940391038d038a0387038603840383038203810380037f037d037c0378037603730371036f036d036b03690366036403610360035e035d035c035b035a035903570356035303520350034f034e034d034c034b0349034803450344034203410340033f033e033d033b033a0337033603340333033203310330032f032d032c0328032603230321031f031d031b0319031603140310030e030b03090307030503030302030002fe02fb02fa02f802f702f602f502f402f302f102f002eb02e802e402e102de02db02d802d502d102ce02cb02ca02c802c702c602c502c402c302c102c002bc02ba02b702b502b302b102af02ad02aa02a802a502a402a202a102a0029f029e029d029b029a0297029602940293029202910290028f028d028c02890288028602850284028302820281027f027e027b027a02780277027602750274027302710270026c026a0267026502630261025f025d025a025802540252024f024d024b02490247024602440242023f023e023c023b023a02390238023702350234022f022c022802250222021f021c021902150212020f020e020c020b020a02090208020702050204020001fe01fb01f901f701f501f301f101ee01ec01e901e801e601e501e401e301e201e101df01de01db01da01d801d701d601d501d401d301d101d001cd01cc01ca01c901c801c701c601c501c301c201bf01be01bc01bb01ba01b901b801b701b501b401b001ae01ab01a901a701a501a301a1019e019c0198019601930191018f018d018b018a01880186018301820180017f017e017d017c017b017901780172016e016901650161015d015901550150014c0148014601430141013f013d013b013901360134012f012c012801250122011f011c011901150112010e010c0109010701050103010100ff00fc00fa00f600f400f100ef00ed00eb00e900e700e400e200de00dc00d900d700d500d300d100cf00cc00ca00c600c400c100bf00bd00bb00b900b700b400b200ad00aa00a600a300a0009d009a009700930090008b008800840081007e007b0078007600730070006c006a0067006500630061005f005d005a005800540052004f004d004b00490047004500420040003e003e003d003d003d003d003d003d003c003c00390038003600350034003300320031002f002e002c002c002b002b002b002b002b002b002a002a0028002800270027002700270027002700260026002400240023002300230023002300230022002200200020001f001f001f001f001f001f001e001e001b001a00180017001600150014001300110010000d000c000a00090008000700060006000500040002000200010001000100010001000100000000,0x2b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002a002a00290028002700260025002500240024002400240024002400240024002400240024002400230023002200210020001f001e001e001d001d001c001c001b001a00190018001700170016001600150015001400130012001100100010000f000f000e000e000d000c000b000a000900090008000800080008000800080008000800080008000800080008000800080008000800080007000700070007000600060005000400030002000100010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_n : tableOK 'n' data_n := by decide +kernel

def list_n : List ℕ := [1, 29, 31, 108, 109]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_n : search (lookup 'n' data_n) 50 1 1001001001001998 (lookup 'n' data_n 1)
    (lookup 'n' data_n 1001001001001999) = list_n := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_o : DigitTable := ⟨0x2a802a802a802a802a802a802a702a702a602a502a502a502a502a502a502a502a402a402a302a202a202a202a202a202a202a202a102a102a0029f029f029f029f029f029f029f029e029e029d029c029c029c029c029c029c029c029b029b029a029902990298029702960295029402920291028f028d028c028c028c028c028c028c028b028b028a0289028902890289028902890289028802880287028602860286028602860286028602850285028502850285028502850285028502850284028402830282028202820282028202820282028102810280027f027f027f027f027f027f027f027e027e027d027c027c027c027c027c027c027c027b027b027a0279027902790279027902790279027802780277027602760276027602760276027602750275027402730273027202710270026f026e026c026b0269026702660266026602660266026602650265026402630263026302630263026302630262026202610260026002600260026002600260025f025f025f025f025f025f025f025f025f025f025e025e025d025c025c025c025c025c025c025c025b025b025a0259025902590259025902590259025802580257025602560256025602560256025602550255025402530253025302530253025302530252025202510250025002500250025002500250024f024f024e024d024d024c024b024a024902480246024502430241024002400240024002400240023f023f023e023d023d023d023d023d023d023d023c023c023b023a023a023a023a023a023a023a0239023902390239023902390239023902390239023802380237023602360236023602360236023602350235023402330233023302330233023302330232023202310230023002300230023002300230022f022f022e022d022d022d022d022d022d022d022c022c022b022a022a022a022a022a022a022a02290229022802270227022602250224022302220220021f021d021b021a021a021a021a021a021a0219021902180217021702170217021702170217021602160215021402140214021402140214021402130213021302130213021302130213021302130212021202110210021002100210021002100210020f020f020e020d020d020d020d020d020d020d020c020c020b020a020a020a020a020a020a020a0209020902080207020702070207020702070207020602060205020402040204020402040204020402030203020202010201020001ff01fe01fd01fc01fa01f901f701f501f401f401f401f401f401f401f301f301f201f101f101f101f101f101f101f101f001f001ef01ee01ee01ee01ee01ee01ee01ee01ed01ed01ed01ed01ed01ed01ed01ed01ed01ed01ec01ec01eb01ea01ea01e901e801e701e601e501e301e201e001de01dd01dc01db01da01d901d801d601d501d301d101d001cf01ce01cd01cc01cb01c901c801c601c401c301c201c101c001bf01be01bc01bb01b901b701b601b501b401b301b201b101af01ae01ac01aa01a901a701a501a301a1019f019c019a01970194019201910190018f018e018d018b018a01880186018501840183018201810180017e017d017b017901780177017601750174017301710170016f016e016d016c016b016a016901680166016501630161016001600160016001600160015f015f015e015d015d015d015d015d015d015d015c015c015b015a015a015a015a015a015a015a01590159015801570157015701570157015701570156015601550154015401540154015401540154015301530152015101510150014f014e014d014c014a014901470145014401440144014401440144014301430142014101410141014101410141014101400140013f013e013e013e013e013e013e013e013d013d013d013d013d013d013d013d013d013d013c013c013b013a013a01390138013701360135013301320130012e012d012c012b012a0129012801260125012301210120011f011e011d011c011b01190118011601140113011201110110010f010e010c010b0109010701060105010401030102010100ff00fe00fc00fa00f900f700f500f300f100ef00ec00ea00e700e400e200e100e000df00de00dd00db00da00d800d600d500d400d300d200d100d000ce00cd00cb00c900c800c700c600c500c400c300c100c000bf00be00bd00bc00bb00ba00b900b800b600b500b300b100b000af00ae00ad00ac00ab00a900a800a600a400a300a200a100a0009f009e009c009b00990097009600950094009300920091008f008e008c008a00890088008700860085008400820081007f007d007c007b007a0079007800770075007400720070006f006d006b00690067006500620060005d005a00580057005600550054005300510050004e004c004b004a0049004800470046004400430041003f003e003d003c003b003a003900370036003500340033003200310030002f002e002c002b0029002700260026002600260026002600250025002400230023002300230023002300230022002200210020002000200020002000200020001f001f001e001d001d001d001d001d001d001d001c001c001b001a001a001a001a001a001a001a00190019001800170017001600150014001300120010000f000d000b000a000a000a000a000a000a00090009000800070007000700070007000700070006000600050004000400040004000400040004000300030003000300030003000300030003000300020002000100000000,0x1c701c601c501c401c301c201c201c101c101c101c001bf01be01bd01bc01bb01bb01ba01ba01ba01b901b801b701b601b501b401b401b301b301b301b201b101b001af01ae01ad01ad01ac01ac01ac01ab01aa01a901a801a701a601a601a501a501a501a401a401a401a401a401a401a401a401a401a401a401a301a201a101a0019f019f019e019e019e019d019c019b019a01990198019801970197019701960195019401930192019101910190018f018e018d018c018b018a0189018801880187018701870186018501840183018201810181018001800180017f017e017d017c017b017a017a017901790179017801770176017501740173017301720172017201710170016f016e016d016c016c016b016b016b016a01690168016701660165016501640164016401630163016301630163016301630163016301630163016201610160015f015e015e015d015d015d015c015b015a01590158015701570156015601560155015401530152015101500150014f014e014d014c014b014a01490148014701470146014601460145014401430142014101400140013f013f013f013e013d013c013b013a0139013901380138013801370136013501340133013201320131013101310130012f012e012d012c012b012b012a012a012a01290128012701260125012401240123012301230122012201220122012201220122012201220122012201210120011f011e011d011d011c011c011c011b011a0119011801170116011601150115011501140113011201110110010f010f010e010d010c010b010a010901080107010601060105010501050104010301020101010000ff00ff00fe00fe00fe00fd00fc00fb00fa00f900f800f800f700f700f700f600f500f400f300f200f100f100f000f000f000ef00ee00ed00ec00eb00ea00ea00e900e900e900e800e700e600e500e400e300e300e200e200e200e100e100e100e100e100e100e100e100e100e100e100e000df00de00dd00dc00dc00db00db00db00da00d900d800d700d600d500d500d400d400d400d300d200d100d000cf00ce00ce00cd00cc00cb00ca00c900c800c700c600c500c500c400c400c400c300c200c100c000bf00be00be00bd00bd00bd00bc00bb00ba00b900b800b700b700b600b600b600b500b400b300b200b100b000b000af00af00af00ae00ad00ac00ab00aa00a900a900a800a800a800a700a600a500a400a300a200a200a100a100a100a000a000a000a000a000a000a000a000a000a000a0009f009e009d009c009b009b009a009a009a0099009800970096009500940094009300930093009200910090008f008e008d008d008c008b008a00890088008700860085008400840083008300830082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200820082008200810080007f007e007d007d007c007c007c007b007a0079007800770076007600750075007500740073007200710070006f006f006e006e006e006d006c006b006a0069006800680067006700670066006500640063006200610061006000600060005f005f005f005f005f005f005f005f005f005f005f005e005d005c005b005a005a005900590059005800570056005500540053005300520052005200510050004f004e004d004c004c004b004a004900480047004600450044004300430042004200420041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410041004100410040003f003e003d003c003c003b003b003b003a0039003800370036003500350034003400340033003200310030002f002e002e002d002d002d002c002b002a00290028002700270026002600260025002400230022002100200020001f001f001f001e001e001e001e001e001e001e001e001e001e001e001d001c001b001a0019001900180018001800170016001500140013001200120011001100110010000f000e000d000c000b000b000a0009000800070006000500040003000200020001000100010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_o : tableOK 'o' data_o := by decide +kernel

def list_o : List ℕ := [1, 2, 249, 250, 251, 1174]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_o : search (lookup 'o' data_o) 50 1 1001001001001998 (lookup 'o' data_o 1)
    (lookup 'o' data_o 1001001001001999) = list_o := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_p : DigitTable := data_a
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_p : tableOK 'p' data_p := by decide +kernel

def list_p : List ℕ := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_p : search (lookup 'p' data_p) 50 1 1001001001001998 (lookup 'p' data_p 1)
    (lookup 'p' data_p 1001001001001999) = list_p := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_q : DigitTable := data_a
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_q : tableOK 'q' data_q := by decide +kernel

def list_q : List ℕ := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_q : search (lookup 'q' data_q) 50 1 1001001001001998 (lookup 'q' data_q 1)
    (lookup 'q' data_q 1001001001001999) = list_q := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_r : DigitTable := ⟨0x5dc05db05da05d905d805d705d505d305d205d105d005cf05ce05cd05cc05cb05c905c705c605c505c405c305c205c105c005bf05bd05bb05ba05b905b805b705b605b505b405b305b105af05ae05ad05ac05ab05aa05a905a805a705a505a305a205a105a0059e059c059a0598059605930590058e058c058a05880586058405820580057d057a0578057605740573057205710570056f056d056b056a05690568056705660565056405630561055f055e055d055c055b055a05590558055705550553055205510550054f054e054d054c054b054905470546054505440543054205410540053f053d053b053a05390538053705360535053405330531052f052e052d052c052b052a05290528052705250523052205210520051f051e051d051c051b0519051705160515051405120510050e050c050a050705040502050004fe04fc04fa04f804f604f404f104ee04ec04ea04e804e704e604e504e404e304e104df04de04dd04dc04db04da04d904d804d704d504d304d204d104d004cf04ce04cd04cc04cb04c904c704c604c504c404c304c204c104c004bf04bd04bb04ba04b904b804b704b604b504b404b304b104af04ae04ad04ac04ab04aa04a904a804a704a504a304a204a104a0049f049e049d049c049b049904970496049504940493049204910490048f048d048b048a048904880486048404820480047e047b04780476047404720470046e046c046a0468046504620460045e045c045b045a04590458045704550453045204510450044f044e044d044c044b044904470446044504440443044204410440043f043d043b043a04390438043704360435043404330431042f042e042d042c042b042a04290428042704250423042204210420041f041e041d041c041b041904170416041504140413041204110410040f040d040b040a0409040804070406040504040403040103ff03fe03fd03fc03fa03f803f603f403f203ef03ec03ea03e803e603e403e203e003de03dc03d903d603d403d203d003cf03ce03cd03cc03cb03c903c703c603c503c403c303c203c103c003bf03bd03bb03ba03b903b803b703b603b503b403b303b103af03ae03ad03ac03ab03aa03a903a803a703a503a303a203a103a0039f039e039d039c039b039903970396039503940393039203910390038f038d038b038a03890388038703860385038403830381037f037e037d037c037b037a03790378037703750373037203710370036e036c036a0368036603630360035e035c035a03580356035403520350034d034a0348034603440343034203410340033f033d033b033a03390338033703360335033403330331032f032e032d032c032b032a03290328032703250323032203210320031e031c031a0318031603130310030e030c030a0308030603040302030002fd02fa02f802f602f402f202f002ee02ec02ea02e702e402e202e002de02dc02da02d802d602d402d102ce02cc02ca02c802c602c402c202c002be02bb02b802b602b402b202af02ac02a902a602a3029f029b029802950292028f028c028902860283027f027b0278027502720270026e026c026a0268026502620260025e025c025a0258025602540252024f024c024a02480246024402420240023e023c02390236023402320230022e022c022a0228022602230220021e021c021a02180216021402120210020d020a0208020602040202020001fe01fc01fa01f701f401f201f001ee01ec01ea01e801e601e401e101de01dc01da01d801d601d401d201d001ce01cb01c801c601c401c201bf01bc01b901b601b301af01ab01a801a501a2019f019c019901960193018f018b0188018501820180017e017c017a0178017501720170016e016c016a0168016601640162015f015c015a01580156015401520150014e014c01490146014401420140013f013e013d013c013b013901370136013501340133013201310130012f012d012b012a01290128012701260125012401230121011f011e011d011c011b011a01190118011701150113011201110110010f010e010d010c010b010901070106010501040102010000fe00fc00fa00f700f400f200f000ee00ec00ea00e800e600e400e100de00dc00da00d800d700d600d500d400d300d100cf00ce00cd00cc00cb00ca00c900c800c700c500c300c200c100c000bf00be00bd00bc00bb00b900b700b600b500b400b300b200b100b000af00ad00ab00aa00a900a800a700a600a500a400a300a1009f009e009d009c009b009a00990098009700950093009200910090008f008e008d008c008b008900870086008500840083008200810080007f007d007b007a007900780076007400720070006e006b00680066006400620060005e005c005a0058005500520050004e004c004b004a00490048004700450043004200410040003f003e003d003c003b003900370036003500340033003200310030002f002d002b002a00290028002800280028002800280027002600260026002600260026002600260026002500240024002400240024002400240024002400230022002200220022002200220022002200220021002000200020002000200020002000200020001f001e001e001e001e001d001c001b001a00190017001500140013001200110010000f000e000d000b0009000800070006000600060006000600060005000400040004000400040004000400040004000300020002000200020002000200020002000200010000000000000000,0x40004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040003f003e003d003c003b003b003b003a003900380037003600350034003300330033003200310030002f002e002d002c002b002b002b002a002900280027002600250024002300230023002200210020001f001e001d001c001b001b001b001a00190018001800180018001800180018001800180018001800180018001800180018001800180018001800180017001600150014001300130013001200110010000f000e000d000c000b000b000b000a000900080007000600050004000300030003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_r : tableOK 'r' data_r := by decide +kernel

def list_r : List ℕ := [240, 241]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_r : search (lookup 'r' data_r) 50 1 1001001001001998 (lookup 'r' data_r 1)
    (lookup 'r' data_r 1001001001001999) = list_r := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_s : DigitTable := ⟨0x25802580258025702560256025602560256025602560256025602550254025402540254025402540254025302520250024e024d024c024b024a02490248024702460244024202410240023f023e023d023c023c023c023b023a023a023a023a023a023a023a023a023a02390238023802380238023802380238023802380237023602360236023602360236023602360236023502340234023402340234023402340234023402330232023202320232023202320232023202320231023002300230023002300230023002300230022f022e022e022e022e022e022e022e022e022e022d022c022c022c022c022c022c022c022b022a02280226022502240223022202210220021f021e021c021a0219021802170216021502140214021402130212021202120212021202120212021202120211021002100210021002100210021002100210020f020e020e020e020e020e020e020e020e020e020d020c020c020c020c020c020c020c020c020c020b020a020a020a020a020a020a020a020a020a0209020802080208020802080208020802070206020402020201020001ff01fe01fd01fc01fb01fa01f801f601f501f401f301f201f101f001ee01ec01e901e601e401e201e001de01dc01da01d801d601d301d001ce01cc01ca01c801c601c401c301c201c001be01bd01bc01bb01ba01b901b801b701b601b401b201b101b001af01ae01ad01ac01ab01aa01a801a601a501a401a301a201a101a0019f019e019c019a019901980197019601950194019301920190018e018d018c018b018a01890188018701860184018201810180017f017e017d017c017b017a01780176017501740173017201710170016f016e016c016a01690168016701660165016401620160015d015a01580156015401520150014e014c014a0147014401420140013e013c013a0138013701360134013201310130012f012e012d012c012b012a01280126012501240123012201210120011f011e011c011a011901180117011601150114011301120110010e010d010c010b010a0109010801070106010401020101010000ff00fe00fd00fc00fb00fa00f800f600f500f400f300f200f100f000f000f000ef00ee00ee00ee00ee00ee00ee00ee00ee00ee00ed00ec00ec00ec00ec00ec00ec00ec00eb00ea00e800e600e500e400e300e200e100e000df00de00dc00da00d900d800d700d600d500d400d400d400d300d200d200d200d200d200d200d200d200d200d100d000d000d000d000d000d000d000d000d000cf00ce00ce00ce00ce00ce00ce00ce00ce00ce00cd00cc00cc00cc00cc00cc00cc00cc00cc00cc00cb00ca00ca00ca00ca00ca00ca00ca00ca00ca00c900c800c800c800c800c800c800c800c800c800c700c600c600c600c600c600c600c600c600c600c500c400c400c400c400c400c400c400c300c200c000be00bd00bc00bb00ba00b900b800b700b600b400b200b100b000af00ae00ad00ac00ac00ac00ab00aa00aa00aa00aa00aa00aa00aa00aa00aa00a900a800a800a800a800a800a800a800a800a800a700a600a600a600a600a600a600a600a600a600a500a400a400a400a400a400a400a400a400a400a300a200a200a200a200a200a200a200a200a200a100a000a000a000a000a000a000a000a000a0009f009e009e009e009e009e009e009e009e009e009d009c009c009c009c009c009c009c009b009a00980096009500940093009200910090008f008e008c008a0089008800870086008500840084008400830082008200820082008200820082008200820081008000800080008000800080008000800080007f007e007e007e007e007e007e007e007e007e007d007c007c007c007c007c007c007c007c007c007b007a007a007a007a007a007a007a007a007a0079007800780078007800780078007800780078007700760076007600760076007600760076007600750074007400740074007400740074007300720070006e006d006c006b006a00690068006700660064006200610060005f005e005d005c005c005c005b005a005a005a005a005a005a005a005a005a00590058005800580058005800580058005800580057005600560056005600560056005600560056005500540054005400540054005400540054005400530052005200520052005200520052005200520051005000500050005000500050005000500050004f004e004e004e004e004e004e004e004e004e004d004c004c004c004c004c004c004c004b004a00480046004500440043004200410040003f003e003c003a0039003800370036003500340034003400330032003200320032003200320032003200320031003000300030003000300030003000300030002f002e002e002e002e002e002e002e002e002e002d002c002c002c002c002c002c002c002c002c002b002a002a002a002a002a002a002a002a002a0029002800280028002800280028002800280028002700260026002600260026002600260026002600250024002400240024002400240024002300220020001e001d001c001b001a00190018001700160014001200110010000f000e000d000c000c000c000b000a000a000a000a000a000a000a000a000a000900080008000800080008000800080008000800070006000600060006000600060006000600060005000400040004000400040004000400040004000300020002000200020002000200020002000200010000000000000000000000000000,0x20001ff01fe01fe01fe01fd01fc01fb01fa01f901f801f701f601f601f601f501f401f301f201f101f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001ef01ee01ee01ee01ed01ec01eb01ea01e901e801e701e601e601e601e501e401e301e201e101e001df01de01de01de01dd01dc01db01da01d901d801d701d601d601d601d501d401d301d201d101d001cf01ce01ce01ce01cd01cc01cb01ca01c901c801c701c601c601c601c501c401c301c201c101c001bf01be01be01be01bd01bc01bb01ba01b901b801b701b601b601b601b501b401b301b201b101b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001b001af01ae01ae01ae01ad01ac01ab01aa01a901a801a701a601a601a601a501a401a301a201a101a0019f019e019e019e019d019c019b019a019901980197019601960196019501940193019201910190018f018e018e018e018d018c018b018a01890188018701860186018601850184018301820181018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180017f017e017e017e017d017c017b017a01790178017701760176017601750174017301720171017001700170017001700170017001700170017001700170017001700170017001700170017001700170016f016e016e016e016d016c016b016a016901680167016601660166016501640163016201610160015f015e015e015e015d015c015b015a015901580157015601560156015501540153015201510150014f014e014e014e014d014c014b014a014901480147014601460146014501440143014201410140013f013e013e013e013d013c013b013a01390138013701360136013601350134013301320131013001300130013001300130013001300130013001300130013001300130013001300130013001300130012f012e012e012e012d012c012b012a012901280127012601260126012501240123012201210120011f011e011e011e011d011c011b011a011901180117011601160116011501140113011201110110010f010e010e010e010d010c010b010a01090108010701060106010601050104010301020101010000ff00fe00fe00fe00fd00fc00fb00fa00f900f800f700f600f600f600f500f400f300f200f100f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000ef00ee00ee00ee00ed00ec00eb00ea00e900e800e700e600e600e600e500e400e300e200e100e000df00de00de00de00dd00dc00db00da00d900d800d700d600d600d600d500d400d300d200d100d000cf00ce00ce00ce00cd00cc00cb00ca00c900c800c700c600c600c600c500c400c300c200c100c000bf00be00be00be00bd00bc00bb00ba00b900b800b700b600b600b600b500b400b300b200b100b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b000af00ae00ae00ae00ad00ac00ab00aa00a900a800a700a600a600a600a500a400a300a200a100a0009f009e009e009e009d009c009b009a009900980097009600960096009500940093009200910090008f008e008e008e008d008c008b008a008900880087008600860086008500840083008200810080007f007e007e007e007d007c007b007a00790078007700760076007600750074007300720071007000700070007000700070007000700070007000700070007000700070007000700070007000700070006f006e006e006e006d006c006b006a006900680067006600660066006500640063006200610060005f005e005e005e005d005c005b005a005900580057005600560056005500540053005200510050004f004e004e004e004d004c004b004a004900480047004600460046004500440043004200410040003f003e003e003e003d003c003b003a00390038003700360036003600350034003300320031003000300030003000300030003000300030003000300030003000300030003000300030003000300030002f002e002e002e002d002c002b002a002900280027002600260026002500240023002200210020001f001e001e001e001d001c001b001a001900180017001600160016001500140013001200110010000f000e000e000e000d000c000b000a000900080007000600060006000500040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_s : tableOK 's' data_s := by decide +kernel

def list_s : List ℕ := [1716]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_s : search (lookup 's' data_s) 50 1 1001001001001998 (lookup 's' data_s 1)
    (lookup 's' data_s 1001001001001999) = list_s := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_t : DigitTable := ⟨0x68606850683068206810680067f067d067b067a06790678067606750674067306720670066e066d066c066b06690668066706660665066306610660065f065e065c065b065a0659065806560654065306520651064f064e064d064c064b06490647064606450644064206410640063f063e063c063a06390638063606330631062f062d062b0628062506230621061f061c061a0618061606140611060e060c060a0609060806070606060506040602060106010600060005ff05ff05ff05ff05ff05fe05fd05fd05fd05fb05f805f605f405f205f005ed05ea05e805e605e405e105df05dd05db05d905d605d305d105cf05cd05ca05c805c605c405c205bf05bc05ba05b805b605b305b105af05ad05ab05a805a505a305a1059f059c059a0598059605940591058e058c058a0588058505830581057f057d057a0577057505730570056c0569056605630560055c055805550552054f054b054805450542053f053b053705340531052f052d052b05290527052505220520051f051d051c051a05190518051705160514051205110510050f050d050c050b050a050905070505050405030502050004ff04fe04fd04fc04fa04f804f704f604f504f304f204f104f004ef04ed04eb04ea04e904e804e604e504e404e304e204e004de04dd04dc04db04d904d804d704d604d504d304d104d004cf04ce04cc04cb04ca04c904c804c604c404c304c204c004bd04bb04b904b704b504b204af04ad04ab04a904a604a404a204a0049e049b0498049604940493049204910490048f048e048c048b048b048a048a048904890489048904890488048704870487048604840483048204810480047e047c047b047a0479047704760475047404730471046f046e046d046c046a04690468046704660464046204610460045f045d045c045b045a0459045704550454045304520450044f044e044d044c044a04480447044604450443044204410440043f043d043b043a04390437043404320430042e042c04290426042404220420041d041b0419041704150412040f040d040b040a04090408040704060405040304020402040104010400040004000400040003ff03fe03fe03fe03fd03fb03fa03f903f803f703f503f303f203f103f003ee03ed03ec03eb03ea03e803e603e503e403e303e103e003df03de03dd03db03d903d803d703d603d403d303d203d103d003ce03cc03cb03ca03c903c703c603c503c403c303c103bf03be03bd03bc03ba03b903b803b703b603b403b203b103b003ae03ab03a903a703a503a303a0039d039b03990397039403920390038e038c038903860384038203810380037f037e037d037c037a03790379037803780377037703770377037703760375037503750374037203710370036f036e036c036a03690368036703650364036303620361035f035d035c035b035a0358035703560355035403520350034f034e034d034b034a03490348034703450343034203410340033e033d033c033b033a0338033603350334033303310330032f032e032d032b032903280327032503220320031e031c031a0317031403120310030e030b0309030703050303030002fd02fb02f902f802f702f602f502f402f302f102f002f002ef02ef02ee02ee02ee02ee02ee02ed02ec02ec02ec02ea02e702e502e302e102df02dc02d902d702d502d302d002ce02cc02ca02c802c502c202c002be02bc02b902b702b502b302b102ae02ab02a902a702a502a202a0029e029c029a0297029402920290028e028b02890287028502830280027d027b02790277027402720270026e026c0269026602640262025f025b025802550252024f024b024702440241023e023a023702340231022e022a022602230220021e021c021a0218021602140211020f020e020c020b0209020802070206020502030201020001ff01fd01fa01f801f601f401f201ef01ec01ea01e801e601e301e101df01dd01db01d801d501d301d101cf01cc01ca01c801c601c401c101be01bc01ba01b801b501b301b101af01ad01aa01a701a501a301a1019e019c019a0198019601930190018e018c018a0187018501830181017f017c0179017701750172016e016b016801650162015e015a015701540151014d014a014701440141013d0139013601330131012f012d012b01290127012401220121011f011e011c011b011a0119011801160114011301120111010f010e010d010c010b0109010701060105010401020101010000ff00fe00fc00fa00f900f800f700f500f400f300f200f100ef00ed00ec00eb00ea00e800e700e600e500e400e200e000df00de00dd00db00da00d900d800d700d500d300d200d100d000ce00cd00cc00cb00ca00c800c600c500c400c200bf00bd00bb00b900b700b400b100af00ad00ab00a800a600a400a200a0009d009a00980096009500940093009200910090008e008d008d008c008c008b008b008b008b008b008a0089008900890088008600850084008300820080007e007d007c007b00790078007700760075007300710070006f006e006c006b006a0069006800660064006300620061005f005e005d005c005b00590057005600550054005200510050004f004e004c004a00490048004700450044004300420041003f003d003c003b00390036003400320030002e002b0028002600240022001f001d001b0019001700140011000f000d000c000b000a00090008000700050004000400030003000200020002000200020001000000000000,0x38003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800380038003800370037003600360035003400330032003200320031003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030002f002f002e002e002d002c002b002a002a002a0029002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280027002700260026002500240023002200220022002100200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020001f001f001e001e001d001c001b001a001a001a001900180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001800180018001700170016001600150014001300120012001200110010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010000f000f000e000e000d000c000b000a000a000a000900080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000700070006000600050004000300020002000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_t : tableOK 't' data_t := by decide +kernel

def list_t : List ℕ := [23, 24]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_t : search (lookup 't' data_t) 50 1 1001001001001998 (lookup 't' data_t 1)
    (lookup 't' data_t 1001001001001999) = list_t := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_u : DigitTable := ⟨0x44c044b044a044904480447044504440443044204410440043f043e043d043c043a043904380437043604350434043304320431042f042e042d042c042b042a042904280427042604240423042204210420041f041e041d041c041b0419041804170416041504140413041204110410040e040d040c040b040a04090408040704060405040304020401040003ff03fe03fd03fc03fb03fa03f803f703f603f503f403f303f203f103f003ef03ed03ec03eb03ea03e903e803e703e603e503e403e203e103e003df03de03dd03dc03db03da03d903d703d603d503d403d303d203d103d003cf03ce03cc03cb03ca03c903c803c703c603c503c403c303c103c003bf03be03bd03bc03bb03ba03b903b803b603b503b403b303b203b103b003af03ae03ad03ab03aa03a903a803a703a603a503a403a303a203a0039f039e039d039c039b039a039903980397039503940393039203910390038f038e038d038c038a038903880387038603850384038303820381037f037e037d037c037b037a037903780377037603740373037203710370036f036e036d036c036b0369036803670366036503640363036203610360035e035d035c035b035a035903580357035603550353035203510350034f034e034d034c034b034a034803470346034503440343034203410340033f033d033c033b033a033903380337033603350334033203310330032f032e032d032c032b032a032903270326032503240323032203210320031f031e031c031b031a031903180317031603150314031303110310030f030e030d030c030b030a03090308030603050304030303020301030002ff02fe02fd02fb02fa02f902f802f702f602f502f402f302f202f002ef02ee02ed02ec02eb02ea02e902e802e702e502e402e302e202e102e002df02de02dd02dc02da02d902d802d702d602d502d402d302d202d102cf02ce02cd02cc02cb02ca02c902c802c702c602c402c302c202c102c002bf02be02bd02bc02bb02b902b802b702b602b502b402b302b202b102b002ae02ad02ac02ab02aa02a902a802a702a602a502a302a202a102a0029f029e029d029c029b029a029802970296029502940293029202910290028f028d028c028b028a028902880287028602850284028202810280027f027e027d027c027b027a027902770276027502740273027202710270026f026e026c026b026a026902680267026602650264026302610260025f025e025d025c025b025a025902580256025502540253025202510250024f024e024d024b024a024902480247024602450244024302420240023f023e023d023c023b023a023902380237023502340233023202310230022f022e022d022c022a0229022802270226022402220220021e021c02190217021502130211020f020d020b0209020702040202020001fe01fc01fa01f801f601f401f201ef01ed01eb01e901e701e501e301e101df01dd01da01d801d601d401d201d001ce01cc01ca01c801c501c301c101bf01bd01bb01b901b701b501b301b001ae01ac01aa01a801a601a401a201a0019e019b01990197019501930191018f018d018b01890186018401820180017e017c017a0178017601740171016f016d016b01690167016501630161015f015c015a0158015601540153015201510150014f014d014c014b014a014901480147014601450144014201410140013f013e013d013c013b013a013901370136013501340133013201310130012f012e012c012b012a012901280127012601250124012301210120011f011e011d011c011b011a011901180116011501140113011201110110010f010e010d010b010a01090108010701060105010401030102010000ff00fe00fd00fc00fb00fa00f900f800f700f500f400f300f200f100f000ef00ee00ed00ec00ea00e900e800e700e600e500e400e300e200e100df00de00dd00dc00db00da00d900d800d700d600d400d300d200d100d000cf00ce00cd00cc00cb00c900c800c700c600c500c400c300c200c100c000be00bd00bc00bb00ba00b900b800b700b600b500b300b200b100b000af00ae00ad00ac00ab00aa00a800a700a600a500a400a300a200a100a0009f009d009c009b009a009900980097009600950094009200910090008f008e008d008c008b008a008900870086008500840083008200810080007f007e007c007b007a007900780077007600750074007300710070006f006e006d006c006b006a006900680066006500640063006200610060005f005e005d005b005a005900580057005600550054005300520050004f004e004d004c004b004a004900480047004500440043004200410040003f003e003d003c003a003900380037003600350034003300320031002f002e002d002c002b002a002900280027002600240023002200210020001f001e001d001c001b0019001800170016001500140013001200110010000e000d000c000b000a000a000a000a000a000a00090009000900090009000900090009000900090008000800080008000800080008000800080008000700070007000700070007000700070007000700060006000600060006000600060006000600060005000500050005000500050005000500050005000400040004000400040004000400040004000400030003000300030003000300030003000300030002000200020002000200020002000200020002000100010001000100010001000100010001000100000000000000000000,0x5a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a005a00590058005700560055005500540053005200510050004f004e004d004c004c004b004a00490048004700460045004400430043004200410040003f003e003d003c003b003a003a00390038003700360035003400330032003100310030002f002e002d002c002b002a00290028002800270026002500240023002200210020001f001f001e001d001c001b001a00190018001700160016001500140013001200110010000f000e000d000d000c000b000a00090008000700060005000400040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_u : tableOK 'u' data_u := by decide +kernel

def list_u : List ℕ := [453, 454]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_u : search (lookup 'u' data_u) 50 1 1001001001001998 (lookup 'u' data_u 1)
    (lookup 'u' data_u 1001001001001999) = list_u := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_v : DigitTable := ⟨0x1fe01fe01fe01fd01fd01fc01fc01fc01fc01fc01fc01fc01fc01fb01fb01fa01fa01fa01fa01fa01fa01f901f801f601f501f301f201f101f001ef01ee01ee01ee01ed01ed01ec01ec01ec01ec01ec01ec01ec01ec01eb01eb01ea01ea01ea01ea01ea01ea01ea01ea01e901e901e801e801e801e801e801e801e801e801e701e701e601e601e601e601e601e601e601e601e501e501e401e401e401e401e401e401e401e401e301e301e301e301e301e201e101e101e101e101e001e001df01df01df01df01df01df01df01df01de01de01dd01dd01dd01dd01dd01dd01dd01dd01dc01dc01db01db01db01db01db01db01da01d901d701d601d401d301d201d101d001cf01cf01cf01ce01ce01cd01cd01cd01cd01cd01cd01cd01cd01cc01cc01cb01cb01cb01cb01cb01cb01cb01cb01ca01ca01c901c901c901c901c901c901c901c901c801c801c701c701c701c701c701c701c701c701c601c601c501c501c501c501c501c501c501c501c401c401c401c401c401c301c201c201c201c201c101c101c001c001c001c001c001c001bf01be01bc01bb01b901b801b701b601b501b401b301b201b001af01ad01ac01ab01aa01a901a801a601a401a1019f019c019a019801960194019201910190018e018d018b018a01890188018701860185018401820181017f017e017d017c017b017a01790178017601750173017201710170016f016e016d016c016a016901670166016501640163016201610160015e015d015b015a015901580157015601550154015201510150014f014e014c014a01490148014701450144014201410140013f013e013d013d013d013c013c013b013b013b013b013b013b013b013b013a013a0139013901390139013901390138013701350134013201310130012f012e012d012d012d012c012c012b012b012b012b012b012b012b012b012a012a012901290129012901290129012901290128012801270127012701270127012701270127012601260125012501250125012501250125012501240124012301230123012301230123012301230122012201220122012201210120012001200120011f011f011e011e011e011e011e011e011d011c011a011901170116011501140113011201110110010e010d010b010a01090108010701060104010200ff00fd00fa00f800f600f400f200f000ef00ee00ec00eb00e900e800e700e600e500e400e300e200e000df00dd00dc00db00da00d900d800d700d600d400d300d100d000cf00ce00cd00cc00cb00ca00c800c700c500c400c300c200c100c000bf00be00bc00bb00b900b800b700b600b500b400b300b200b000af00ae00ad00ac00aa00a800a700a600a500a300a200a0009f009e009d009c009b009b009b009a009a009900990099009900990099009900990098009800970097009700970097009700960095009300920090008f008e008d008c008b008b008b008a008a00890089008900890089008900890089008800880087008700870087008700870087008700860086008500850085008500850085008500850084008400830083008300830083008300830083008200820081008100810081008100810081008100800080008000800080007f007e007e007e007e007d007d007c007c007c007c007c007c007c007c007b007b007a007a007a007a007a007a007a007a00790079007800780078007800780078007700760074007300710070006f006e006d006c006c006c006b006b006a006a006a006a006a006a006a006a0069006900680068006800680068006800680068006700670066006600660066006600660066006600650065006400640064006400640064006400640063006300620062006200620062006200620062006100610061006100610060005f005f005f005f005e005e005d005d005d005d005d005d005d005d005c005c005b005b005b005b005b005b005b005b005a005a0059005900590059005900590058005700550054005200510050004f004e004d004d004d004c004c004b004b004b004b004b004b004b004b004a004a004900490049004900490049004900490048004800470047004700470047004700470047004600460045004500450045004500450045004500440044004300430043004300430043004300430042004200420042004200410040004000400040003f003f003e003e003e003e003e003e003e003e003d003d003c003c003c003c003c003c003c003c003b003b003a003a003a003a003a003a00390038003600350033003200310030002f002e002e002e002d002d002c002c002c002c002c002c002c002c002b002b002a002a002a002a002a002a002a002a002900290028002800280028002800280028002800270027002600260026002600260026002600260025002500240024002400240024002400240024002300230023002300230022002100210021002100200020001f001f001f001f001f001f001f001f001e001e001d001d001d001d001d001d001d001d001c001c001b001b001b001b001b001b001a00190017001600140013001200110010000f000f000f000e000e000d000d000d000d000d000d000d000d000c000c000b000b000b000b000b000b000b000b000a000a0009000900090009000900090009000900080008000700070007000700070007000700070006000600050005000500050005000500050005000400040004000400040003000200020002000200010001000000000000000000000000,0x2380237023602360235023502340233023202310230022f022e022e022d022d022c022b022a0229022802280228022802280228022802280228022802280227022602260225022502240223022202210220021f021e021e021d021d021c021b021a021902180217021602160215021502140213021202110210020f020e020e020d020d020c020b020a02090208020702060206020502050204020302020201020001ff01fe01fe01fd01fc01fb01fa01fa01fa01f901f801f701f701f601f601f501f401f301f201f101f001ef01ef01ee01ee01ed01ec01eb01ea01e901e801e701e701e601e601e501e401e301e201e101e101e101e101e101e101e101e101e101e101e101e001df01df01de01de01dd01dc01db01da01d901d801d701d701d601d601d501d401d301d201d101d001cf01cf01ce01ce01cd01cc01cb01ca01c901c801c701c701c601c601c501c401c301c201c101c001bf01bf01be01be01bd01bc01bb01ba01b901b801b701b701b601b501b401b301b301b301b201b101b001b001af01af01ae01ad01ac01ab01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01a901a801a801a701a701a601a501a401a301a201a101a001a0019f019f019e019d019c019b019a019a019a019a019a019a019a019a019a019a019a0199019801980197019701960195019401930192019101900190018f018f018e018d018c018b018a0189018801880187018701860185018401830182018101800180017f017f017e017d017c017b017a0179017801780177017701760175017401730172017101700170016f016e016d016c016c016c016b016a016901690168016801670166016501640163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301630163016301620161016101600160015f015e015d015c015b015a015901590158015801570156015501540153015301530153015301530153015301530153015301520151015101500150014f014e014d014c014b014a01490149014801480147014601450144014301420141014101400140013f013e013d013c013b013a01390139013801380137013601350134013301320131013101300130012f012e012d012c012b012a012901290128012701260125012501250124012301220122012101210120011f011e011d011c011b011a011a0119011901180117011601150114011301120112011101110110010f010e010d010c010c010c010c010c010c010c010c010c010c010c010b010a010a010901090108010701060105010401030102010201010101010000ff00fe00fd00fc00fb00fa00fa00f900f900f800f700f600f500f400f300f200f200f100f100f000ef00ee00ed00ec00eb00ea00ea00e900e900e800e700e600e500e400e300e200e200e100e000df00de00de00de00dd00dc00db00db00da00da00d900d800d700d600d500d400d300d300d200d200d100d000cf00ce00cd00cc00cb00cb00ca00ca00c900c800c700c600c500c500c500c500c500c500c500c500c500c500c500c400c300c300c200c200c100c000bf00be00bd00bc00bb00bb00ba00ba00b900b800b700b600b500b400b300b300b200b200b100b000af00ae00ad00ac00ab00ab00aa00aa00a900a800a700a600a500a400a300a300a200a200a100a0009f009e009d009c009b009b009a00990098009700970097009600950094009400930093009200910090008f008e008d008c008c008b008b008a008900880087008600850084008400830083008200810080007f007e007e007e007e007e007e007e007e007e007e007e007d007c007c007b007b007a007900780077007600750074007400730073007200710070006f006e006d006c006c006b006b006a006900680067006600650064006400630063006200610060005f005e005d005c005c005b005b005a0059005800570056005500540054005300520051005000500050004f004e004d004d004c004c004b004a004900480047004600450045004400440043004200410040003f003e003d003d003c003c003b003a0039003800370037003700370037003700370037003700370037003600350035003400340033003200310030002f002e002d002d002c002c002b002a002900280027002600250025002400240023002200210020001f001e001d001d001c001c001b001a001900180017001600150015001400140013001200110010000f000e000d000d000c000b000a00090009000900080007000600060005000500040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_v : tableOK 'v' data_v := by decide +kernel

def list_v : List ℕ := [735759, 1105805, 1105806, 1105807, 1107784, 1107785, 1584503, 1584504, 1707940, 1707941, 2217709, 2217710, 2568701, 2568702, 3541279, 3541280, 3541281, 3541282, 3541283, 3541284, 3541285, 4512596, 4512597]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_v : search (lookup 'v' data_v) 50 1 1001001001001998 (lookup 'v' data_v 1)
    (lookup 'v' data_v 1001001001001999) = list_v := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_w : DigitTable := ⟨0x12c012c012c012c012c012c012c012c012b012b012b012b012b012b012b012b012b012b012a012a012a012a012a012a012a012a012a012a012901290129012901290129012901290129012901280128012801280128012801280128012801280127012701270127012701270127012701270127012601260126012601260126012601260126012601250125012501240123012201210120011f011e011c011b011a011a011a011a011a011a011a011a011901190119011901190119011901190119011901180118011801180118011801180118011801180117011701170117011701170117011701170117011601160116011601160116011601160116011601150115011501150115011501150115011501150114011401140114011401140114011401140114011301130113011301130113011301130113011301120112011201120112011201120112011201120111011101110110010f010e010d010c010b010a010801070106010601060106010601060106010601050105010501050105010501050105010501050104010401040104010401040104010401040104010301030103010301030103010301030103010301020102010201020102010201020102010201020101010101010101010101010101010101010101010001000100010001000100010001000100010000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fd00fd00fd00fc00fb00fa00f900f800f700f600f400f300f200f200f200f200f200f200f200f200f100f100f100f100f100f100f100f100f100f100f000f000f000f000f000f000f000f000f000f000ef00ef00ef00ef00ef00ef00ef00ef00ef00ef00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ed00ed00ed00ed00ed00ed00ed00ed00ed00ed00ec00ec00ec00ec00ec00ec00ec00ec00ec00ec00eb00eb00eb00eb00eb00eb00eb00eb00eb00eb00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00e900e900e900e800e700e600e500e400e300e200e000df00de00de00de00de00de00de00de00de00dd00dd00dd00dd00dd00dd00dd00dd00dd00dd00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00db00db00db00db00db00db00db00db00db00db00da00da00da00da00da00da00da00da00da00da00d900d900d900d900d900d900d900d900d900d900d800d800d800d800d800d800d800d800d800d800d700d700d700d700d700d700d700d700d700d700d600d600d600d600d600d600d600d600d600d600d500d500d500d400d300d200d100d000cf00ce00cc00cb00ca00ca00ca00ca00ca00ca00ca00ca00c900c900c900c900c900c900c900c900c900c900c800c800c800c800c800c800c800c800c800c800c700c700c700c700c700c700c700c700c700c700c600c600c600c600c600c600c600c600c600c600c500c500c500c500c500c500c500c500c500c500c400c400c400c400c400c400c400c400c400c400c300c300c300c300c300c300c300c300c300c300c200c200c200c200c200c200c200c200c200c200c100c100c100c000bf00be00bd00bc00bb00ba00b800b700b600b600b600b600b600b600b600b600b500b500b500b500b500b500b500b500b500b500b400b400b400b400b400b400b400b400b400b400b300b300b300b300b300b300b300b300b300b300b200b200b200b200b200b200b200b200b200b200b100b100b100b100b100b100b100b100b100b100b000b000b000b000b000b000b000b000b000b000af00af00af00af00af00af00af00af00af00af00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ad00ad00ad00ac00ab00aa00a900a800a700a600a400a300a200a200a200a200a200a200a200a200a100a100a100a100a100a100a100a100a100a100a000a000a0009f009e009d009c009b009a009900970096009500940093009200910090008f008e008c008b008a008900880087008600850084008300810080007f007e007d007c007b007a007900780076007500740073007200710070006f006e006d006b006a006900680067006600650064006300620060005f005e005d005c005b005a0059005800570055005400530051004f004d004b00490047004500420040003e003d003c003b003a003900380037003500340033003200310030002f002e002d002c002a0029002800280028002800280028002800280027002700270027002700270027002700270027002600260026002600260026002600260026002600250025002500250025002500250025002500250024002400240024002400240024002400240024002300230023002300230023002300230023002300220022002200220022002200220022002200220021002100210020001f001e001d001c001b001a0018001700160016001600160016001600160016001500150015001500150015001500150015001500140014001400140014001400140014001400140013001300130013001300130013001300130013001200120012001200120012001200120012001200110011001100110011001100110011001100110010001000100010001000100010001000100010000f000f000f000f000f000f000f000f000f000f000e000e000e000e000e000e000e000e000e000e000d000d000d000c000b000a000900080007000600040003000200020002000200020002000200020001000100010001000100010001000100010001000000000000,0x2d902d802d702d602d502d402d302d202d202d102d002cf02ce02cd02cc02cb02ca02c902c902c802c702c602c502c402c302c202c102c002c002bf02be02bd02bc02bb02ba02b902b802b702b702b602b502b402b302b202b102b002af02ae02ae02ad02ac02ab02aa02a902a802a702a602a502a502a402a302a202a102a0029f029e029d029c029c029b029a029a029a029a029a029a029a029a029a029a029a02990298029702960295029402930293029202910290028f028e028d028c028b028a028a02890288028702860285028402830282028102810280027f027e027d027c027b027a02790278027802770276027502740273027202710270026f026f026e026d026c026b026a02690268026702660266026502640263026202610260025f025e025d025d025c025b025a02590258025702560255025402540253025202510250024f024e024d024c024b024b024a024902490249024902490249024902490249024902490248024702460245024402430242024202410240023f023e023d023c023b023a023902390238023702360235023402330232023102300230022f022e022d022c022b022a02290228022702270226022502240223022202210220021f021e021e021d021c021b021a02190218021702160215021502140213021202110210020f020e020d020c020c020b020a0209020802070206020502040203020302020201020001ff01fe01fd01fc01fb01fa01fa01f901f801f801f801f801f801f801f801f801f801f801f801f701f601f501f401f301f201f101f101f001ef01ee01ed01ec01eb01ea01e901e801e801e701e601e501e401e301e201e101e001df01df01de01dd01dc01db01da01d901d801d701d601d601d501d401d301d201d101d001cf01ce01cd01cd01cc01cb01ca01c901c801c701c601c501c401c401c301c201c101c001bf01be01bd01bc01bb01bb01ba01b901b801b701b601b501b401b301b201b201b101b001af01ae01ad01ac01ab01aa01a901a901a801a701a701a701a701a701a701a701a701a701a701a701a601a501a401a301a201a101a001a0019f019e019d019c019b019a01990198019701970196019501940193019201910190018f018e018e018d018c018b018a01890188018701860185018501840183018201810180017f017e017d017c017c017b017a01790178017701760175017401730173017201710170016f016e016d016c016b016a016a01690168016701660165016401630162016101610160015f015e015d015c015b015a015901580158015701560156015601560156015601560156015601560156015501540153015201510150014f014f014e014d014c014b014a01490148014701460146014501440143014201410140013f013e013d013d013c013b013a01390138013701360135013401340133013201310130012f012e012d012c012b012b012a01290128012701260125012401230122012201210120011f011e011d011c011b011a011901190118011701160115011401130112011101100110010f010e010d010c010b010a01090108010701070106010501050105010501050105010501050105010501050104010301020101010000ff00fe00fe00fd00fc00fb00fa00f900f800f700f600f500f500f400f300f200f100f000ef00ee00ed00ec00ec00eb00ea00e900e800e700e600e500e400e300e300e200e100e000df00de00dd00dc00db00da00da00d900d800d700d600d500d400d300d200d100d100d000cf00ce00cd00cc00cb00ca00c900c800c800c700c600c500c400c300c200c100c000bf00bf00be00bd00bc00bb00ba00b900b800b700b600b600b500b400b400b400b400b400b400b400b400b400b400b400b300b200b100b000af00ae00ad00ad00ac00ab00aa00a900a800a700a600a500a400a400a300a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a200a100a0009f009e009d009c009b009b009a00990098009700960095009400930092009200910090008f008e008d008c008b008a008900890088008700860085008400830082008100800080007f007e007d007c007b007a00790078007700770076007500740073007200710070006f006e006e006d006c006b006a006900680067006600650065006400630063006300630063006300630063006300630063006200610060005f005e005d005c005c005b005a00590058005700560055005400530053005200510050004f004e004d004c004b004a004a00490048004700460045004400430042004100410040003f003e003d003c003b003a00390038003800370036003500340033003200310030002f002f002e002d002c002b002a00290028002700260026002500240023002200210020001f001e001d001d001c001b001a001900180017001600150014001400130012001200120012001200120012001200120012001200110010000f000e000d000c000b000b000a00090008000700060005000400030002000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_w : tableOK 'w' data_w := by decide +kernel

def list_w : List ℕ := [28263827, 28263828, 242463827, 242463828, 528263827, 528263828, 2222222222, 10028263827, 10028263828, 10242463827, 10242463828, 10528263827, 10528263828, 12222222222]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_w : search (lookup 'w' data_w) 50 1 1001001001001998 (lookup 'w' data_w 1)
    (lookup 'w' data_w 1001001001001999) = list_w := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_x : DigitTable := ⟨0x12c012c012c012c012b012b012b012b012b012b012b012b012b012b012a012a012a012a012a012a012a012a012a012a012901290129012901290129012901280127012601240123012201210120011f011e011e011e011e011d011d011d011d011d011d011d011d011d011d011c011c011c011c011c011c011c011c011c011c011b011b011b011b011b011b011b011b011b011b011a011a011a011a011a011a011a011a011a011a011901190119011901190119011901190119011901180118011801180118011801180118011801180117011701170117011701170117011701170117011601160116011601160116011601160116011601150115011501150115011501150114011301120110010f010e010d010c010b010a010a010a010a010901090109010901090109010901090109010901080108010801080108010801080108010801080107010701070107010701070107010701070107010601060106010601060106010601060106010601050105010501050105010501050105010501050104010401040104010401040104010401040104010301030103010301030103010301030103010301020102010201020102010201020102010201020101010101010101010101010101010000ff00fe00fc00fb00fa00f900f800f700f600f600f600f600f500f500f500f500f500f500f500f500f500f500f400f400f400f400f400f400f400f400f400f400f300f300f300f300f300f300f300f300f300f300f200f200f200f200f200f200f200f200f200f200f100f100f100f100f100f100f100f100f100f100f000f000f000f000f000f000f000ef00ee00ed00eb00ea00e900e800e700e600e500e400e300e200e000df00de00dd00dc00db00da00d900d800d700d500d400d300d200d100d000cf00cd00cb00c900c600c400c200c000be00bc00ba00b900b800b700b500b400b300b200b100b000af00ae00ad00ac00aa00a900a800a700a600a500a400a300a200a1009f009e009d009c009b009a009900980097009600940093009200910090008f008e008d008c008b0089008800870086008500840083008200810080007e007d007c007b007a007900780078007800780077007700770077007700770077007700770077007600760076007600760076007600760076007600750075007500750075007500750074007300720070006f006e006d006c006b006a006a006a006a0069006900690069006900690069006900690069006800680068006800680068006800680068006800670067006700670067006700670067006700670066006600660066006600660066006600660066006500650065006500650065006500650065006500640064006400640064006400640064006400640063006300630063006300630063006300630063006200620062006200620062006200620062006200610061006100610061006100610060005f005e005c005b005a0059005800570056005600560056005500550055005500550055005500550055005500540054005400540054005400540054005400540053005300530053005300530053005300530053005200520052005200520052005200520052005200510051005100510051005100510051005100510050005000500050005000500050005000500050004f004f004f004f004f004f004f004f004f004f004e004e004e004e004e004e004e004e004e004e004d004d004d004d004d004d004d004c004b004a004800470046004500440043004200420042004200410041004100410041004100410041004100410040004000400040004000400040004000400040003f003f003f003f003f003f003f003f003f003f003e003e003e003e003e003e003e003e003e003e003d003d003d003d003d003d003d003d003d003d003c003c003c003c003c003c003c003c003c003c003b003b003b003b003b003b003b003b003b003b003a003a003a003a003a003a003a003a003a003a003900390039003900390039003900380037003600340033003200310030002f002e002e002e002e002d002d002d002d002d002d002d002d002d002d002c002c002c002c002c002c002c002c002c002c002b002b002b002b002b002b002b002b002b002b002a002a002a002a002a002a002a002a002a002a002900290029002900290029002900290029002900280028002800280028002800280028002800280027002700270027002700270027002700270027002600260026002600260026002600260026002600250025002500250025002500250024002300220020001f001e001d001c001b001a001a001a001a0019001900190019001900190019001900190019001800180018001800180018001800180018001800170017001700170017001700170017001700170016001600160016001600160016001600160016001500150015001500150015001500150015001500140014001400140014001400140014001400140013001300130013001300130013001300130013001200120012001200120012001200120012001200110011001100110011001100110010000f000e000c000b000a0009000800070006000600060006000500050005000500050005000500050005000500040004000400040004000400040004000400040003000300030003000300030003000300030003000200020002000200020002000200020002000200010001000100010001000100010001000100010000000000000000000000000000,0x2d902d802d702d602d602d502d402d302d202d102d002cf02ce02cd02cd02cc02cb02ca02c902c802c702c602c502c402c402c302c202c102c002bf02be02be02be02be02be02be02be02be02be02be02be02bd02bc02bb02bb02ba02b902b802b702b602b502b402b302b202b202b102b002af02ae02ad02ac02ab02aa02a902a902a802a702a602a502a402a302a202a102a002a0029f029e029d029c029b029a02990298029702970296029502940293029202910290028f028e028e028d028c028b028a02890288028702860285028502840283028202810280027f027e027d027c027c027b027a02790278027702760275027402730273027202710270026f026e026d026d026d026d026d026d026d026d026d026d026d026c026b026a026a02690268026702660265026402630262026102610260025f025e025d025c025b025a02590258025802570256025502540253025202510250024f024f024e024d024c024b024a02490248024702460246024502440243024202410240023f023e023d023d023c023b023a02390238023702360235023402340233023202310230022f022e022d022c022b022b022a02290228022702260225022402230222022202210220021f021e021d021c021c021c021c021c021c021c021c021c021c021c021b021a021902190218021702160215021402130212021102100210020f020e020d020c020b020a0209020802070207020602050204020302020201020001ff01fe01fe01fd01fc01fb01fa01f901f801f701f601f501f501f401f301f201f101f001ef01ee01ed01ec01ec01eb01ea01e901e801e701e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e601e501e401e301e301e201e101e001df01de01dd01dc01db01da01da01d901d801d701d601d501d401d301d201d101d101d001cf01ce01cd01cc01cb01cb01cb01cb01cb01cb01cb01cb01cb01cb01cb01ca01c901c801c801c701c601c501c401c301c201c101c001bf01bf01be01bd01bc01bb01ba01b901b801b701b601b601b501b401b301b201b101b001af01ae01ad01ad01ac01ab01aa01a901a801a701a601a501a401a401a301a201a101a0019f019e019d019c019b019b019a01990198019701960195019401930192019201910190018f018e018d018c018b018a018901890188018701860185018401830182018101800180017f017e017d017c017b017a017a017a017a017a017a017a017a017a017a017a01790178017701770176017501740173017201710170016f016e016e016d016c016b016a01690168016701660165016501640163016201610160015f015e015d015c015c015b015a01590158015701560155015401530153015201510150014f014e014d014c014b014a014a01490148014701460145014401430142014101410140013f013e013d013c013b013a01390138013801370136013501340133013201310130012f012f012e012d012c012b012a012901290129012901290129012901290129012901290128012701260126012501240123012201210120011f011e011d011d011c011b011a01190118011701160115011401140113011201110110010f010e010d010c010b010b010a0109010801070106010501040103010201020101010000ff00fe00fd00fc00fb00fa00f900f900f800f700f600f500f400f300f200f100f000f000ef00ee00ed00ec00eb00ea00e900e800e700e700e600e500e400e300e200e100e000df00de00de00dd00dc00db00da00d900d800d800d800d800d800d800d800d800d800d800d800d700d600d500d500d400d300d200d100d000cf00ce00cd00cc00cc00cb00ca00c900c800c700c600c500c400c300c300c200c100c000bf00be00bd00bc00bb00ba00ba00b900b800b700b600b500b400b300b200b100b100b000af00ae00ad00ac00ab00aa00a900a800a800a700a600a500a400a300a200a100a0009f009f009e009d009c009b009a00990098009700960096009500940093009200910090008f008e008d008d008c008b008a008900880087008700870087008700870087008700870087008700860085008400840083008200810080007f007e007d007c007b007b007a00790078007700760075007400730072007200710070006f006e006d006c006b006a006900690068006700660065006400630062006100600060005f005e005d005c005b005a00590058005700570056005500540053005200510050004f004e004e004d004c004b004a00490048004700460045004500440043004200410040003f003e003d003c003c003b003a003900380037003600360036003600360036003600360036003600360035003400330033003200310030002f002e002d002c002b002a002a00290028002700260025002400230022002100210020001f001e001d001c001b001a00190018001800170016001500140013001200110010000f000f000e000d000c000b000a00090008000700060006000500040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_x : tableOK 'x' data_x := by decide +kernel

def list_x : List ℕ := [6666666666, 9628399986, 9628399987, 9628399988, 9628399989, 9628399990, 9628399991, 9628399992, 9628399993, 9628399994, 9628399995, 9628399996, 16666666666, 19628399986, 19628399987, 19628399988, 19628399989, 19628399990, 19628399991, 19628399992, 19628399993, 19628399994, 19628399995, 19628399996, 26666666666, 29628399986, 29628399987, 29628399988, 29628399989, 29628399990, 29628399991, 29628399992, 29628399993, 29628399994, 29628399995, 29628399996, 36666666666, 39628399986, 39628399987, 39628399988, 39628399989, 39628399990, 39628399991, 39628399992, 39628399993, 39628399994, 39628399995, 39628399996, 46666666666, 49628399986, 49628399987, 49628399988, 49628399989, 49628399990, 49628399991, 49628399992, 49628399993, 49628399994, 49628399995, 49628399996, 56666666666, 59628399986, 59628399987, 59628399988, 59628399989, 59628399990, 59628399991, 59628399992, 59628399993, 59628399994, 59628399995, 59628399996]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_x : search (lookup 'x' data_x) 50 1 1001001001001998 (lookup 'x' data_x 1)
    (lookup 'x' data_x 1001001001001999) = list_x := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_y : DigitTable := ⟨0x320031f031e031d031c031b031a0319031803170316031503140313031203110310030f030e030d030c030b030a030903080307030603050304030303020301030002ff02fe02fd02fc02fb02fa02f902f802f702f602f502f402f302f202f102f002ef02ee02ed02ec02eb02ea02e902e802e702e602e502e402e302e202e102e002df02de02dd02dc02db02da02d902d802d702d602d502d402d302d202d102d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002cf02ce02cd02cc02cb02ca02c902c802c702c602c502c402c302c202c102c002bf02be02bd02bc02bb02ba02b902b802b702b602b502b402b302b202b102b002af02ae02ad02ac02ab02aa02a902a802a702a602a502a402a302a202a102a0029f029e029d029c029b029a0299029802970296029502940293029202910290028f028e028d028c028b028a028902880287028602850284028302820281028002800280028002800280028002800280028002800280028002800280028002800280028002800280027f027e027d027c027b027a0279027802770276027502740273027202710270026f026e026d026c026b026a0269026802670266026502640263026202610260025f025e025d025c025b025a0259025802570256025502540253025202510250024f024e024d024c024b024a0249024802470246024502440243024202410240023f023e023d023c023b023a023902380237023602350234023302320231023002300230023002300230023002300230023002300230023002300230023002300230023002300230022f022e022d022c022b022a0229022802270226022502240223022202210220021f021e021d021c021b021a0219021802170216021502140213021202110210020f020e020d020c020b020a020902080207020602050204020302020201020001ff01fe01fd01fc01fb01fa01f901f801f701f601f501f401f301f201f101f001ef01ee01ed01ec01eb01ea01e901e801e701e601e501e401e301e201e101e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001df01de01dd01dc01db01da01d901d801d701d601d501d401d301d201d101d001cf01ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c201c101c001bf01be01bd01bc01bb01ba01b901b801b701b601b501b401b301b201b101b001af01ae01ad01ac01ab01aa01a901a801a701a601a501a401a301a201a101a0019f019e019d019c019b019a019901980197019601950194019301920191019001900190019001900190019001900190019001900190019001900190019001900190019001900190018f018e018d018c018b018a0189018801870186018501840183018201810180017f017e017d017c017b017a0179017801770176017501740173017201710170016f016e016d016c016b016a0169016801670166016501640163016201610160015f015e015d015c015b015a0159015801570156015501540153015201510150014f014e014d014c014b014a014901480147014601450144014301420141014001400140014001400140014001400140014001400140014001400140014001400140014001400140013f013e013d013c013b013a0139013801370136013501340133013201310130012f012e012d012c012b012a0129012801270126012501240123012201210120011f011e011d011c011b011a0119011801170116011501140113011201110110010f010e010d010c010b010a010901080107010601050104010301020101010000ff00fe00fd00fc00fb00fa00f900f800f700f600f500f400f300f200f100f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000ef00ee00ed00ec00eb00ea00e900e800e700e600e500e400e300e200e100e000df00de00dd00dc00db00da00d900d800d700d600d500d400d300d200d100d000cf00ce00cd00cc00cb00ca00c900c800c700c600c500c400c300c200c100c000bf00be00bd00bc00bb00ba00b900b800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a400a300a200a100a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0009f009e009d009c009b009a0099009800970096009500940093009200910090008f008e008d008c008b008a0089008800870086008500840083008200810080007f007e007d007c007b007a0079007800770076007500740073007200710070006f006e006d006c006b006a0069006800670066006500640063006200610060005f005e005d005c005b005a005900580057005600550054005300520051005000500050005000500050005000500050005000500050005000500050005000500050005000500050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a000900080007000600050004000300020001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c800c700c600c500c400c300c200c100c000bf00be00bd00bc00bb00ba00b900b800b700b600b500b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a400a300a200a100a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0009f009e009d009c009b009a0099009800970096009500940093009200910090008f008e008d008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008b008a0089008800870086008500840083008200810080007f007e007d007c007b007a007900780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800780078007800770076007500740073007200710070006f006e006d006c006b006a006900680067006600650064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640064006400640063006200610060005f005e005d005c005b005a005900580057005600550054005300520051005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050005000500050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b002a002900280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800280028002800270026002500240023002200210020001f001e001d001c001b001a001900180017001600150014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140014001400140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_y : tableOK 'y' data_y := by decide +kernel

def list_y : List ℕ := [24998, 24999]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_y : search (lookup 'y' data_y) 50 1 1001001001001998 (lookup 'y' data_y 1)
    (lookup 'y' data_y 1001001001001999) = list_y := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts

def data_z : DigitTable := data_a
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem table_z : tableOK 'z' data_z := by decide +kernel

def list_z : List ℕ := []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem found_z : search (lookup 'z' data_z) 50 1 1001001001001998 (lookup 'z' data_z 1)
    (lookup 'z' data_z 1001001001001999) = list_z := by decide +kernel

end OMA.EnglishCounts

namespace OMA.EnglishCounts
open OMA.S_oeis_a339753

def EndIndex := 1001001001001998

def Accounts (c : Char) (values : List ℕ) : Prop :=
  ∀ n, n ∈ values ↔ 1 ≤ n ∧ n ≤ EndIndex ∧ letterHit n c

theorem accounts_of_search (c : Char) (tab : DigitTable) (values : List ℕ) (ht : tableOK c tab)
    (hs : search (lookup c tab) 50 1 EndIndex (lookup c tab 1) (lookup c tab (1+EndIndex)) = values) :
    Accounts c values := by
  rw [lookup_spec ht] at hs
  intro n
  rw [← hs,search_spec c 50 1 EndIndex n le_rfl (by decide)]
  simp only [Nat.lt_add_one_iff,Nat.add_comm 1 EndIndex]

def entries : List (Char × List ℕ) := [('a', list_a), ('b', list_b), ('c', list_c), ('d', list_d), ('e', list_e), ('f', list_f), ('g', list_g), ('h', list_h), ('i', list_i), ('j', list_j), ('k', list_k), ('l', list_l), ('m', list_m), ('n', list_n), ('o', list_o), ('p', list_p), ('q', list_q), ('r', list_r), ('s', list_s), ('t', list_t), ('u', list_u), ('v', list_v), ('w', list_w), ('x', list_x), ('y', list_y), ('z', list_z)]
theorem account_all : ∀ p ∈ entries, Accounts p.1 p.2 := by
  intro p hp
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact accounts_of_search 'a' data_a list_a table_a found_a
  · exact accounts_of_search 'b' data_b list_b table_b found_b
  · exact accounts_of_search 'c' data_c list_c table_c found_c
  · exact accounts_of_search 'd' data_d list_d table_d found_d
  · exact accounts_of_search 'e' data_e list_e table_e found_e
  · exact accounts_of_search 'f' data_f list_f table_f found_f
  · exact accounts_of_search 'g' data_g list_g table_g found_g
  · exact accounts_of_search 'h' data_h list_h table_h found_h
  · exact accounts_of_search 'i' data_i list_i table_i found_i
  · exact accounts_of_search 'j' data_j list_j table_j found_j
  · exact accounts_of_search 'k' data_k list_k table_k found_k
  · exact accounts_of_search 'l' data_l list_l table_l found_l
  · exact accounts_of_search 'm' data_m list_m table_m found_m
  · exact accounts_of_search 'n' data_n list_n table_n found_n
  · exact accounts_of_search 'o' data_o list_o table_o found_o
  · exact accounts_of_search 'p' data_p list_p table_p found_p
  · exact accounts_of_search 'q' data_q list_q table_q found_q
  · exact accounts_of_search 'r' data_r list_r table_r found_r
  · exact accounts_of_search 's' data_s list_s table_s found_s
  · exact accounts_of_search 't' data_t list_t table_t found_t
  · exact accounts_of_search 'u' data_u list_u table_u found_u
  · exact accounts_of_search 'v' data_v list_v table_v found_v
  · exact accounts_of_search 'w' data_w list_w table_w found_w
  · exact accounts_of_search 'x' data_x list_x table_x found_x
  · exact accounts_of_search 'y' data_y list_y table_y found_y
  · exact accounts_of_search 'z' data_z list_z table_z found_z
theorem union_eq : (Finset.Icc 1 EndIndex).filter hits = (entries.flatMap Prod.snd).toFinset := by
  ext n
  have halph : entries.map Prod.fst = alphabet := rfl
  simp only [Finset.mem_filter,Finset.mem_Icc,List.mem_toFinset,List.mem_flatMap]
  constructor
  · rintro ⟨⟨hl,hu⟩,c,hc,hh⟩
    rw [← halph,List.mem_map] at hc
    obtain ⟨p,hp,hpc⟩ := hc
    exact ⟨p,hp,((account_all p hp) n).mpr ⟨hl,hu,hpc.symm ▸ hh⟩⟩
  · rintro ⟨p,hp,hm⟩
    obtain ⟨hl,hu,hc⟩ := ((account_all p hp) n).mp hm
    refine ⟨⟨hl,hu⟩,p.1,?_,hc⟩
    rw [← halph]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem rank_result : ((Finset.Icc 1 EndIndex).filter hits).card = 494 := by
  rw [union_eq]
  decide +kernel


end OMA.EnglishCounts

theorem OMA.solution : type_of% @OMA.S_oeis_a339753.main :=
  ⟨OMA.EnglishCounts.target_letter, OMA.EnglishCounts.rank_result⟩
