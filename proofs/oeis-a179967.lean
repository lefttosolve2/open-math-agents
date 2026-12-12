import OMAStatements.S_oeis_a179967
import Mathlib

/-!
# Manyama's two formulas for OEIS A179967

The sequence of R. H. Hardin counts permutations of 2n+9 labels with
adjacent differences greater than n. Seiichi Manyama conjectured the
closed form and rational generating function. The proof below uses the
registered permutation definition.

Root a directed cyclic order at a sentinel. Inserting the next vertex
into each possible edge gives a derivation on the polynomial of edge
weights. For n ≥ 6 the two new labels per step preserve a homogeneous
degree-eight space. The five coefficients with equal outer exponents
evolve by a fixed linear map and determine the count. Its recurrence
gives both formulas once the starting coefficients are known.

The starting coefficients are certified by twenty weighted insertions.
For n < 6 we count paths by their subset of vertices and last vertex.
The integer packing used in this finite calculation has disjoint lanes,
with the required coefficient bounds proved below.

The three by14 research chats developed this proof together.
-/

section
namespace A179967PathCounts

variable {V : Type*} [Fintype V] [DecidableEq V] (r : V → V → Prop) [DecidableRel r]

/- A word with specified first letter, exact visited set and number of
remaining letters. Reversing the word exchanges first and last endpoints. -/
def words : ℕ → Finset V → V → Finset (List V)
  | 0, S, j => if S = {j} then {[j]} else ∅
  | t+1, S, j =>
    if j ∈ S then
      (Finset.univ.filter (r j)).biUnion
        (fun i => (words t (S.erase j) i).image (List.cons j))
    else ∅

theorem head_of_mem {t S j l} (h : l ∈ words r t S j) : l.head? = some j := by
  cases t with
  | zero =>
    by_cases hs : S={j}
    · have he : l=[j] := by simpa [words,hs] using h
      simp [he]
    · simp [words,hs] at h
  | succ t =>
    by_cases hj : j ∈ S
    · simp only [words,if_pos hj,Finset.mem_biUnion,Finset.mem_image] at h
      obtain ⟨i,_,v,_,rfl⟩ := h
      rfl
    · simp [words,hj] at h

theorem cons_spec (t : ℕ) (S : Finset V) (j : V) (l : List V) :
    j :: l ∈ words r t S j ↔
    l.length=t ∧ (j::l).Nodup ∧ (j::l).toFinset=S ∧ (j::l).IsChain r := by
  induction t generalizing S j l with
  | zero =>
    cases l with
    | nil => by_cases hs : S={j} <;> simp_all [words,eq_comm]
    | cons i u => by_cases hs : S={j} <;> simp [words,hs]
  | succ t ih =>
    constructor
    · intro h
      by_cases hj : j ∈ S
      · simp only [words,if_pos hj,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,
          true_and,Finset.mem_image,List.cons.injEq,true_and] at h
        obtain ⟨i,hji,u,hu,rfl⟩ := h
        have hh := head_of_mem r hu
        cases u with
        | nil => contradiction
        | cons a u =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst a
          obtain ⟨hlen,hnod,hset,hchain⟩ := (ih _ _ _).mp hu
          have hj' : j ∉ i::u := by
            intro hm
            have hfin := List.mem_toFinset.mpr hm
            rw [hset] at hfin
            exact Finset.notMem_erase _ _ hfin
          refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hj',hnod⟩, ?_,
            List.isChain_cons_cons.mpr ⟨hji,hchain⟩⟩
          rw [List.toFinset_cons]
          rw [hset,Finset.insert_erase hj]
      · simp [words,hj] at h
    · rintro ⟨hlen,hnod,hset,hchain⟩
      cases l with
      | nil => contradiction
      | cons i u =>
        have hh := List.nodup_cons.mp hnod
        have hji := List.isChain_cons_cons.mp hchain
        rw [List.toFinset_cons] at hset
        have hj : j ∈ S := hset ▸ Finset.mem_insert_self _ _
        have hset' : (i::u).toFinset = S.erase j := by
          rw [← hset,Finset.erase_insert (by simpa using hh.1)]
        have hu := (ih (S.erase j) i u).mpr
          ⟨by simpa using hlen,hh.2,hset',hji.2⟩
        simp only [words,if_pos hj,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,
          true_and,Finset.mem_image,List.cons.injEq,true_and]
        exact ⟨i,hji.1,i::u,hu,rfl⟩

def count (t : ℕ) (S : Finset V) (j : V) := (words r t S j).card

theorem start (S : Finset V) (j : V) : count r 0 S j = if S={j} then 1 else 0 := by
  by_cases hs : S={j} <;> simp [count,words,hs]

theorem extend (t : ℕ) (S : Finset V) (j : V) :
    count r (t+1) S j = if j ∈ S then
      ∑ i ∈ Finset.univ.filter (r j), count r t (S.erase j) i else 0 := by
  by_cases hj : j ∈ S
  · simp only [count,words,if_pos hj]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.card_image_of_injective
      exact fun _ _ e => (List.cons.inj e).2
    · intro i _ i' _ hne
      apply Finset.disjoint_left.mpr
      intro l hi hi'
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hi'
      have ev := (List.cons.inj he).2
      subst v
      exact hne (Option.some.inj ((head_of_mem r hu).symm.trans (head_of_mem r hv)))
  · simp [count,words,hj]

end A179967PathCounts
end

section
noncomputable section
namespace A179967PathCounts
open OMA.S_oeis_a179967

private lemma perm_of_full {N : ℕ} (l : List (Fin N)) (len : l.length=N) (nod : l.Nodup) :
    ∃ p : Equiv.Perm (Fin N), List.ofFn (fun i => p i) = l := by
  let f : Fin N → Fin N := fun i => l.get (Fin.cast len.symm i)
  have fi : Function.Injective f := nod.injective_get.comp (Fin.cast_injective _)
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  refine ⟨p,?_⟩
  apply List.ext_getElem
  · simpa using len.symm
  · intro i hi hj
    simp [p,f]

def adjacent (n : ℕ) {N : ℕ} (j i : Fin N) : Prop :=
  (n : ℤ) < |(i.val:ℤ)-j.val|

instance decAdjacent (n N : ℕ) : DecidableRel (@adjacent n N) :=
  fun i j => inferInstanceAs (Decidable ((n:ℤ) < |(j.val:ℤ)-i.val|))

private theorem chain_adj (n : ℕ) {N : ℕ} (p : Equiv.Perm (Fin N)) :
    (List.ofFn (fun i => p i)).IsChain (adjacent n) ↔
      ∀ i j : Fin N, j.val+1=i.val → (n:ℤ) < |((p i).val:ℤ)-(p j).val| := by
  rw [List.isChain_ofFn]
  constructor
  · rintro h i j he
    have ht : j.val+1 < N := he ▸ i.isLt
    have hh := h j.val ht
    have eqv : (⟨j.val+1,ht⟩ : Fin N) = i := Fin.ext he
    simpa [adjacent,eqv] using hh
  · intro h i hi
    exact h ⟨i+1,hi⟩ ⟨i,by omega⟩ rfl

theorem registered_paths (n : ℕ) :
    a n = ∑ j : Fin (2*n+9), count (adjacent n) (2*n+8) Finset.univ j := by
  classical
  let N := 2*n+9
  let t := 2*n+8
  let r := @adjacent n N
  let F : Equiv.Perm (Fin N) → List (Fin N) := fun p => List.ofFn (fun i => p i)
  let G := Finset.univ.filter (fun p : Equiv.Perm (Fin N) => (F p).IsChain r)
  have hf : Function.Injective F := by
    intro p q hpq
    exact Equiv.ext (fun i => congrFun (List.ofFn_injective hpq) i)
  have hG : a n = G.card := by
    unfold a G
    congr 1
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (chain_adj n p).symm
  have board : G.image F =
      Finset.univ.biUnion (fun j : Fin N => words r t Finset.univ j) := by
    ext l
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      have hc := (Finset.mem_filter.mp hp).2
      have hn : (F p).Nodup := List.nodup_ofFn.mpr p.injective
      have hs : (F p).toFinset = Finset.univ := by
        ext j
        simp only [F,List.mem_toFinset,List.mem_ofFn,Finset.mem_univ,iff_true]
        exact p.surjective j
      have hl : (F p).length = N := List.length_ofFn
      generalize he : F p = l at hc hn hs hl ⊢
      cases l with
      | nil => simp [N] at hl
      | cons j u =>
        apply Finset.mem_biUnion.mpr
        refine ⟨j,Finset.mem_univ _,(cons_spec r t _ j u).mpr ⟨?_,hn,hs,hc⟩⟩
        simpa [N,t,Nat.add_assoc] using hl
    · intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
      have hd := head_of_mem r hj
      cases l with
      | nil => contradiction
      | cons i u =>
        simp only [List.head?_cons,Option.some.injEq] at hd
        subst i
        have H := (cons_spec r t _ j u).mp hj
        have hl : (j::u).length = N := by simp [H.1,N,t,Nat.add_assoc]
        obtain ⟨p,hp⟩ := perm_of_full (j::u) hl H.2.1
        change F p = j::u at hp
        exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp ▸ H.2.2.2⟩,hp⟩
  rw [hG,← Finset.card_image_of_injective G hf,board,Finset.card_biUnion]
  · rfl
  · intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro l hi hj
    exact h (Option.some.inj ((head_of_mem r hi).symm.trans (head_of_mem r hj)))

end A179967PathCounts
end

section
namespace A179967SubsetLaw

def neighbors (n j k : ℕ) : Prop := j+n < k ∨ k+n < j
instance (n j k : ℕ) : Decidable (neighbors n j k) :=
  inferInstanceAs (Decidable (j+n < k ∨ k+n < j))

/- Number of paths with t+1 vertices, used-label mask s, and final label j. -/
def paths (n N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,s,j => if s=2^j then 1 else 0
  | t+1,s,j => if s.testBit j then
      ∑ k ∈ Finset.range N, if neighbors n j k then paths n N t (s-2^j) k else 0
    else 0

def model (n : ℕ) :=
  let N:=2*n+9
  ∑ j ∈ Finset.range N, paths n N (N-1) (2^N-1) j

end A179967SubsetLaw
end

section
namespace A179967PathMasks
open A179967PathCounts A179967SubsetLaw
open OMA.S_oeis_a179967

def decode (N s : ℕ) : Finset (Fin N) := Finset.univ.filter (fun i => s.testBit i.val)

@[simp] theorem mem_decode {N s : ℕ} (j : Fin N) :
    j ∈ decode N s ↔ s.testBit j.val = true := by simp [decode]

theorem decode_full (N : ℕ) : decode N (2^N-1)=Finset.univ := by
  ext i
  simp [Nat.testBit_two_pow_sub_one,i.isLt]

theorem decode_single {N : ℕ} (j : Fin N) : decode N (2^j.val)={j} := by
  ext i
  simp [Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

theorem decode_inj {N s t : ℕ} (hs : s<2^N) (ht : t<2^N)
    (he : decode N s = decode N t) : s=t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<N
  · have hh : (⟨i,hi⟩ : Fin N) ∈ decode N s ↔ (⟨i,hi⟩ : Fin N) ∈ decode N t := by rw [he]
    apply Bool.eq_iff_iff.mpr
    simpa only [mem_decode] using hh
  · have hpow : 2^N ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hs.trans_le hpow),Nat.testBit_lt_two_pow (ht.trans_le hpow)]

theorem clear_bit (s j i : ℕ) (h : s.testBit j=true) :
    (s-2^j).testBit i = if i=j then false else s.testBit i := by
  let lo := s%2^j
  let q := s/2^j
  have hlo : lo<2^j := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpar : q%2=1 := of_decide_eq_true (Nat.testBit_eq_decide_div_mod_eq ▸ h)
  have hq : q=2*(q/2)+1 := by omega
  have hs : s=2^(j+1)*(q/2)+(2^j+lo) := calc
    s = lo + 2^j*q := (Nat.mod_add_div s (2^j)).symm
    _ = _ := by conv_lhs => rw [hq]
                rw [pow_succ]
                ring
  have hsub : s-2^j=2^(j+1)*(q/2)+lo := by omega
  have hlow : 2^j+lo<2^(j+1) := by rw [pow_succ]; omega
  have hlow' : lo<2^(j+1) := by omega
  rw [hsub,Nat.testBit_two_pow_mul_add _ hlow' i]
  conv_rhs => rw [hs,Nat.testBit_two_pow_mul_add _ hlow i]
  rcases lt_trichotomy i j with hij|rfl|hji
  · simp [hij.ne,show i<j+1 by omega,Nat.testBit_two_pow_add_gt hij]
  · simp [Nat.testBit_lt_two_pow hlo]
  · simp [hji.ne',show ¬i<j+1 by omega]

theorem decode_erase {N s : ℕ} (j : Fin N) (h : s.testBit j.val=true) :
    decode N (s-2^j.val)=(decode N s).erase j := by
  ext i
  rw [mem_decode,clear_bit _ _ _ h]
  by_cases he : i=j
  · simp [he]
  · have hv : i.val ≠ j.val := fun e => he (Fin.ext e)
    simp [he,hv]

theorem adj_iff (n : ℕ) {N : ℕ} (j k : Fin N) :
    adjacent n j k ↔ neighbors n j.val k.val := by
  unfold adjacent neighbors
  rw [lt_abs]
  omega

theorem paths_count (n N t s : ℕ) (hs : s<2^N) (j : Fin N) :
    paths n N t s j.val = count (adjacent n) t (decode N s) j := by
  induction t generalizing s j with
  | zero =>
    rw [paths,start]
    have he : s=2^j.val ↔ decode N s={j} := by
      rw [← decode_single j]
      exact ⟨fun h => congrArg _ h,decode_inj hs (Nat.pow_lt_pow_right (by decide) j.isLt)⟩
    simp only [he]
  | succ t ih =>
    rw [paths,extend]
    by_cases hb : s.testBit j.val=true
    · simp only [hb,mem_decode,ite_true]
      rw [Finset.sum_filter,← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hadj : adjacent n j k
      · simp only [if_pos hadj,if_pos ((adj_iff n j k).mp hadj)]
        rw [ih _ (lt_of_le_of_lt (Nat.sub_le _ _) hs),decode_erase j hb]
      · simp only [if_neg hadj,if_neg (fun h => hadj ((adj_iff n j k).mpr h))]
    · simp [hb]

theorem registered_model (n : ℕ) : a n = model n := by
  rw [registered_paths,model,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hb : 2^(2*n+9)-1 < 2^(2*n+9) := by have := Nat.two_pow_pos (2*n+9); omega
  rw [paths_count _ _ _ _ hb,decode_full]
  rfl

end A179967PathMasks
end

section
namespace A179967Series
open PowerSeries

def closed (n : ℕ) : ℚ :=
  (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
    - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n - 105 / 8192 * 8 ^ n

def predicted : ℕ → ℚ
  | 0 => 362880
  | 1 => 5296790
  | 2 => 88422296
  | 3 => 1634227958
  | 4 => 32096768008
  | 5 => 649347224736
  | n+6 => closed (n+6)

theorem predicted_large (n : ℕ) (hn : 5<n) : predicted n = closed n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+6 := ⟨n-6, by omega⟩
  rfl

noncomputable def den : PowerSeries ℚ := ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2)
noncomputable def num : PowerSeries ℚ := (362880 - 23733610 * X + 574782136 * X ^ 2 - 6066574082 * X ^ 3
        + 23063767496 * X ^ 4 + 1306804904 * X ^ 5 + 19195078240 * X ^ 6
        + 99691196928 * X ^ 7 + 5798373293056 * X ^ 8 + 140546260769280 * X ^ 9
        - 1838864889858048 * X ^ 10 : PowerSeries ℚ)

private theorem multiply_den (s : PowerSeries ℚ) : s * den =
  (s * X ^ 0) * C (1 : ℚ) + (s * X ^ 1) * C (-80 : ℚ) + (s * X ^ 2) * C (2508 : ℚ) + (s * X ^ 3) * C (-38336 : ℚ) + (s * X ^ 4) * C (283840 : ℚ) + (s * X ^ 5) * C (-806400 : ℚ) := by simp only [den, map_neg, map_ofNat, map_one] <;> ring

private theorem expand_num : num =
  C (362880 : ℚ) * X ^ 0 + C (-23733610 : ℚ) * X ^ 1 + C (574782136 : ℚ) * X ^ 2 + C (-6066574082 : ℚ) * X ^ 3 + C (23063767496 : ℚ) * X ^ 4 + C (1306804904 : ℚ) * X ^ 5 + C (19195078240 : ℚ) * X ^ 6 + C (99691196928 : ℚ) * X ^ 7 + C (5798373293056 : ℚ) * X ^ 8 + C (140546260769280 : ℚ) * X ^ 9 + C (-1838864889858048 : ℚ) * X ^ 10 := by simp only [num, map_neg, map_ofNat, map_one] <;> ring

def conv (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  (if 0 ≤ n then f (n-0) else 0) * (1) + (if 1 ≤ n then f (n-1) else 0) * (-80) + (if 2 ≤ n then f (n-2) else 0) * (2508) + (if 3 ≤ n then f (n-3) else 0) * (-38336) + (if 4 ≤ n then f (n-4) else 0) * (283840) + (if 5 ≤ n then f (n-5) else 0) * (-806400)

private theorem coeff_den (f : ℕ → ℚ) (n : ℕ) :
    coeff n (mk f * den) = conv f n := by
  rw [multiply_den]
  simp only [map_add, coeff_mul_C, coeff_mul_X_pow', coeff_mk, conv]

private theorem coeff_num (n : ℕ) : coeff n num =
  (if n = 0 then (362880:ℚ) else 0) + (if n = 1 then (-23733610:ℚ) else 0) + (if n = 2 then (574782136:ℚ) else 0) + (if n = 3 then (-6066574082:ℚ) else 0) + (if n = 4 then (23063767496:ℚ) else 0) + (if n = 5 then (1306804904:ℚ) else 0) + (if n = 6 then (19195078240:ℚ) else 0) + (if n = 7 then (99691196928:ℚ) else 0) + (if n = 8 then (5798373293056:ℚ) else 0) + (if n = 9 then (140546260769280:ℚ) else 0) + (if n = 10 then (-1838864889858048:ℚ) else 0) := by
  rw [expand_num]
  simp only [map_add, coeff_C_mul_X_pow]

theorem convolution_tail (k : ℕ) : conv predicted (k+11) = 0 := by
  unfold conv
  simp only [if_pos (by omega : 0 ≤ k+11), if_pos (by omega : 1 ≤ k+11),
    if_pos (by omega : 2 ≤ k+11), if_pos (by omega : 3 ≤ k+11),
    if_pos (by omega : 4 ≤ k+11), if_pos (by omega : 5 ≤ k+11)]
  simp only [show k+11-0=k+11 by omega, show k+11-1=k+10 by omega, show k+11-2=k+9 by omega, show k+11-3=k+8 by omega, show k+11-4=k+7 by omega, show k+11-5=k+6 by omega]
  repeat rw [predicted_large _ (by omega)]
  simp [closed, pow_add]
  ring

theorem series : (mk predicted) * den = num := by
  ext n
  rw [coeff_den, coeff_num]
  by_cases hn : n ≤ 10
  · interval_cases n <;> norm_num [conv, predicted, closed]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+11 := ⟨n-11, by omega⟩
    rw [convolution_tail]
    simp [show ∀ j ≤ 10, k+11 ≠ j by omega]

theorem registered_of_prediction (h : ∀ n : ℕ, (OMA.S_oeis_a179967.a n : ℚ) = predicted n) :
    type_of% @OMA.S_oeis_a179967.main := by
  constructor
  · intro n hn
    exact (h n).trans (predicted_large n hn)
  · simpa only [h, den, num] using series

end A179967Series
end

section
namespace A179967Finite

theorem zero : OMA.S_oeis_a179967.a 0 = 362880 := by
  classical
  unfold OMA.S_oeis_a179967.a
  have all (p : Equiv.Perm (Fin 9)) (i j : Fin 9) (hj : j.val+1=i.val) :
      (0:ℤ) < |((p i).val : ℤ)-((p j).val : ℤ)| := by
    apply abs_pos.mpr
    intro eqn
    have same : (p i).val=(p j).val := by omega
    have ij := p.injective (Fin.ext same)
    subst i
    omega
  change (Finset.univ.filter (fun p : Equiv.Perm (Fin 9) => _)).card=_
  calc
    _ = (Finset.univ : Finset (Equiv.Perm (Fin 9))).card := by
      apply congrArg Finset.card
      apply Finset.filter_true_of_mem
      exact fun q _ => all q
    _ = _ := by rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin]; decide
end A179967Finite
end

section
namespace A179967Lane
open A179967SubsetLaw

def span (w m : ℕ) := w*2^m

def join (d lo hi : ℕ) := 2^d*hi+lo

def pack (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,f => f 0
  | m+1,f => join (span w m) (pack w m f) (pack w m fun s => f (2^m+s))

theorem pack_congr (w m : ℕ) {f g : ℕ → ℕ} (h : ∀s<2^m,f s=g s) :
    pack w m f=pack w m g := by
  induction m generalizing f g with
  | zero => exact h 0 (by decide)
  | succ m ih =>
    simp only [pack]
    congr 1
    · exact ih (fun s hs => h s (by rw [pow_succ]; omega))
    · exact ih (fun s hs => h _ (by rw [pow_succ]; omega))

theorem pack_zero (w m : ℕ) : pack w m (fun _ => 0)=0 := by
  induction m <;> simp_all [pack,join]

theorem pack_add (w m : ℕ) (f g : ℕ → ℕ) :
    pack w m (fun s => f s+g s)=pack w m f+pack w m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [pack,ih,join]; ring

theorem pack_lt (w m : ℕ) (f : ℕ → ℕ) (h : ∀s<2^m,f s<2^w) :
    pack w m f < 2^(span w m) := by
  induction m generalizing f with
  | zero => simpa [span,pack] using h 0 (by decide)
  | succ m ih =>
    have l:=ih f (fun s hs => h s (by rw [pow_succ]; omega))
    have r:=ih (fun s => f (2^m+s)) (fun s hs => h _ (by rw [pow_succ]; omega))
    have width : span w (m+1)=span w m+span w m := by simp [span,pow_succ]; ring
    simp only [pack,join,width,pow_add]
    have := Nat.mul_le_mul_left (2^(span w m)) r
    rw [Nat.mul_succ] at this
    omega

theorem and_join {d a b x y : ℕ} (ha : a<2^d) (hb : b<2^d) :
    join d a x &&& join d b y = join d (a &&& b) (x &&& y) := by
  apply Nat.eq_of_testBit_eq; intro t
  have ab : (a &&& b)<2^d := lt_of_le_of_lt Nat.and_le_left ha
  simp only [join,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hb,Nat.testBit_two_pow_mul_add _ ab]
  split <;> rfl

def mask (w j : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => if j=m then 2^(span w m)-1 else
      let z:=mask w j m
      join (span w m) z z

def addVertex (w j m v : ℕ) := (v &&& mask w j m) <<< (span w j)

def lower (j : ℕ) (f : ℕ → ℕ) (s : ℕ) :=
    if s.testBit j then f (s-2^j) else 0

end A179967Lane
end

section
namespace A179967Lane
open A179967SubsetLaw

def fastMask (w j : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => if j=m then (1 <<< span w m)-1 else
      let z:=fastMask w j m
      (z <<< span w m)+z

theorem fastMask_eq (w j m : ℕ) : fastMask w j m=mask w j m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [fastMask,mask,join,ih,Nat.shiftLeft_eq,Nat.mul_comm]

def fastAdd (w j m v : ℕ) := (v &&& fastMask w j m) <<< span w j

theorem fastAdd_eq (w j m v : ℕ) : fastAdd w j m v=addVertex w j m v := by
  simp [fastAdd,addVertex,fastMask_eq]

def step (n N w : ℕ) (vs : List ℕ) : List ℕ :=
  (List.range N).map fun j =>
    fastAdd w j N (((List.range N).map fun k =>
      if neighbors n j k then vs.getD k 0 else 0).sum)

def run (n N w : ℕ) : ℕ → List ℕ
  | 0 => (List.range N).map fun j => 1 <<< span w j
  | t+1 => step n N w (run n N w t)

def answer (n : ℕ) :=
  let N:=2*n+9
  let w:=5*N
  (run n N w (N-1)).sum >>> (w*(2^N-1))

end A179967Lane
end

section
namespace A179967Lane
set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem small1 : answer 1=5296790 := by decide +kernel
set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem small2 : answer 2=88422296 := by decide +kernel
set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem small3 : answer 3=1634227958 := by decide +kernel
set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem small4 : answer 4=32096768008 := by decide +kernel
set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem small5 : answer 5=649347224736 := by decide +kernel
end A179967Lane
end

section
namespace A179967SmallBridge
open OMA.S_oeis_a179967 A179967PathMasks A179967SubsetLaw A179967Lane

theorem small_of_lane
    (lane : ∀ n, 0<n → n<6 → model n=answer n) (n : ℕ) (hn : n<6) :
    (a n : ℚ) = A179967Series.predicted n := by
  by_cases hz : n=0
  · subst n
    rw [A179967Finite.zero]
    rfl
  · rw [registered_model,lane n (by omega) hn]
    have hp : 0<n := Nat.pos_of_ne_zero hz
    interval_cases n
    · rw [small1]; rfl
    · rw [small2]; rfl
    · rw [small3]; rfl
    · rw [small4]; rfl
    · rw [small5]; rfl

end A179967SmallBridge
end

section
namespace A179967Lane
open A179967SubsetLaw

theorem path_bound (n N t s j : ℕ) : paths n N t s j ≤ N^t := by
  induction t generalizing s j with
  | zero => simp [paths]; split <;> omega
  | succ t ih =>
    simp only [paths]
    split
    · calc
        _ ≤ ∑ k ∈ Finset.range N, N^t := by
          apply Finset.sum_le_sum; intro k _
          split <;> simp [ih]
        _ = _ := by simp [pow_succ,Nat.mul_comm]
    · exact Nat.zero_le _

theorem whole_bound (n N t s : ℕ) :
    (∑ k ∈ Finset.range N,paths n N t s k) ≤ N^(t+1) := by
  calc
    _ ≤ ∑ k ∈ Finset.range N,N^t := Finset.sum_le_sum (fun k _ => path_bound ..)
    _ = _ := by simp [pow_succ,Nat.mul_comm]

theorem width_bound (N t : ℕ) (lo : 0<N) (hi : N<32) (ht : t≤N) :
    N^t < 2^(5*N) := by
  calc
    N^t ≤ N^N := Nat.pow_le_pow_right lo ht
    _ < 32^N := Nat.pow_lt_pow_left hi (by omega)
    _ = _ := by rw [Nat.pow_mul]

theorem sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).sum=∑ k∈Finset.range N, f k := by
  induction N with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,Finset.sum_range_succ]

theorem sum_pack {α : Type*} (w m : ℕ) (l : List α) (f : α → ℕ → ℕ) :
    (l.map (fun i => pack w m (f i))).sum=pack w m (fun s => (l.map (fun i => f i s)).sum) := by
  induction l with
  | nil => simp [pack_zero]
  | cons x xs ih => simp [ih,pack_add]

theorem listLookup (f : ℕ → ℕ) {N k : ℕ} (h : k<N) :
    ((List.range N).map f).getD k 0 = f k := by
  simp [List.getD,List.getElem?_eq_getElem,h]

end A179967Lane
end

section
namespace A179967Lane

theorem mask_lt (w j m : ℕ) : mask w j m < 2^(span w m) := by
  induction m with
  | zero => simp [mask]
  | succ m ih =>
    have d : span w (m+1)=span w m+span w m := by simp [span,pow_succ]; ring
    simp only [mask,d,pow_add]
    have bp : 0 < 2^(span w m) := Nat.two_pow_pos _
    split
    · have := Nat.le_mul_of_pos_right (2^(span w m)) bp
      omega
    · have le:=Nat.mul_le_mul_left (2^(span w m)) ih
      rw [Nat.mul_succ] at le
      unfold join
      omega

private theorem lower_high (f : ℕ → ℕ) (j m s : ℕ) (hj : j < m) :
    lower j f (2^m+s)=lower j (fun b => f (2^m+b)) s := by
  unfold lower
  rw [Nat.testBit_two_pow_add_gt hj s]
  split <;> rename_i hs
  · have lb : 2^j ≤ s := by
      by_contra! h
      simp [Nat.testBit_lt_two_pow h] at hs
    exact congrArg f (Nat.add_sub_assoc lb _)
  · rfl

private theorem lower_bounded (f : ℕ → ℕ) (j m s w : ℕ) (hs : s<2^m)
    (h : ∀k<2^m, f k<2^w) : lower j f s<2^w := by
  unfold lower
  split
  · exact h _ (lt_of_le_of_lt (Nat.sub_le _ _) hs)
  · exact Nat.two_pow_pos _

theorem addVertex_pack (w j m : ℕ) (hj : j < m) (f : ℕ → ℕ)
    (h : ∀s<2^m,f s<2^w) :
    addVertex w j m (pack w m f)=pack w m (lower j f) := by
  induction m generalizing f with
  | zero => omega
  | succ m ih =>
    have low (s : ℕ) (hs : s<2^m) : f s<2^w := h _ (by rw [pow_succ]; omega)
    have hi (s : ℕ) (hs : s<2^m) : f (2^m+s)<2^w := h _ (by rw [pow_succ]; omega)
    by_cases last : j=m
    · subst j
      have left : pack w m (lower m f)=0 := by
        rw [←pack_zero w m]
        apply pack_congr
        intro s hs
        simp [lower,Nat.testBit_lt_two_pow hs]
      have right : pack w m (fun s => lower m f (2^m+s))=pack w m f := by
        apply pack_congr; intro s hs
        simp [lower,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hs]
      simp only [addVertex,mask,if_pos rfl,pack,Nat.and_two_pow_sub_one_eq_mod,left,right]
      simp [join,Nat.shiftLeft_eq,Nat.add_mod,Nat.mod_eq_of_lt (pack_lt w m f low),Nat.mul_comm]
    · have jm : j < m := by omega
      have a:=ih jm f low
      have b:=ih jm (fun s => f (2^m+s)) hi
      have tail : pack w m (fun s => lower j f (2^m+s))=
          pack w m (lower j fun s => f (2^m+s)) := by
        apply pack_congr; intro s _; exact lower_high f j m s jm
      simp only [addVertex,Nat.shiftLeft_eq] at a b
      simp only [addVertex,pack,mask,if_neg last,Nat.shiftLeft_eq,
        and_join (pack_lt w m f low) (mask_lt w j m),tail]
      simp only [join,Nat.add_mul,←Nat.mul_assoc] at *
      rw [←a,←b]
      ring

end A179967Lane
end

section
namespace A179967Lane

theorem pack_one (w m a : ℕ) (ha : a < 2^m) :
    pack w m (fun s => if s=a then 1 else 0)=2^(w*a) := by
  induction m generalizing a with
  | zero => have : a=0 := by simpa using ha
            simp [this,pack]
  | succ m ih =>
    rw [pow_succ] at ha
    unfold pack
    by_cases lo : a<2^m
    · have nil : pack w m (fun s => if 2^m+s=a then 1 else 0)=0 := by
        apply Eq.trans _ (pack_zero w m)
        apply pack_congr; intro s _
        exact if_neg (by omega)
      rw [ih _ lo,nil]; simp [join]
    · have nil : pack w m (fun s => if s=a then 1 else 0)=0 := by
        apply Eq.trans _ (pack_zero w m)
        apply pack_congr; intro s hs
        exact if_neg (by omega)
      have rem : a-2^m<2^m := by omega
      have tail : pack w m (fun s => if 2^m+s=a then 1 else 0)=
          pack w m (fun s => if s=a-2^m then 1 else 0) := by
        apply pack_congr; intro s _
        split_ifs <;> omega
      rw [nil,tail,ih _ rem]
      simp only [join,span,Nat.add_zero,←pow_add,←Nat.mul_add]
      congr 2
      omega

theorem pack_top (w m : ℕ) (f : ℕ → ℕ) (h : ∀s<2^m,f s<2^w) :
    pack w m f >>> (w*(2^m-1)) = f (2^m-1) := by
  simp only [Nat.shiftRight_eq_div_pow]
  induction m generalizing f with
  | zero => simp [pack]
  | succ m ih =>
    have p2 : 0 < 2^m := Nat.two_pow_pos _
    have eqn : 2^(m+1)-1=2^m+(2^m-1) := by rw [pow_succ]; omega
    have l : ∀s<2^m,f s<2^w := fun s hs => h _ (by rw [pow_succ]; omega)
    have r : ∀s<2^m,f (2^m+s)<2^w := fun s hs => h _ (by rw [pow_succ]; omega)
    rw [eqn,Nat.mul_add,pow_add,←Nat.div_div_eq_div_mul]
    have bound : pack w m f < 2^(w*2^m) := pack_lt w m f l
    simp only [pack,join,span,Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt bound,Nat.add_zero]
    exact ih _ r

end A179967Lane
end

section
namespace A179967Lane
open A179967SubsetLaw

private theorem packed_neighbors (n N w t j : ℕ) :
    ((List.range N).map fun k => if neighbors n j k then
      ((List.range N).map (fun i => pack w N (fun s => paths n N t s i))).getD k 0 else 0).sum =
      pack w N (fun s => ∑ k∈Finset.range N, if neighbors n j k then paths n N t s k else 0) := by
  let F : ℕ → ℕ → ℕ := fun k s => if neighbors n j k then paths n N t s k else 0
  calc
    _ = ((List.range N).map (fun k => pack w N (F k))).sum := by
      congr 1
      apply List.map_congr_left; intro k hk
      have small := List.mem_range.mp hk
      rw [listLookup _ small]
      by_cases yes : neighbors n j k <;> simp [F,yes,pack_zero]
    _ = pack w N (fun s => ((List.range N).map (fun k => F k s)).sum) := sum_pack ..
    _ = _ := by apply pack_congr; intro s _; exact sum_range ..

theorem run_pack (n N t : ℕ) (lo : 0<N) (hi : N<32) (ht : t < N) :
    run n N (5*N) t =
      (List.range N).map (fun j => pack (5*N) N (fun s => paths n N t s j)) := by
  induction t with
  | zero =>
    apply List.map_congr_left; intro j hj
    have bit : 2^j<2^N := Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hj)
    simpa [span,paths,Nat.shiftLeft_eq] using (pack_one (5*N) N (2^j) bit).symm
  | succ t ih =>
    rw [run,ih (by omega)]
    unfold step
    apply List.map_congr_left; intro j hj
    rw [packed_neighbors,fastAdd_eq]
    have fit (s : ℕ) (_h : s<2^N) :
        (∑ k∈Finset.range N, if neighbors n j k then paths n N t s k else 0) < 2^(5*N) := by
      apply lt_of_le_of_lt _ (width_bound N (t+1) lo hi (by omega))
      exact le_trans (Finset.sum_le_sum (fun k _ => by split_ifs <;> simp)) (whole_bound n N t s)
    rw [addVertex_pack _ _ _ (List.mem_range.mp hj) _ fit]
    rfl

theorem answer_eq (n : ℕ) (small : 2*n+9 < 32) : answer n = model n := by
  let N:=2*n+9
  have lo : 0<N := by dsimp [N]; omega
  unfold answer model
  change (run n N (5*N) (N-1)).sum >>> (5*N*(2^N-1))=_
  rw [run_pack _ _ _ lo small (by omega),sum_pack]
  have fit (s : ℕ) (_h : s<2^N) :
      ((List.range N).map (fun k => paths n N (N-1) s k)).sum < 2^(5*N) := by
    rw [sum_range]
    exact lt_of_le_of_lt (whole_bound ..) (width_bound _ _ lo small (by omega))
  rw [pack_top _ _ _ fit, sum_range]

end A179967Lane
end

section
noncomputable section
namespace A179967Block
open MvPolynomial
abbrev Poly := MvPolynomial (Fin 3) ℤ
def idx (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
def at3 (a b c : ℕ) (p : Poly) := coeff (idx a b c) p

noncomputable def step (p : Poly) : Poly :=
  pderiv 0 (X 0 ^ 2 * pderiv 0 p + X 0 * X 1 * pderiv 1 p + X 1 ^ 2 * pderiv 2 p)

@[simp] lemma at3_add (a b c : ℕ) (p q : Poly) :
    at3 a b c (p+q) = at3 a b c p + at3 a b c q := coeff_add _ _ _

private lemma next_idx_0 (a b c : ℕ) :
    idx (a+1) b c = idx a b c + Finsupp.single 0 1 := by
  ext j
  fin_cases j <;> simp [idx]

@[simp] lemma at3_diff_0 (a b c : ℕ) (p : Poly) :
    at3 a b c (pderiv 0 p) = at3 (a+1) b c p * ((a:ℤ)+1) := by
  simp only [at3, coeff_pderiv, ← next_idx_0]
  simp [idx]

@[simp] lemma at3_mul_succ_0 (a b c : ℕ) (p : Poly) :
    at3 (a+1) b c (X 0 * p) = at3 a b c p := by
  unfold at3
  rw [next_idx_0, add_comm (idx a b c), coeff_X_mul]

@[simp] lemma at3_mul_zero_0 (b c : ℕ) (p : Poly) :
    at3 0 b c (X 0 * p) = 0 := by
  simp [at3, coeff_X_mul', Finsupp.mem_support_iff, idx]

private lemma next_idx_1 (a b c : ℕ) :
    idx a (b+1) c = idx a b c + Finsupp.single 1 1 := by
  ext j
  fin_cases j <;> simp [idx]

@[simp] lemma at3_diff_1 (a b c : ℕ) (p : Poly) :
    at3 a b c (pderiv 1 p) = at3 a (b+1) c p * ((b:ℤ)+1) := by
  simp only [at3, coeff_pderiv, ← next_idx_1]
  simp [idx]

@[simp] lemma at3_mul_succ_1 (a b c : ℕ) (p : Poly) :
    at3 a (b+1) c (X 1 * p) = at3 a b c p := by
  unfold at3
  rw [next_idx_1, add_comm (idx a b c), coeff_X_mul]

@[simp] lemma at3_mul_zero_1 (a c : ℕ) (p : Poly) :
    at3 a 0 c (X 1 * p) = 0 := by
  simp [at3, coeff_X_mul', Finsupp.mem_support_iff, idx]

private lemma next_idx_2 (a b c : ℕ) :
    idx a b (c+1) = idx a b c + Finsupp.single 2 1 := by
  ext j
  fin_cases j <;> simp [idx]

@[simp] lemma at3_diff_2 (a b c : ℕ) (p : Poly) :
    at3 a b c (pderiv 2 p) = at3 a b (c+1) p * ((c:ℤ)+1) := by
  simp only [at3, coeff_pderiv, ← next_idx_2]
  simp [idx]

@[simp] lemma at3_mul_succ_2 (a b c : ℕ) (p : Poly) :
    at3 a b (c+1) (X 2 * p) = at3 a b c p := by
  unfold at3
  rw [next_idx_2, add_comm (idx a b c), coeff_X_mul]

@[simp] lemma at3_mul_zero_2 (a b : ℕ) (p : Poly) :
    at3 a b 0 (X 2 * p) = 0 := by
  simp [at3, coeff_X_mul', Finsupp.mem_support_iff, idx]


def coords (p : Poly) (i : Fin 5) : ℤ := at3 i.val (8-2*i.val) i.val p

def advance (v : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![8*v 0 + v 1, 14*v 1 + 4*v 2, 18*v 2 + 9*v 3, 20*v 3 + 16*v 4, 20*v 4]

/- Only the five balanced degree-eight coefficients contribute to their
successors. This identity itself holds for every polynomial. -/
theorem coords_step (p : Poly) : coords (step p) = advance (coords p) := by
  funext i
  fin_cases i <;> norm_num [coords,advance,step,pow_two,mul_assoc] <;> ring

theorem eliminate (v : Fin 5 → ℤ) :
    (advance^[5] v) 0 - 80 * (advance^[4] v) 0 + 2508 * (advance^[3] v) 0
      - 38336 * (advance^[2] v) 0 + 283840 * (advance v) 0 - 806400 * v 0 = 0 := by
  simp [Function.iterate_succ_apply', advance]
  ring

end A179967Block
end

section
namespace A179967Final
open A179967Series A179967Block

theorem reach {v : ℕ → Fin 5 → ℤ} (hv : ∀ n, v (n+1) = advance (v n)) (k j : ℕ) :
    v (k+j) = advance^[j] (v k) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, hv, ih, Function.iterate_succ_apply']

theorem recurrence {v : ℕ → Fin 5 → ℤ} (hv : ∀ n, v (n+1) = advance (v n)) (k : ℕ) :
    v (k+5) 0 - 80*v (k+4) 0 + 2508*v (k+3) 0 - 38336*v (k+2) 0
      + 283840*v (k+1) 0 - 806400*v k 0 = 0 := by
  simpa only [reach hv k 5,reach hv k 4,reach hv k 3,reach hv k 2,hv k] using eliminate (v k)

theorem predicted_rec (k : ℕ) :
    predicted (k+11) - 80*predicted (k+10) + 2508*predicted (k+9)
      - 38336*predicted (k+8) + 283840*predicted (k+7) - 806400*predicted (k+6) = 0 := by
  repeat rw [predicted_large _ (by omega)]
  simp [closed,pow_add]
  ring

theorem equal_of_seed (g : ℕ → ℤ)
    (seed : ∀ n < 11, (g n : ℚ) = predicted n)
    (rec : ∀ k, g (k+11) - 80*g (k+10) + 2508*g (k+9) - 38336*g (k+8)
      + 283840*g (k+7) - 806400*g (k+6) = 0) :
    ∀ n, (g n : ℚ) = predicted n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 11
    · exact seed n hn
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+11 := ⟨n-11,by omega⟩
      have hq : (g (k+11) : ℚ) - 80*g (k+10) + 2508*g (k+9) - 38336*g (k+8)
          + 283840*g (k+7) - 806400*g (k+6) = 0 := by exact_mod_cast rec k
      rw [ih (k+10) (by omega),ih (k+9) (by omega),ih (k+8) (by omega),
          ih (k+7) (by omega),ih (k+6) (by omega)] at hq
      linarith [predicted_rec k]

theorem registered_of_transfer (v : ℕ → Fin 5 → ℤ)
    (seed : ∀ n < 11, (OMA.S_oeis_a179967.a n : ℚ) = predicted n)
    (orbit : ∀ k, v (k+1) = advance (v k))
    (count : ∀ k, (OMA.S_oeis_a179967.a (k+6) : ℤ) = v k 0) :
    type_of% @OMA.S_oeis_a179967.main := by
  apply registered_of_prediction
  have H := equal_of_seed (fun n => (OMA.S_oeis_a179967.a n : ℤ))
    (by simpa only [Int.cast_natCast] using seed)
    (by
      intro k
      have hc := recurrence orbit k
      rw [← count (k+5),← count (k+4),← count (k+3),← count (k+2),← count (k+1),← count k] at hc
      simpa only [Nat.add_assoc] using hc)
  simpa only [Int.cast_natCast] using H

end A179967Final
end

section
noncomputable section
namespace A179967Block
open MvPolynomial

def supported8 (p : Poly) := ∀ a b c : ℕ, a+b+c ≠ 8 → at3 a b c p = 0

theorem supported_of_homogeneous {p : Poly} (h : p.IsHomogeneous 8) : supported8 p := by
  intro a b c hne
  apply h.coeff_eq_zero
  simpa [idx] using hne

theorem at3_step (p : Poly) (a b c : ℕ) :
    at3 a b c (step p) = ((a:ℤ)+b)*(a+1)*at3 a b c p +
      (if 2 ≤ b then ((a:ℤ)+1)*(c+1)*at3 (a+1) (b-2) (c+1) p else 0) := by
  unfold step
  rw [at3_diff_0]
  cases a <;> rcases b with _ | _ | b <;>
    simp only [pow_two,mul_assoc,at3_add,at3_mul_succ_0,at3_mul_zero_0,
      at3_mul_succ_1,at3_mul_zero_1,at3_diff_0,at3_diff_1,at3_diff_2] <;>
    simp <;> push_cast <;> ring

theorem supported_step {p : Poly} (h : supported8 p) : supported8 (step p) := by
  intro a b c hne
  rw [at3_step,h a b c hne]
  by_cases hb : 2 ≤ b
  · rw [if_pos hb, h (a+1) (b-2) (c+1) (by omega)]
    ring
  · simp [hb]

def finish (p : Poly) : ℤ := eval ![0,1,0] p

private theorem idx_eta (s : Fin 3 →₀ ℕ) : idx (s 0) (s 1) (s 2) = s := by
  ext i
  fin_cases i <;> simp [idx]

private theorem terminal_monomial (s : Fin 3 →₀ ℕ) (u : ℤ) :
    finish (monomial s u) = if s 0 = 0 ∧ s 2 = 0 then u else 0 := by
  rw [finish, eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ]
  by_cases h0 : s 0 = 0 <;> by_cases h2 : s 2 = 0 <;> simp_all

theorem finish_eq {p : Poly} (h : supported8 p) : finish p = coords p 0 := by
  classical
  let s0 := idx 0 8 0
  have hsum : finish p = ∑ s ∈ p.support, finish (monomial s (coeff s p)) := by
    unfold finish
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hsum, Finset.sum_eq_single s0]
  · simp [terminal_monomial,s0,idx,coords,at3]
  · intro s hs hne
    rw [terminal_monomial]
    split_ifs with hz
    · obtain ⟨h0,h2⟩ := hz
      have h1 : s 1 ≠ 8 := by
        intro he
        apply hne
        simpa [s0,h0,h2,he] using (idx_eta s).symm
      have H := h (s 0) (s 1) (s 2) (by omega)
      simpa [at3,idx_eta] using H
    · rfl
  · intro h0
    simp [MvPolynomial.notMem_support_iff.mp h0,finish]

end A179967Block
end

section
noncomputable section
namespace A179967Certificate
open A179967Block A179967Final A179967Series

def first : Fin 5 → ℤ :=
  ![13291588850304,166437423031296,270172312935168,73385357857920,1586430231552]

theorem five (j : ℕ) (hj : j < 5) :
    ((advance^[j] first 0 : ℤ) : ℚ) = predicted (j+6) := by
  interval_cases j <;> decide +kernel

theorem of_coordinates
    (P : ℕ → Poly)
    (base : supported8 (P 0))
    (first_eq : coords (P 0) = first)
    (pair : ∀ k, P (k+1) = step (P k))
    (actual : ∀ k, (OMA.S_oeis_a179967.a (k+6) : ℤ) = finish (P k))
    (small : ∀ n < 6, (OMA.S_oeis_a179967.a n : ℚ) = predicted n) :
    type_of% @OMA.S_oeis_a179967.main := by
  let v := fun k => coords (P k)
  have orbit : ∀ k, v (k+1) = advance (v k) := by
    intro k
    exact (congrArg coords (pair k)).trans (coords_step _)
  have count : ∀ k, (OMA.S_oeis_a179967.a (k+6) : ℤ) = v k 0 := by
    intro k
    rw [actual]
    apply finish_eq
    induction k with
    | zero => exact base
    | succ k ih => rw [pair]; exact supported_step ih
  apply registered_of_transfer v _ orbit count
  intro n hn
  by_cases hl : n < 6
  · exact small n hl
  obtain ⟨j,rfl⟩ : ∃ j, n=j+6 := ⟨n-6,by omega⟩
  have hv : v j = advance^[j] first := by
    simpa only [Nat.zero_add, show v 0 = first from first_eq] using reach orbit 0 j
  have hj := count j
  rw [hv] at hj
  exact (show (OMA.S_oeis_a179967.a (j+6) : ℚ) = (advance^[j] first 0 : ℤ) by exact_mod_cast hj).trans
    (five j (by omega))

end A179967Certificate
end

section
namespace A179967Insertion

variable {V R : Type*} [CommSemiring R]

def weight (W : V → V → R) (s e : V) : List V → R
  | [] => W s e
  | v :: vs => W s v * weight W v e vs

def cycles (W : V → V → R) (s : V) (vs : List V) : R :=
  (vs.permutations'.map (weight W s s)).sum

private lemma scaleSum {α : Type*} (c : R) (f : α → R) (l : List α) :
    (l.map fun i => c * f i).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

private lemma mapSum {α : Type*} (D : R →+ R) (f : α → R) (l : List α) :
    (l.map fun i => D (f i)).sum = D (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma flatSum {α β : Type*} (f : β → R) (g : α → List β) (l : List α) :
    ((l.flatMap g).map f).sum = (l.map fun i => ((g i).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

variable {P : V → Prop} {W W' : V → V → R} {s e x : V}

private lemma weight_eq (hold : ∀ u v, P u → P v → W' u v = W u v)
    (hs : P s) (he : P e) {l : List V} (hl : ∀ v ∈ l, P v) :
    weight W' s e l = weight W s e l := by
  induction l generalizing s with
  | nil => exact hold s e hs he
  | cons v vs ih =>
    have hv := hl v (List.mem_cons_self ..)
    simp only [weight, hold s v hs hv, ih hv (fun a ha => hl a (List.mem_cons_of_mem _ ha))]

theorem oneWord (D : R →+ R) (mulD : ∀ a b, D (a*b) = D a*b+a*D b)
    (hold : ∀ u v, P u → P v → W' u v = W u v)
    (edge : ∀ u v, P u → P v → W' u x * W' x v = D (W u v))
    (hs : P s) (he : P e) {l : List V} (hl : ∀ v ∈ l, P v) :
    ((List.permutations'Aux x l).map (weight W' s e)).sum = D (weight W s e l) := by
  induction l generalizing s with
  | nil => simpa [weight] using edge s e hs he
  | cons v vs ih =>
    have hv := hl v (List.mem_cons_self ..)
    have hvs : ∀ a ∈ vs, P a := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons,
      weight, Function.comp_def]
    rw [scaleSum, ih hv hvs, weight_eq hold hv he hvs, hold s v hs hv,
      ← mul_assoc, edge s v hs hv, mulD]

theorem insert (D : R →+ R) (mulD : ∀ a b, D (a*b) = D a*b+a*D b)
    (hold : ∀ u v, P u → P v → W' u v = W u v)
    (edge : ∀ u v, P u → P v → W' u x * W' x v = D (W u v))
    (hs : P s) {vs : List V} (hvs : ∀ v ∈ vs, P v) :
    cycles W' s (x :: vs) = D (cycles W s vs) := by
  simp only [cycles, List.permutations', flatSum]
  rw [← mapSum]
  congr 1
  apply List.map_congr_left
  intro l hl
  have hperm := List.mem_permutations'.mp hl
  exact oneWord D mulD hold edge hs hs (fun v hv => hvs v (hperm.mem_iff.mp hv))

end A179967Insertion
end

section
noncomputable section
namespace A179967Weights

abbrev Poly := MvPolynomial (Fin 3) ℤ
abbrev x : Poly := MvPolynomial.X 0
abbrev w : Poly := MvPolynomial.X 1
abbrev z : Poly := MvPolynomial.X 2

def dLow : Poly →+ Poly where
  toFun f := x^2*MvPolynomial.pderiv 0 f+x*w*MvPolynomial.pderiv 1 f+w^2*MvPolynomial.pderiv 2 f
  map_zero' := by simp
  map_add' f g := by simp [mul_add]; ring

def dHigh : Poly →+ Poly := (MvPolynomial.pderiv 0).toLinearMap.toAddMonoidHom

theorem low_mul (a b : Poly) : dLow (a*b) = dLow a*b+a*dLow b := by
  simp only [dLow, AddMonoidHom.coe_mk, ZeroHom.coe_mk, MvPolynomial.pderiv_mul]
  ring

theorem high_mul (a b : Poly) : dHigh (a*b) = dHigh a*b+a*dHigh b :=
  MvPolynomial.pderiv_mul

inductive Vertex
  | sentinel
  | low (i : ℕ)
  | high (i : ℕ)
  | tail (t : Fin 7)
  deriving DecidableEq
open Vertex

def adj : Vertex → Vertex → ℤ
  | sentinel, _ | _, sentinel => 1
  | low i, high j | high j, low i => if i ≤ j then 1 else 0
  | low _, tail _ | tail _, low _ => 1
  | high i, tail t | tail t, high i => if i ≤ t.val then 1 else 0
  | _, _ => 0

def h : Vertex → ℤ
  | sentinel | low _ => 1
  | _ => 0

def l : Vertex → ℤ
  | sentinel | tail _ => 1
  | _ => 0

def edge (u v : Vertex) : Poly :=
  MvPolynomial.C (adj u v) + x * MvPolynomial.C (h u * h v) +
    (w-1) * MvPolynomial.C (h u*l v+l u*h v) + z * MvPolynomial.C (l u*l v)

def before (i : ℕ) : Vertex → Prop
  | high j | low j => j < i
  | _ => True

lemma dLow_edge (u v : Vertex) : dLow (edge u v) =
    (x * MvPolynomial.C (h u) + w * MvPolynomial.C (l u)) *
    (x * MvPolynomial.C (h v) + w * MvPolynomial.C (l v)) := by
  simp [dLow, edge, x, w, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
    Fin.isValue, map_mul, map_add]
  ring

lemma dHigh_edge (u v : Vertex) : dHigh (edge u v) = MvPolynomial.C (h u * h v) := by
  simp [dHigh, edge, x, w, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]

lemma edge_comm (u v : Vertex) : edge u v = edge v u := by
  have ha : adj u v = adj v u := by cases u <;> cases v <;> rfl
  simp only [edge, ha, map_mul, map_add]
  ring

lemma newLow (i : ℕ) (u : Vertex) (hu : before i u) :
    edge u (low i) = x * MvPolynomial.C (h u) + w * MvPolynomial.C (l u) := by
  cases u <;> simp_all [edge, adj, h, l, before] <;> ring

lemma newHigh (i : ℕ) (hi : 7 ≤ i) (u : Vertex)
    (hu : before i u ∨ u = low i) : edge u (high i) = MvPolynomial.C (h u) := by
  cases u with
  | sentinel => simp [edge, adj, h, l]
  | high j => simp [edge, adj, h, l]
  | low j =>
    have hj : j ≤ i := by rcases hu with hj | hj <;> simp_all [before] <;> omega
    simp [edge, adj, h, l, hj]
  | tail t =>
    have ht : ¬ i ≤ t.val := by omega
    simp [edge, adj, h, l, ht]

end A179967Weights
end

section
noncomputable section
namespace A179967Stationary
open A179967Weights A179967Insertion A179967Weights.Vertex

/- First the seven designated high labels, then insert each low/high pair. -/
def labels : ℕ → List Vertex
  | 0 => (List.finRange 7).map tail
  | k+1 => high k :: low k :: labels k

theorem labels_old (k : ℕ) : ∀ u ∈ labels k, before k u := by
  induction k with
  | zero => simp [labels, before]
  | succ k ih =>
    intro u hu
    simp only [labels, List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · simp [before]
    · simp [before]
    · have huv := ih u hu
      cases u <;> simp_all [before] <;> omega

def poly (k : ℕ) : Poly := cycles edge sentinel (labels k)

theorem step (k : ℕ) (hk : 7 ≤ k) : poly (k+1) = dHigh (dLow (poly k)) := by
  have hL : cycles edge sentinel (low k :: labels k) = dLow (poly k) := by
    apply insert (P := before k) dLow low_mul (fun _ _ _ _ => rfl)
    · intro u v hu hv
      rw [edge_comm (low k) v, newLow k u hu, newLow k v hv, dLow_edge]
    · trivial
    · exact labels_old k
  change cycles edge sentinel (high k :: low k :: labels k) = dHigh (dLow (poly k))
  rw [← hL]
  apply insert (P := fun u => before k u ∨ u = low k) dHigh high_mul (fun _ _ _ _ => rfl)
  · intro u v hu hv
    rw [edge_comm (high k) v, newHigh k hk u hu, newHigh k hk v hv, dHigh_edge, map_mul]
  · exact Or.inl trivial
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Or.inr rfl
    · exact Or.inl (labels_old k v hv)

end A179967Stationary
end

section
namespace A179967PermutationLists
open A179967Insertion

theorem permSum {V R : Type*} [AddCommMonoid R] {n : ℕ} {vs : List V}
    (f : Fin n → V) (hf : Function.Injective f) (hvs : vs.Perm (List.ofFn f))
    (F : List V → R) :
    (vs.permutations'.map F).sum = ∑ p : Equiv.Perm (Fin n), F (List.ofFn (f ∘ p)) := by
  classical
  let g : Equiv.Perm (Fin n) → List V := fun p => List.ofFn (f ∘ p)
  have inj : Function.Injective g := by
    intro p q hpq
    apply Equiv.ext
    intro i
    exact hf (congrFun (List.ofFn_injective hpq) i)
  have sub : Finset.univ.image g ⊆ vs.permutations'.toFinset := by
    intro l hl
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hl
    exact List.mem_toFinset.mpr (List.mem_permutations'.mpr ((p.ofFn_comp_perm f).trans hvs.symm))
  have hd : vs.Nodup := hvs.nodup_iff.mpr (List.nodup_ofFn.mpr hf)
  have hpd : vs.permutations'.Nodup :=
    (List.permutations_perm_permutations' vs).nodup_iff.mp (List.nodup_permutations vs hd)
  have eqsets : Finset.univ.image g = vs.permutations'.toFinset := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [List.toFinset_card_of_nodup hpd, ← (List.permutations_perm_permutations' vs).length_eq,
      List.length_permutations, hvs.length_eq, List.length_ofFn, Finset.card_image_of_injective _ inj,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← List.sum_toFinset F hpd, ← eqsets, Finset.sum_image (fun a _ b _ h => inj h)]

private theorem weight_indicator {V : Type*} (r : V → V → Prop) [DecidableRel r]
    (s e : V) (vs : List V) :
    weight (fun u v => if r u v then (1:ℤ) else 0) s e vs =
      if (s :: vs ++ [e]).IsChain r then 1 else 0 := by
  induction vs generalizing s with
  | nil => simp [weight]
  | cons v vs ih =>
    simp only [weight, ih, List.cons_append, List.isChain_cons_cons]
    split_ifs <;> simp_all

theorem sentinel_weight {V : Type*} (r : V → V → Prop) [DecidableRel r]
    (s : V) (hs : ∀ u, r s u ∧ r u s) (vs : List V) :
    weight (fun u v => if r u v then (1:ℤ) else 0) s s vs =
      if vs.IsChain r then 1 else 0 := by
  rw [weight_indicator]
  have eqv : (s :: vs ++ [s]).IsChain r ↔ vs.IsChain r := by
    simp [List.isChain_cons, List.isChain_append, (hs _).1, (hs _).2]
  simp only [eqv]

end A179967PermutationLists
end

section
noncomputable section
namespace A179967Physical
open A179967Weights A179967Weights.Vertex A179967Stationary A179967Insertion A179967PermutationLists

def encode (n : ℕ) (i : Fin (2*n+9)) : Vertex :=
  if i.val ≤ n then low i else if i.val < 2*n+2 then high (i.val-(n+1))
  else tail ⟨i.val-(2*n+2), by omega⟩

def value (n : ℕ) : Vertex → ℕ
  | sentinel => 0
  | low j => j
  | high j => n+1+j
  | tail t => 2*n+2+t.val

lemma value_encode (n : ℕ) (i : Fin (2*n+9)) : value n (encode n i) = i.val := by
  unfold encode
  split_ifs <;> simp only [value] <;> omega

lemma encode_inj (n : ℕ) : Function.Injective (encode n) := by
  intro i j hij
  apply Fin.ext
  simpa [value_encode] using congrArg (value n) hij

def member (k : ℕ) : Vertex → Prop
  | sentinel => False
  | low j | high j => j < k
  | tail _ => True

lemma mem_labels (k : ℕ) (u : Vertex) : u ∈ labels k ↔ member k u := by
  induction k with
  | zero => cases u <;> simp [labels, member]
  | succ k ih => cases u <;> simp_all [labels, member, Nat.lt_succ_iff_lt_or_eq, or_comm] <;> omega

lemma nodup_labels (k : ℕ) : (labels k).Nodup := by
  induction k with
  | zero => exact (List.nodup_finRange 7).map (by intro a b h; exact Vertex.tail.inj h)
  | succ k ih => simp [labels, ih, mem_labels, member]

lemma mem_iff_encode (n : ℕ) (u : Vertex) : u ∈ labels (n+1) ↔ ∃ i, encode n i = u := by
  rw [mem_labels]
  constructor
  · intro h
    cases u with
    | sentinel => contradiction
    | low j =>
      have hj : j ≤ n := Nat.le_of_lt_succ h
      exact ⟨⟨j, by omega⟩, by simp [encode, hj]⟩
    | high j =>
      have hj : j ≤ n := Nat.le_of_lt_succ h
      exact ⟨⟨n+1+j, by omega⟩, by simp [encode, show ¬ n+1+j ≤ n by omega,
        show n+1+j < 2*n+2 by omega]⟩
    | tail t =>
      exact ⟨⟨2*n+2+t.val, by omega⟩, by simp [encode, show ¬ 2*n+2+t.val ≤ n by omega,
        show ¬ 2*n+2+t.val < 2*n+2 by omega]⟩
  · rintro ⟨i,rfl⟩
    unfold encode
    split_ifs <;> simp [member] <;> omega

theorem labels_perm (n : ℕ) : (labels (n+1)).Perm (List.ofFn (encode n)) := by
  rw [List.perm_ext_iff_of_nodup (nodup_labels _) (List.nodup_ofFn.mpr (encode_inj n))]
  intro u
  exact (mem_iff_encode n u).trans List.mem_ofFn.symm

theorem physical_edge (n : ℕ) (hn : 6 ≤ n) (i j : Fin (2*n+9)) :
    adj (encode n i) (encode n j) =
      if (n : ℤ) < |(i.val : ℤ) - j.val| then 1 else 0 := by
  unfold encode
  split_ifs <;> simp only [adj, abs_lt, lt_abs, Int.natCast_sub] at * <;>
    (try split_ifs) <;> omega

end A179967Physical
end

section
noncomputable section
namespace A179967Registered
open A179967Weights A179967Weights.Vertex A179967Stationary A179967Insertion A179967PermutationLists A179967Physical

def result : Poly →+* ℤ := MvPolynomial.eval (fun j => if j = 1 then 1 else 0)

lemma result_edge (u v : Vertex) : result (edge u v) = adj u v := by
  simp [result, edge, x, w, z]

private lemma apply_weight {V R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (W : V → V → R) (s e : V) (vs : List V) :
    f (weight W s e vs) = weight (fun u v => f (W u v)) s e vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih => simp [weight, ih]

private lemma apply_words {V R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (F : V → R) (vs : List V) :
    f (vs.map F).sum = (vs.map fun i => f (F i)).sum := by
  induction vs with
  | nil => simp
  | cons a vs ih => simp [ih]

lemma result_cycles (vs : List Vertex) :
    result (cycles edge sentinel vs) = cycles adj sentinel vs := by
  unfold cycles
  rw [apply_words]
  simp only [apply_weight, result_edge]

def trueEdge (u v : Vertex) : Prop := adj u v = 1
instance (u v : Vertex) : Decidable (trueEdge u v) := inferInstanceAs (Decidable (_ = (1:ℤ)))

lemma adj_indicator (u v : Vertex) : (if trueEdge u v then (1:ℤ) else 0) = adj u v := by
  cases u <;> cases v <;> simp [trueEdge, adj] <;> split_ifs <;> simp_all

lemma cycle_indicator (vs : List Vertex) :
    weight adj sentinel sentinel vs = if vs.IsChain trueEdge then (1:ℤ) else 0 := by
  simpa only [adj_indicator] using sentinel_weight trueEdge sentinel
    (fun u => ⟨by cases u <;> rfl, by cases u <;> rfl⟩) vs

def good (n : ℕ) (p : Equiv.Perm (Fin (2*n+9))) : Prop :=
  ∀ i j : Fin (2*n+9), j.val+1=i.val → (n:ℤ) < |((p i).val:ℤ)-((p j).val:ℤ)|
instance (n : ℕ) (p : Equiv.Perm (Fin (2*n+9))) : Decidable (good n p) := by
  unfold good
  infer_instance

lemma chain_iff (n : ℕ) (hn : 6 ≤ n) (p : Equiv.Perm (Fin (2*n+9))) :
    (List.ofFn (encode n ∘ p)).IsChain trueEdge ↔ good n p := by
  rw [List.isChain_iff_getElem]
  simp only [List.length_ofFn, List.getElem_ofFn, Function.comp_apply, trueEdge, physical_edge n hn]
  constructor
  · intro h i j hij
    have hb : j.val+1 < 2*n+9 := by omega
    have he := h j.val hb
    have hi : (⟨j.val+1,hb⟩ : Fin (2*n+9)) = i := Fin.ext hij
    simpa [hi, abs_sub_comm ((p j).val:ℤ) ((p i).val:ℤ)] using he
  · intro h k hk
    have he := h (⟨k+1,hk⟩ : Fin (2*n+9)) (⟨k,by omega⟩ : Fin (2*n+9)) rfl
    rw [abs_sub_comm] at he
    simp [he]

theorem registered (n : ℕ) (hn : 6 ≤ n) :
    (OMA.S_oeis_a179967.a n : ℤ) = result (poly (n+1)) := by
  rw [poly, result_cycles, cycles, permSum (encode n) (encode_inj n) (labels_perm n)]
  simp only [cycle_indicator, chain_iff n hn]
  change ((Finset.univ.filter (good n)).card : ℤ) = _
  simp

end A179967Registered
end

section
noncomputable section
namespace A179967RootBridge
open A179967Weights A179967Block A179967Certificate A179967Series

private theorem eval_end (p : A179967Block.Poly) : A179967Registered.result p = finish p := by
  have e : (fun j : Fin 3 => if j = 1 then (1 : ℤ) else 0) = ![0,1,0] := by
    funext j; fin_cases j <;> rfl
  simp only [A179967Registered.result,finish,e]

theorem of_prefix (degree : supported8 (A179967Stationary.poly 7))
    (initial : coords (A179967Stationary.poly 7) = first)
    (small : ∀ n < 6, (OMA.S_oeis_a179967.a n : ℚ) = predicted n) :
    type_of% @OMA.S_oeis_a179967.main := by
  apply of_coordinates (fun k => A179967Stationary.poly (k+7)) degree initial _ _ small
  · intro k
    exact A179967Stationary.step (k+7) (by omega)
  · intro k
    exact (A179967Registered.registered (k+6) (by omega)).trans (eval_end _)

end A179967RootBridge
end

section
noncomputable section
namespace A179967DegreeAlternative
open A179967Weights A179967Insertion A179967Stationary A179967Weights.Vertex
open MvPolynomial

private def charge : Vertex → ℤ
  | high _ => 1
  | _ => 0

/- A signed grading lets a nonexistent high-high edge have degree -1. -/
private def graded (p : Poly) (d : ℤ) : Prop :=
  p=0 ∨ ∃ n : ℕ, (n:ℤ)=d ∧ p.IsHomogeneous n

private theorem gm {p q : Poly} {d e : ℤ} (hp : graded p d) (hq : graded q e) :
    graded (p*q) (d+e) := by
  rcases hp with rfl | ⟨a,rfl,ha⟩
  · exact Or.inl (zero_mul _)
  rcases hq with rfl | ⟨b,rfl,hb⟩
  · exact Or.inl (mul_zero _)
  exact Or.inr ⟨a+b,by simp,ha.mul hb⟩

private def normalEdge (u v : Vertex) : Poly :=
  match u,v with
  | sentinel,sentinel | high _,high _ => 0
  | high _,_ | _,high _ => C (adj u v)
  | low _,low _ => x
  | tail _,tail _ => z
  | low _,tail _ | tail _,low _ => w
  | sentinel,low _ | low _,sentinel => x+w
  | sentinel,tail _ | tail _,sentinel => w+z

private theorem edge_norm (u v : Vertex) (good : u ≠ sentinel ∨ v ≠ sentinel) :
    edge u v = normalEdge u v := by
  cases u <;> cases v <;> simp_all [edge,normalEdge,adj,h,l] <;> ring

private theorem edge_grade (u v : Vertex) (good : u ≠ sentinel ∨ v ≠ sentinel) :
    graded (edge u v) (1-charge u-charge v) := by
  rw [edge_norm u v good]
  have hx : x.IsHomogeneous 1 := isHomogeneous_X _ _
  have hw : w.IsHomogeneous 1 := isHomogeneous_X _ _
  have hz : z.IsHomogeneous 1 := isHomogeneous_X _ _
  cases u <;> cases v <;> simp only [normalEdge,charge,sub_zero,sub_self] <;>
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨0,rfl,isHomogeneous_C _ _⟩
    | exact Or.inr ⟨1,rfl,hx⟩
    | exact Or.inr ⟨1,rfl,hw⟩
    | exact Or.inr ⟨1,rfl,hz⟩
    | exact Or.inr ⟨1,rfl,hx.add hw⟩
    | exact Or.inr ⟨1,rfl,hw.add hz⟩

private theorem path_grade (s t : Vertex) (vs : List Vertex) (good : sentinel ∉ vs)
    (nonloop : s ≠ sentinel ∨ t ≠ sentinel ∨ vs ≠ []) :
    graded (weight edge s t vs)
      ((vs.length:ℤ)+1-charge s-charge t-2*(vs.map charge).sum) := by
  induction vs generalizing s with
  | nil =>
    simpa [weight] using edge_grade s t (by simpa using nonloop)
  | cons v vs ih =>
    have hv : v ≠ sentinel := by intro he; subst v; simp at good
    have hv' : sentinel ∉ vs := fun h => good (by simp [h])
    have H := gm (edge_grade s v (Or.inr hv)) (ih v hv' (Or.inl hv))
    simpa only [weight, List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one] using (show graded (edge s v * weight edge v t vs)
      ((↑vs.length+1+1)-charge s-charge t-2*(charge v+(vs.map charge).sum)) by
      convert H using 1 <;> ring)

private theorem homogeneous_sum (ls : List Poly) (h : ∀ p ∈ ls, p.IsHomogeneous 8) :
    ls.sum.IsHomogeneous 8 := by
  induction ls with
  | nil => exact isHomogeneous_zero (σ := Fin 3) ℤ 8
  | cons p ls ih => exact (h p (by simp)).add (ih (fun q hq => h q (by simp [hq])))

theorem base_degree : (poly 7).IsHomogeneous 8 := by
  unfold poly cycles
  apply homogeneous_sum
  intro p hp
  obtain ⟨vs,hvs,rfl⟩ := List.mem_map.mp hp
  have perm := List.mem_permutations'.mp hvs
  have good : sentinel ∉ labels 7 := by decide +kernel
  have num : ((labels 7).map charge).sum = 7 := by decide +kernel
  have len : (labels 7).length = 21 := by decide +kernel
  have hvlen : vs.length = 21 := perm.length_eq.trans len
  have hsum : (vs.map charge).sum = 7 := (perm.map charge).sum_eq.trans num
  have G := path_grade sentinel sentinel vs (fun h => good (perm.mem_iff.mp h)) (by
    right; right; intro he; rw [he] at hvlen; contradiction)
  simp [charge,hvlen,hsum] at G
  rcases G with h | ⟨n,hn,h⟩
  · rw [h]; exact isHomogeneous_zero (σ := Fin 3) ℤ 8
  · have : n=8 := by omega
    simpa [this] using h

end A179967DegreeAlternative
end

section
namespace A179967Remaining

/- Both conjectures follow from these two finite calculations. -/
theorem of_finite
    (base : A179967Block.coords (A179967Stationary.poly 7) = A179967Certificate.first)
    (small : ∀ n < 6, (OMA.S_oeis_a179967.a n : ℚ) = A179967Series.predicted n) :
    type_of% @OMA.S_oeis_a179967.main :=
  A179967RootBridge.of_prefix
    (A179967Block.supported_of_homogeneous A179967DegreeAlternative.base_degree) base small

end A179967Remaining
end

section
namespace A179967SmallBridge

theorem small (n : ℕ) (hn : n<6) :
    (OMA.S_oeis_a179967.a n : ℚ)=A179967Series.predicted n :=
  small_of_lane (fun n _ h => (A179967Lane.answer_eq n (by omega)).symm) n hn

theorem of_seed
    (base : A179967Block.coords (A179967Stationary.poly 7)=A179967Certificate.first) :
    type_of% @OMA.S_oeis_a179967.main := A179967Remaining.of_finite base small

end A179967SmallBridge
end

section
namespace A179967Layout
open A179967Insertion A179967PermutationLists A179967Registered

theorem registered {V : Type*} (n : ℕ) (vs : List V) (s : V)
    (f : Fin (2*n+9) → V) (hf : Function.Injective f) (hvs : vs.Perm (List.ofFn f))
    (r : V → V → Prop) [DecidableRel r]
    (symS : ∀ u, r s u ∧ r u s)
    (hr : ∀ i j, r (f i) (f j) ↔ (n : ℤ) < |(i.val : ℤ)-j.val|) :
    (OMA.S_oeis_a179967.a n : ℤ) =
      cycles (fun u v => if r u v then (1:ℤ) else 0) s vs := by
  rw [cycles, permSum f hf hvs]
  have hc (p : Equiv.Perm (Fin (2*n+9))) : (List.ofFn (f ∘ p)).IsChain r ↔ good n p := by
    rw [List.isChain_iff_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn, Function.comp_apply, hr]
    constructor
    · intro h i j hij
      have hb : j.val+1 < 2*n+9 := by omega
      have he := h j.val hb
      have hi : (⟨j.val+1,hb⟩ : Fin (2*n+9)) = i := Fin.ext hij
      simpa [hi,abs_sub_comm ((p j).val:ℤ) ((p i).val:ℤ)] using he
    · intro h k hk
      have he := h (⟨k+1,hk⟩ : Fin (2*n+9)) (⟨k,by omega⟩ : Fin (2*n+9)) rfl
      rw [abs_sub_comm] at he
      exact he
  simp only [sentinel_weight r s symS, hc]
  change ((Finset.univ.filter (good n)).card : ℤ) = _
  simp

theorem perm_cycles {V R : Type*} [CommSemiring R] (W : V → V → R)
    (s : V) {us vs : List V} (h : us.Perm vs) : cycles W s us = cycles W s vs :=
  (h.permutations'.map (weight W s s)).sum_eq

end A179967Layout
end

section
noncomputable section
namespace A179967PrefixGeometry
open A179967Weights A179967Weights.Vertex A179967Insertion A179967Stationary MvPolynomial

abbrev P := MvPolynomial (Fin 6) ℤ
def face (p q : Fin 3) : Fin 6 :=
  ![![0,1,2],![1,3,4],![2,4,5]] p q

def factor (c p : Fin 3) : P := X (face c p) +
  if (c=1 ∧ p=0) ∨ (c=2 ∧ p=1) then 1 else 0

def allowed (c p : Fin 3) : ℤ :=
  if (c=0 ∧ p=2) ∨ (c=1 ∧ p=0) ∨ (c=2 ∧ p≠2) then 1 else 0

def shiftedEntry (p q : Fin 3) : P := X (face p q) -
  if (p=0 ∧ q=2) ∨ (p=2 ∧ q=0) then 1 else 0

def color : Vertex → Fin 3
  | low _ | sentinel => 0
  | high _ => 1
  | tail _ => 2

def lift {M : Type*} [Add M] (u : Vertex) (f : Fin 3 → M) : M :=
  match u with
  | sentinel => f 0 + f 2
  | low _ => f 0
  | high _ => f 1
  | tail _ => f 2

def W (u v : Vertex) : P :=
  C (adj u v) + lift u (fun p => lift v (shiftedEntry p))

def directional (c : Fin 3) : P →+ P where
  toFun b := factor c 0 * factor c 0 * pderiv 0 b +
    factor c 0 * factor c 1 * pderiv 1 b +
    factor c 0 * factor c 2 * pderiv 2 b +
    factor c 1 * factor c 1 * pderiv 3 b +
    factor c 1 * factor c 2 * pderiv 4 b +
    factor c 2 * factor c 2 * pderiv 5 b
  map_zero' := by simp
  map_add' a b := by simp [mul_add]; ring

theorem directional_mul (c : Fin 3) (a b : P) :
    directional c (a*b) = directional c a*b+a*directional c b := by
  simp only [directional, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pderiv_mul]
  ring

lemma directional_C (c : Fin 3) (a : ℤ) : directional c (C a) = 0 := by simp [directional]

lemma directional_shifted (c p q : Fin 3) :
    directional c (shiftedEntry p q) = factor c p * factor c q := by
  fin_cases p <;> fin_cases q <;>
    simp [directional, shiftedEntry,face,pderiv_X] <;> ring

theorem differential (c : Fin 3) (u v : Vertex) :
    directional c (W u v) = lift u (factor c) * lift v (factor c) := by
  cases u <;> cases v <;>
    simp only [W,lift,map_add,directional_C,directional_shifted,zero_add] <;> ring

lemma W_comm (u v : Vertex) : W u v = W v u := by
  have ha : adj u v = adj v u := by cases u <;> cases v <;> rfl
  rw [W,W,ha]
  cases u <;> cases v <;> simp [lift,shiftedEntry,face] <;> ring

lemma connects (u v : Vertex) (hn : v ≠ sentinel)
    (ha : adj u v = lift u (allowed (color v))) :
    W u v = lift u (factor (color v)) := by
  unfold W
  rw [ha]
  cases u <;> cases v <;> simp_all [color, lift, shiftedEntry, factor, allowed, face] <;> ring

end A179967PrefixGeometry
end

section
noncomputable section
namespace A179967PrefixGeometry
open A179967Weights A179967Weights.Vertex A179967Insertion A179967Stationary MvPolynomial

def toThree : P →+* Poly := eval₂Hom C ![x,0,w,0,0,z]

theorem project_edge (u v : Vertex) : toThree (W u v) = edge u v := by
  cases u <;> cases v <;>
    simp [toThree, W, lift, shiftedEntry, face, edge, h, l] <;> ring

theorem map_cycles {V R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (F : V → V → R) (s : V) (vs : List V) :
    f (cycles F s vs) = cycles (fun u v => f (F u v)) s vs := by
  have hword (a b : V) (ws : List V) : f (weight F a b ws) =
      weight (fun u v => f (F u v)) a b ws := by
    induction ws generalizing a with
    | nil => rfl
    | cons v ws ih => simp [weight,ih]
  unfold cycles
  generalize vs.permutations' = orders
  induction orders with
  | nil => simp
  | cons v orders ih => simp [ih,hword]

theorem specialize (vs : List Vertex) :
    toThree (cycles W sentinel vs) = cycles edge sentinel vs := by
  rw [map_cycles]
  simp only [project_edge]

end A179967PrefixGeometry
end

section
namespace A179967PrefixRaw

abbrev Bag := List (ℕ × ℕ)

def merge : ℕ → Bag → Bag → Bag
  | 0,l,r => l++r
  | _+1,[],r => r
  | _+1,l,[] => l
  | t+1,(a,x)::l,(b,y)::r =>
    if a=b then (a,x+y)::merge t l r
    else if a<b then (a,x)::merge t l ((b,y)::r)
    else (b,y)::merge t ((a,x)::l) r

def combine (l r : Bag) := merge (l.length+r.length) l r

def unit (i : ℕ) := 1 <<< (5*i)
def digit (key i : ℕ) := (key >>> (5*i))%32

/- Coefficients in (x,LH,w,HH,HT,z), with w=1+LT. -/
def face : ℕ → ℕ → ℕ
  | 0,0 => 0
  | 0,1 | 1,0 => 1
  | 0,2 | 2,0 => 2
  | 1,1 => 3
  | 1,2 | 2,1 => 4
  | _,_ => 5

def pairs : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]

def factors (c p : ℕ) : List ℕ :=
  let u:=unit (face c p)
  if (c=1 ∧ p=0) ∨ (c=2 ∧ p=1) then [0,u] else [u]

def shifted (i off : ℕ) (l : Bag) : Bag :=
  l.filterMap fun (k,a) =>
    let e:=digit k i
    if e=0 then none else some (k - unit i + off,a*e)

def insert (c : ℕ) (l : Bag) : Bag :=
  let slices := pairs.flatMap fun (p,q) =>
    (factors c p).flatMap fun u => (factors c q).map fun v =>
      shifted (face p q) (u+v) l
  slices.foldl combine []

def start : Bag := [(2,1),(1025,2),(2048,1)]

def family : ℕ → Bag
  | 0 => start
  | k+1 => insert ((k+1)%3) (family k)

def read (d : Bag) (k : ℕ) : ℕ := (d.filter (fun t => t.1 = k)).foldl (fun a v => a+v.2) 0

def balanced (d : Bag) := (List.range 5).map fun a =>
  read d (a*unit 0+(8-2*a)*unit 2+a*unit 5)

end A179967PrefixRaw
end

section
namespace A179967PrefixRaw

noncomputable def powers (k : ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => digit k i.val)

@[simp] theorem powers_apply (k : ℕ) (i : Fin 6) : powers k i=digit k i.val := rfl

theorem digit_inc (k : ℕ) (i j : Fin 6) (bound : digit k i.val<31) :
    digit (k+unit i.val) j.val=digit k j.val+if i=j then 1 else 0 := by
  set_option maxHeartbeats 1500000 in
  fin_cases i <;> fin_cases j <;>
    norm_num [digit,unit,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] at * <;> omega

theorem powers_inc (k : ℕ) (i : Fin 6) (bound : digit k i.val<31) :
    powers (k+unit i.val)=powers k+Finsupp.single i 1 := by
  ext j
  simp only [Finsupp.add_apply,powers_apply,digit_inc k i j bound,Finsupp.single_apply]

end A179967PrefixRaw
end

section
namespace A179967PrefixRaw
variable {M : Type*} [AddCommMonoid M]

def value (f : ℕ → M) : Bag → M
  | [] => 0
  | (k,a)::xs => a • f k + value f xs

theorem value_append (f : ℕ → M) (a b : Bag) :
    value f (a++b)=value f a+value f b := by
  induction a with
  | nil => simp [value]
  | cons x xs ih => rcases x with ⟨k,v⟩; simp [value,ih,add_assoc]

theorem value_merge (f : ℕ → M) (fuel : ℕ) (a b : Bag) :
    value f (merge fuel a b)=value f a+value f b := by
  induction fuel generalizing a b with
  | zero => exact value_append f a b
  | succ n ih =>
    cases a with
    | nil => simp [merge,value]
    | cons t a =>
      rcases t with ⟨k,v⟩
      cases b with
      | nil => simp [merge,value]
      | cons s b =>
        rcases s with ⟨j,w⟩
        by_cases same : k=j
        · subst j
          simp [merge,value,ih,add_nsmul,add_left_comm,add_comm,add_assoc]
        · by_cases order : k < j <;>
            simp [merge,same,order,ih,value,add_left_comm,add_comm,add_assoc]

theorem value_combine (f : ℕ → M) (a b : Bag) :
    value f (combine a b)=value f a+value f b := value_merge f _ _ _

theorem value_folds (f : ℕ → M) (xs : List Bag) (s : Bag) :
    value f (xs.foldl combine s)=value f s+(xs.map (value f)).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih,value_combine,add_assoc]

theorem powers_dec (k : ℕ) (i : Fin 6) (pos : 0 < digit k i.val) :
    powers (k-unit i.val)+Finsupp.single i 1=powers k := by
  ext j
  simp only [Finsupp.add_apply,powers_apply,Finsupp.single_apply]
  set_option maxHeartbeats 1500000 in
  fin_cases i <;> fin_cases j <;>
    norm_num [digit,unit,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] at * <;> omega

end A179967PrefixRaw
end

section
namespace A179967PrefixRaw
open MvPolynomial

abbrev Poly := MvPolynomial (Fin 6) ℤ
noncomputable def mon (k : ℕ) : Poly := monomial (powers k) 1
noncomputable def polynomial (l : Bag) : Poly := value mon l

noncomputable def sz (k : ℕ) := (powers k).degree

theorem sz_dec (k : ℕ) (i : Fin 6) (pos : 0 < digit k i.val) :
    sz (k-unit i.val)+1=sz k := by
  simpa only [sz,map_add,Finsupp.degree_single] using
    congrArg Finsupp.degree (powers_dec k i pos)

theorem sz_inc (k : ℕ) (i : Fin 6) (h : sz k < 31) : sz (k+unit i.val)=sz k+1 := by
  have small : digit k i.val < 31 := lt_of_le_of_lt (Finsupp.le_degree i (powers k)) h
  simp only [sz,powers_inc k i small,map_add,Finsupp.degree_single]

theorem mon_inc (k : ℕ) (i : Fin 6) (h : sz k<31) :
    mon (k+unit i.val)=X i*mon k := by
  have small : digit k i.val < 31 := lt_of_le_of_lt (Finsupp.le_degree i (powers k)) h
  simp only [mon,powers_inc k i small,X,monomial_mul,one_mul,add_comm]

theorem mon_dec (k : ℕ) (i : Fin 6) (pos : 0<digit k i.val) :
    pderiv i (mon k) = digit k i.val • mon (k-unit i.val) := by
  have ex : powers k - Finsupp.single i 1=powers (k-unit i.val) := by
    rw [←powers_dec k i pos,add_tsub_cancel_right]
  simp [mon,pderiv_monomial,ex,smul_monomial,nsmul_eq_mul]

theorem mon_dec_zero (k : ℕ) (i : Fin 6) (z : digit k i.val=0) :
    pderiv i (mon k)=0 := by simp [mon,pderiv_monomial,z]

def distance : Option (Fin 6) → ℕ
  | none => 0
  | some i => unit i.val
noncomputable def variableOrOne : Option (Fin 6) → Poly
  | none => 1
  | some i => X i

theorem sz_bump (k : ℕ) (u : Option (Fin 6)) (h : sz k<31) :
    sz (k+distance u) ≤ sz k+1 := by cases u <;> simp [distance,sz_inc k _ h]

theorem mon_bump (k : ℕ) (u : Option (Fin 6)) (h : sz k<31) :
    mon (k+distance u)=variableOrOne u*mon k := by
  cases u <;> simp [distance,variableOrOne,mon_inc k _ h]

end A179967PrefixRaw
end

section
namespace A179967PrefixRaw
open MvPolynomial A179967PrefixGeometry A179967Block

theorem project_mon (k : ℕ) :
    toThree (mon k) =
      if digit k 1=0 ∧ digit k 3=0 ∧ digit k 4=0 then
        monomial (idx (digit k 0) (digit k 2) (digit k 5)) 1 else 0 := by
  unfold mon toThree
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_one,one_mul,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.prod_empty,mul_one,powers_apply]
  by_cases h1 : digit k 1=0 <;> by_cases h3 : digit k 3=0 <;> by_cases h4 : digit k 4=0 <;>
    simp [*,A179967Weights.x,A179967Weights.w,A179967Weights.z,idx,X_pow_eq_monomial,
      monomial_mul,add_assoc]

theorem idx_inj (a b c x y z : ℕ) : idx a b c=idx x y z ↔ a=x ∧ b=y ∧ c=z := by
  constructor
  · intro e
    have ex (i : Fin 3) := DFunLike.congr_fun e i
    exact ⟨by simpa [idx] using ex 0,by simpa [idx] using ex 1,by simpa [idx] using ex 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem key_digits (k : ℕ) (a : Fin 5) (h : k<2^30) :
    k=a.val*unit 0+(8-2*a.val)*unit 2+a.val*unit 5 ↔
      digit k 1=0 ∧ digit k 3=0 ∧ digit k 4=0 ∧
      digit k 0=a.val ∧ digit k 2=8-2*a.val ∧ digit k 5=a.val := by
  rcases a with ⟨b,hb⟩
  change k=b*unit 0+(8-2*b)*unit 2+b*unit 5 ↔ _
  interval_cases b <;> norm_num [digit,unit,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] at * <;> omega

theorem coords_mon (k : ℕ) (a : Fin 5) (h : k<2^30) :
    coords (toThree (mon k)) a =
      if k=a.val*unit 0+(8-2*a.val)*unit 2+a.val*unit 5 then 1 else 0 := by
  unfold coords at3
  simp only [project_mon,key_digits k a h]
  split_ifs <;> simp_all [coeff_monomial,idx_inj] <;> tauto

end A179967PrefixRaw
end

section
namespace A179967PrefixRaw
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem checked : balanced (family 20) =
    [13291588850304,166437423031296,270172312935168,73385357857920,1586430231552] := by
  decide +kernel
end A179967PrefixRaw
end

section
noncomputable section
namespace A179967SeedRead
open A179967PrefixGeometry A179967PrefixRaw A179967Block

def key (a : Fin 5) := a.val*unit 0+(8-2*a.val)*unit 2+a.val*unit 5

private lemma foldCount (L : Bag) (acc : ℕ) :
    L.foldl (fun a v => a+v.2) acc = acc + L.foldl (fun a v => a+v.2) 0 := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,zero_add]
    rw [ih (acc+x.2),ih x.2,add_assoc]

private lemma read_cons (v : ℕ × ℕ) (L : Bag) (q : ℕ) :
    read (v::L) q = (if v.1=q then v.2 else 0) + read L q := by
  by_cases h : v.1=q
  · simp [A179967PrefixRaw.read,h]
    apply foldCount
  · simp [A179967PrefixRaw.read,h]

theorem extract (L : Bag) (a : Fin 5) (hL : ∀ v∈L, v.1<2^30) :
    coords (toThree (A179967PrefixRaw.polynomial L)) a = (read L (key a) : ℤ) := by
  induction L with
  | nil => simp [A179967PrefixRaw.polynomial,value,A179967PrefixRaw.read,coords,at3]
  | cons v L ih =>
    rcases v with ⟨k,m⟩
    have hk := hL (k,m) (by simp)
    have ht := ih (fun v hv => hL v (by simp [hv]))
    change coords (toThree (m • mon k + A179967PrefixRaw.polynomial L)) a = _
    rw [map_add,map_nsmul,read_cons]
    have plus (p q : A179967Weights.Poly) : coords (p+q) a = coords p a + coords q a := MvPolynomial.coeff_add _ _ _
    have scal (p : A179967Weights.Poly) : coords (m • p) a = m • coords p a := MvPolynomial.coeff_smul _ _ _
    rw [plus,scal,ht,coords_mon _ _ hk]
    by_cases he : k=key a <;> simp [key] at he ⊢ <;> simp [he]

theorem evaluated (a : Fin 5) :
    (read (A179967PrefixRaw.family 20) (key a) : ℤ)=A179967Certificate.first a := by
  have hh := congrArg (fun l : List ℕ => l[a.val]!) A179967PrefixRaw.checked
  unfold balanced at hh
  have hh' := getElem!_pos ((List.range 5).map (fun a => read (A179967PrefixRaw.family 20)
      (a*unit 0+(8-2*a)*unit 2+a*unit 5))) a.val (by simpa using a.isLt)
  rw [hh', List.getElem_map,List.getElem_range] at hh
  rw [show read (A179967PrefixRaw.family 20) (key a) = _ from hh]
  fin_cases a <;> rfl

end A179967SeedRead
end

section
noncomputable section
namespace A179967PrefixGeometry
open A179967Weights A179967Weights.Vertex A179967Insertion A179967Stationary MvPolynomial

def ic (k : ℕ) : Fin 3 := ⟨k%3,Nat.mod_lt _ (by decide)⟩

def node (j : ℕ) : Vertex :=
  if j%3=0 then low (j/3) else if j%3=1 then high (j/3)
  else tail ⟨j/3%7, Nat.mod_lt _ (by decide)⟩

def vertices : ℕ → List Vertex
  | 0 => []
  | k+1 => node k :: vertices k

lemma prefix_mem (k : ℕ) (u : Vertex) : u ∈ vertices k ↔ ∃ j < k, node j = u := by
  induction k with
  | zero => simp [vertices]
  | succ k ih =>
    simp only [vertices,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨j,hj,he⟩)
      · exact ⟨k,by omega,rfl⟩
      · exact ⟨j,by omega,he⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases he : j=k
      · simp [he]
      · exact Or.inr ⟨j,by omega,rfl⟩

private theorem allowed_table :
    ∀ i j : Fin 21, j < i → adj (node j) (node i) =
      lift (node j) (allowed (color (node i))) := by decide +kernel

private theorem sentinel_table :
    ∀ i : Fin 21, adj sentinel (node i) = lift sentinel (allowed (color (node i))) := by decide

private theorem color_table : ∀ i : Fin 21, color (node i) = ic i.val := by decide

theorem new_leaf (k : ℕ) (hk : k < 21) (u : Vertex) (hu : u=sentinel ∨ u ∈ vertices k) :
    W u (node k) = lift u (factor (ic k)) := by
  rw [← color_table ⟨k,hk⟩]
  apply connects
  · unfold node; split_ifs <;> simp
  · rcases hu with rfl | h
    · exact sentinel_table ⟨k,hk⟩
    · obtain ⟨j,hj,rfl⟩ := (prefix_mem _ _).mp h
      exact allowed_table ⟨k,hk⟩ ⟨j,by omega⟩ hj

def prefixPoly (k : ℕ) : P := cycles W sentinel (vertices k)

theorem next (k : ℕ) (hk : k < 21) :
    prefixPoly (k+1) = directional (ic k) (prefixPoly k) := by
  apply insert (P := fun u => u=sentinel ∨ u ∈ vertices k)
    (directional _) (directional_mul _) (fun _ _ _ _ => rfl)
  · intro u v hu hv
    rw [W_comm (node k) v,new_leaf k hk u hu,new_leaf k hk v hv,differential]
  · exact Or.inl rfl
  · exact fun _ h => Or.inr h

theorem first : prefixPoly 1 = (X 0 + X 2)^2 := by
  simp [prefixPoly,cycles,vertices,node,weight,W,adj,lift,shiftedEntry,face]
  ring

def family : ℕ → P
  | 0 => (X 0 + X 2)^2
  | k+1 => directional (ic (k+1)) (family k)

theorem family_prefix (k : ℕ) (hk : k ≤ 20) : family k = prefixPoly (k+1) := by
  induction k with
  | zero => exact first.symm
  | succ k ih => rw [family,next (k+1) (by omega),ih (by omega)]

theorem perm : (vertices 21).Perm (labels 7) := by decide +kernel

end A179967PrefixGeometry
end

section
namespace A179967PrefixGeometry
open A179967Weights A179967Weights.Vertex A179967Insertion A179967Stationary

theorem seed_polynomial : toThree (family 20) = poly 7 := by
  rw [family_prefix 20 (by decide)]
  change toThree (cycles W sentinel (vertices 21)) = cycles edge sentinel (labels 7)
  rw [specialize, A179967Layout.perm_cycles edge sentinel perm]

end A179967PrefixGeometry
end

section
namespace A179967PrefixRaw
open MvPolynomial

def Fits (l : Bag) : Prop := ∀ t∈l, sz t.1 ≤ 28

theorem shifted_poly (l : Bag) (i : Fin 6) (u v : Option (Fin 6)) (fit : Fits l) :
    polynomial (shifted i.val (distance u+distance v) l) =
      variableOrOne u*variableOrOne v*pderiv i (polynomial l) := by
  induction l with
  | nil => simp [polynomial,shifted,value]
  | cons t ts ih =>
    rcases t with ⟨k,a⟩
    have head : sz k ≤ 28 := fit (k,a) (List.mem_cons_self)
    have tail : Fits ts := fun t mem => fit t (List.mem_cons_of_mem (k,a) mem)
    have eqn := ih tail
    change value mon (shifted _ _ _) = _ * _ * pderiv i (a • mon k+polynomial ts)
    by_cases zero : digit k i.val=0
    · rw [show shifted i.val (distance u+distance v) ((k,a)::ts)=shifted i.val (distance u+distance v) ts by
        simp [shifted,zero]]
      change polynomial _=_
      rw [eqn,map_add,map_nsmul,mon_dec_zero k i zero]
      simp
    · have pos : 0 < digit k i.val := by omega
      have hbase:=sz_dec k i pos
      have h1 : sz (k-unit i.val)<31 := by omega
      have h2 : sz (k-unit i.val+distance u)<31 := by have := sz_bump (k-unit i.val) u h1; omega
      rw [show shifted i.val (distance u+distance v) ((k,a)::ts)=
        (k-unit i.val+(distance u+distance v),a*digit k i.val)::shifted i.val (distance u+distance v) ts by
        simp [shifted,zero]]
      change (a*digit k i.val) • mon _+polynomial _=_
      rw [eqn,←Nat.add_assoc,mon_bump _ v h2,mon_bump _ u h1,map_add,map_nsmul,mon_dec k i pos]
      push_cast [nsmul_eq_mul]
      ring

end A179967PrefixRaw
end

section
namespace A179967PrefixRaw
open MvPolynomial
set_option maxHeartbeats 1200000 in
theorem insert_exact (c : Fin 3) (l : Bag) (fit : Fits l) :
    polynomial (insert c.val l)=A179967PrefixGeometry.directional c (polynomial l) := by
  fin_cases c
  · change value mon ([shifted (0 : Fin 6).val (distance (some (0 : Fin 6))+distance (some (0 : Fin 6))) l,
        shifted (1 : Fin 6).val (distance (some (0 : Fin 6))+distance (some (1 : Fin 6))) l,
        shifted (2 : Fin 6).val (distance (some (0 : Fin 6))+distance (some (2 : Fin 6))) l,
        shifted (3 : Fin 6).val (distance (some (1 : Fin 6))+distance (some (1 : Fin 6))) l,
        shifted (4 : Fin 6).val (distance (some (1 : Fin 6))+distance (some (2 : Fin 6))) l,
        shifted (5 : Fin 6).val (distance (some (2 : Fin 6))+distance (some (2 : Fin 6))) l].foldl combine []) = _
    rw [value_folds]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value,zero_add,add_zero]
    change polynomial (shifted (0 : Fin 6).val (distance (some (0 : Fin 6))+distance (some (0 : Fin 6))) l)+(polynomial (shifted (1 : Fin 6).val (distance (some (0 : Fin 6))+distance (some (1 : Fin 6))) l)+(polynomial (shifted (2 : Fin 6).val (distance (some (0 : Fin 6))+distance (some (2 : Fin 6))) l)+(polynomial (shifted (3 : Fin 6).val (distance (some (1 : Fin 6))+distance (some (1 : Fin 6))) l)+(polynomial (shifted (4 : Fin 6).val (distance (some (1 : Fin 6))+distance (some (2 : Fin 6))) l)+(polynomial (shifted (5 : Fin 6).val (distance (some (2 : Fin 6))+distance (some (2 : Fin 6))) l)))))) = _
    simp only [shifted_poly l _ _ _ fit,variableOrOne]
    change _ = (X (0 : Fin 6) + 0)*(X (0 : Fin 6) + 0)*pderiv (0 : Fin 6) (polynomial l) + (X (0 : Fin 6) + 0)*(X (1 : Fin 6) + 0)*pderiv (1 : Fin 6) (polynomial l) + (X (0 : Fin 6) + 0)*(X (2 : Fin 6) + 0)*pderiv (2 : Fin 6) (polynomial l) + (X (1 : Fin 6) + 0)*(X (1 : Fin 6) + 0)*pderiv (3 : Fin 6) (polynomial l) + (X (1 : Fin 6) + 0)*(X (2 : Fin 6) + 0)*pderiv (4 : Fin 6) (polynomial l) + (X (2 : Fin 6) + 0)*(X (2 : Fin 6) + 0)*pderiv (5 : Fin 6) (polynomial l)
    ring
  · change value mon ([shifted (0 : Fin 6).val (distance (none : Option (Fin 6))+distance (none : Option (Fin 6))) l,
        shifted (0 : Fin 6).val (distance (none : Option (Fin 6))+distance (some (1 : Fin 6))) l,
        shifted (0 : Fin 6).val (distance (some (1 : Fin 6))+distance (none : Option (Fin 6))) l,
        shifted (0 : Fin 6).val (distance (some (1 : Fin 6))+distance (some (1 : Fin 6))) l,
        shifted (1 : Fin 6).val (distance (none : Option (Fin 6))+distance (some (3 : Fin 6))) l,
        shifted (1 : Fin 6).val (distance (some (1 : Fin 6))+distance (some (3 : Fin 6))) l,
        shifted (2 : Fin 6).val (distance (none : Option (Fin 6))+distance (some (4 : Fin 6))) l,
        shifted (2 : Fin 6).val (distance (some (1 : Fin 6))+distance (some (4 : Fin 6))) l,
        shifted (3 : Fin 6).val (distance (some (3 : Fin 6))+distance (some (3 : Fin 6))) l,
        shifted (4 : Fin 6).val (distance (some (3 : Fin 6))+distance (some (4 : Fin 6))) l,
        shifted (5 : Fin 6).val (distance (some (4 : Fin 6))+distance (some (4 : Fin 6))) l].foldl combine []) = _
    rw [value_folds]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value,zero_add,add_zero]
    change polynomial (shifted (0 : Fin 6).val (distance (none : Option (Fin 6))+distance (none : Option (Fin 6))) l)+(polynomial (shifted (0 : Fin 6).val (distance (none : Option (Fin 6))+distance (some (1 : Fin 6))) l)+(polynomial (shifted (0 : Fin 6).val (distance (some (1 : Fin 6))+distance (none : Option (Fin 6))) l)+(polynomial (shifted (0 : Fin 6).val (distance (some (1 : Fin 6))+distance (some (1 : Fin 6))) l)+(polynomial (shifted (1 : Fin 6).val (distance (none : Option (Fin 6))+distance (some (3 : Fin 6))) l)+(polynomial (shifted (1 : Fin 6).val (distance (some (1 : Fin 6))+distance (some (3 : Fin 6))) l)+(polynomial (shifted (2 : Fin 6).val (distance (none : Option (Fin 6))+distance (some (4 : Fin 6))) l)+(polynomial (shifted (2 : Fin 6).val (distance (some (1 : Fin 6))+distance (some (4 : Fin 6))) l)+(polynomial (shifted (3 : Fin 6).val (distance (some (3 : Fin 6))+distance (some (3 : Fin 6))) l)+(polynomial (shifted (4 : Fin 6).val (distance (some (3 : Fin 6))+distance (some (4 : Fin 6))) l)+(polynomial (shifted (5 : Fin 6).val (distance (some (4 : Fin 6))+distance (some (4 : Fin 6))) l))))))))))) = _
    simp only [shifted_poly l _ _ _ fit,variableOrOne]
    change _ = (X (1 : Fin 6) + 1)*(X (1 : Fin 6) + 1)*pderiv (0 : Fin 6) (polynomial l) + (X (1 : Fin 6) + 1)*(X (3 : Fin 6) + 0)*pderiv (1 : Fin 6) (polynomial l) + (X (1 : Fin 6) + 1)*(X (4 : Fin 6) + 0)*pderiv (2 : Fin 6) (polynomial l) + (X (3 : Fin 6) + 0)*(X (3 : Fin 6) + 0)*pderiv (3 : Fin 6) (polynomial l) + (X (3 : Fin 6) + 0)*(X (4 : Fin 6) + 0)*pderiv (4 : Fin 6) (polynomial l) + (X (4 : Fin 6) + 0)*(X (4 : Fin 6) + 0)*pderiv (5 : Fin 6) (polynomial l)
    ring
  · change value mon ([shifted (0 : Fin 6).val (distance (some (2 : Fin 6))+distance (some (2 : Fin 6))) l,
        shifted (1 : Fin 6).val (distance (some (2 : Fin 6))+distance (none : Option (Fin 6))) l,
        shifted (1 : Fin 6).val (distance (some (2 : Fin 6))+distance (some (4 : Fin 6))) l,
        shifted (2 : Fin 6).val (distance (some (2 : Fin 6))+distance (some (5 : Fin 6))) l,
        shifted (3 : Fin 6).val (distance (none : Option (Fin 6))+distance (none : Option (Fin 6))) l,
        shifted (3 : Fin 6).val (distance (none : Option (Fin 6))+distance (some (4 : Fin 6))) l,
        shifted (3 : Fin 6).val (distance (some (4 : Fin 6))+distance (none : Option (Fin 6))) l,
        shifted (3 : Fin 6).val (distance (some (4 : Fin 6))+distance (some (4 : Fin 6))) l,
        shifted (4 : Fin 6).val (distance (none : Option (Fin 6))+distance (some (5 : Fin 6))) l,
        shifted (4 : Fin 6).val (distance (some (4 : Fin 6))+distance (some (5 : Fin 6))) l,
        shifted (5 : Fin 6).val (distance (some (5 : Fin 6))+distance (some (5 : Fin 6))) l].foldl combine []) = _
    rw [value_folds]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value,zero_add,add_zero]
    change polynomial (shifted (0 : Fin 6).val (distance (some (2 : Fin 6))+distance (some (2 : Fin 6))) l)+(polynomial (shifted (1 : Fin 6).val (distance (some (2 : Fin 6))+distance (none : Option (Fin 6))) l)+(polynomial (shifted (1 : Fin 6).val (distance (some (2 : Fin 6))+distance (some (4 : Fin 6))) l)+(polynomial (shifted (2 : Fin 6).val (distance (some (2 : Fin 6))+distance (some (5 : Fin 6))) l)+(polynomial (shifted (3 : Fin 6).val (distance (none : Option (Fin 6))+distance (none : Option (Fin 6))) l)+(polynomial (shifted (3 : Fin 6).val (distance (none : Option (Fin 6))+distance (some (4 : Fin 6))) l)+(polynomial (shifted (3 : Fin 6).val (distance (some (4 : Fin 6))+distance (none : Option (Fin 6))) l)+(polynomial (shifted (3 : Fin 6).val (distance (some (4 : Fin 6))+distance (some (4 : Fin 6))) l)+(polynomial (shifted (4 : Fin 6).val (distance (none : Option (Fin 6))+distance (some (5 : Fin 6))) l)+(polynomial (shifted (4 : Fin 6).val (distance (some (4 : Fin 6))+distance (some (5 : Fin 6))) l)+(polynomial (shifted (5 : Fin 6).val (distance (some (5 : Fin 6))+distance (some (5 : Fin 6))) l))))))))))) = _
    simp only [shifted_poly l _ _ _ fit,variableOrOne]
    change _ = (X (2 : Fin 6) + 0)*(X (2 : Fin 6) + 0)*pderiv (0 : Fin 6) (polynomial l) + (X (2 : Fin 6) + 0)*(X (4 : Fin 6) + 1)*pderiv (1 : Fin 6) (polynomial l) + (X (2 : Fin 6) + 0)*(X (5 : Fin 6) + 0)*pderiv (2 : Fin 6) (polynomial l) + (X (4 : Fin 6) + 1)*(X (4 : Fin 6) + 1)*pderiv (3 : Fin 6) (polynomial l) + (X (4 : Fin 6) + 1)*(X (5 : Fin 6) + 0)*pderiv (4 : Fin 6) (polynomial l) + (X (5 : Fin 6) + 0)*(X (5 : Fin 6) + 0)*pderiv (5 : Fin 6) (polynomial l)
    ring

end A179967PrefixRaw
end

section
namespace A179967PrefixRaw
open MvPolynomial

theorem model_start : polynomial start=(X 0+X 2)^2 := by
  have ez : powers 0 = 0 := by ext i; fin_cases i <;> rfl
  have one : mon 0=1 := by simp [mon,ez]
  have b0 : sz 0<31 := by simp [sz,ez]
  have two (i j : Fin 6) :
      mon (0+unit i.val+unit j.val) = X j * X i := by
    have b1 : sz (0+unit i.val)<31 := by rw [sz_inc _ _ b0]; simp [sz,ez]
    rw [mon_inc _ _ b1,mon_inc _ _ b0,one,mul_one]
  have a : mon 2=X 0*X 0 := two 0 0
  have b : mon 1025=X 2*X 0 := two 0 2
  have c : mon 2048=X 2*X 2 := two 2 2
  simp [start,polynomial,value,a,b,c,nsmul_eq_mul]
  ring

theorem family_agrees (bounded : ∀ k < 20, Fits (family k)) (t : ℕ) (ht : t≤20) :
    polynomial (family t)=A179967PrefixGeometry.family t := by
  induction t with
  | zero => exact model_start
  | succ k ih =>
    change polynomial (insert ((k+1)%3) (family k)) = _
    rw [show (k+1)%3 = (A179967PrefixGeometry.ic (k+1)).val from rfl,
      insert_exact _ _ (bounded _ (by omega)),ih (by omega)]
    rfl

end A179967PrefixRaw
end

section
namespace A179967PrefixSafety
open A179967PrefixRaw

private def All (P : ℕ → Prop) (l : Bag) : Prop := ∀ v∈l,P v.1

private theorem merge_all (P : ℕ → Prop) (t : ℕ) (l r : Bag) (hl : All P l) (hr : All P r) :
    All P (merge t l r) := by
  induction t generalizing l r with
  | zero =>
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · exact hl v h
    · exact hr v h
  | succ t ih =>
    cases l with
    | nil => exact hr
    | cons a l =>
      cases r with
      | nil => exact hl
      | cons b r =>
        obtain ⟨k,x⟩ := a
        obtain ⟨j,y⟩ := b
        have Hk := hl (k,x) (by simp)
        have Hj := hr (j,y) (by simp)
        have Hl : All P l := fun v h => hl v (List.mem_cons_of_mem _ h)
        have Hr : All P r := fun v h => hr v (List.mem_cons_of_mem _ h)
        simp only [merge]
        split_ifs
        · exact List.forall_mem_cons.mpr ⟨Hk,ih l r Hl Hr⟩
        · exact List.forall_mem_cons.mpr ⟨Hk,ih l _ Hl hr⟩
        · exact List.forall_mem_cons.mpr ⟨Hj,ih _ r hl Hr⟩

private theorem fold_all (P : ℕ → Prop) (xs : List Bag) (l : Bag)
    (hl : All P l) (hx : ∀ x∈xs,All P x) : All P (xs.foldl combine l) := by
  induction xs generalizing l with
  | nil => exact hl
  | cons x xs ih =>
    apply ih
    · exact merge_all P _ _ _ hl (hx x (by simp))
    · exact fun a ha => hx a (List.mem_cons_of_mem _ ha)

def maxUnit (c : ℕ) := if c=2 then 33554432 else 1048576

private theorem face_bound (p q : Fin 3) : face p q < 6 := by
  fin_cases p <;> fin_cases q <;> decide

private theorem unit_bound (c p : Fin 3) : unit (face c p) ≤ maxUnit c := by
  fin_cases c <;> fin_cases p <;> decide

private theorem factor_option (c p : Fin 3) (u : ℕ) (hu : u∈factors c p) :
    ∃ a : Option (Fin 6),distance a=u ∧ u ≤ maxUnit c := by
  have one : u=0 ∨ u=unit (face c p) := by
    unfold factors at hu
    split at hu <;> simp_all
  rcases one with rfl|rfl
  · exact ⟨none,rfl,Nat.zero_le _⟩
  · exact ⟨some ⟨_,face_bound c p⟩,rfl,unit_bound c p⟩

private theorem shifted_safe (l : Bag) (i : Fin 6) (u v : Option (Fin 6)) (b d lim : ℕ)
    (H : All (fun k => k≤b ∧ sz k≤d) l) (hd : d≤28)
    (hu : distance u≤lim) (hv : distance v≤lim) :
    All (fun k => k≤b+2*lim ∧ sz k≤d+1) (shifted i.val (distance u+distance v) l) := by
  intro e he
  obtain ⟨⟨k,x⟩,hk,ef⟩ := List.mem_filterMap.mp he
  have hx := H (k,x) hk
  change k≤b ∧ sz k≤d at hx
  by_cases h0 : digit k i.val=0
  · simp [h0] at ef
  · simp [h0] at ef
    subst e
    have dec := sz_dec k i (by omega)
    have bump1 := sz_bump (k-unit i.val) u (by omega)
    have bump2 := sz_bump (k-unit i.val+distance u) v (by omega)
    change k-unit i.val+(distance u+distance v)≤_ ∧ sz (k-unit i.val+(distance u+distance v))≤_
    rw [← Nat.add_assoc]
    omega

private theorem pair_bounds (p q : ℕ) (h : (p,q)∈pairs) : p<3 ∧ q<3 := by
  simp [pairs] at h
  omega

private theorem inserted_safe (l : Bag) (c : Fin 3) (b d : ℕ)
    (H : All (fun k => k≤b ∧ sz k≤d) l) (hd : d≤28) :
    All (fun k => k≤b+2*maxUnit c ∧ sz k≤d+1) (insert c l) := by
  apply fold_all
  · simp [All]
  · intro s hs
    obtain ⟨⟨p,q⟩,hpq,h⟩ := List.mem_flatMap.mp hs
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨hp,hq⟩ := pair_bounds p q hpq
    obtain ⟨u',eu,bu⟩ := factor_option c ⟨p,hp⟩ u hu
    obtain ⟨v',ev,bv⟩ := factor_option c ⟨q,hq⟩ v hv
    subst u; subst v
    apply shifted_safe l ⟨_,face_bound ⟨p,hp⟩ ⟨q,hq⟩⟩ u' v' b d (maxUnit c) H hd bu bv

def keyBound : ℕ → ℕ
  | 0 => 2048
  | t+1 => keyBound t+2*maxUnit ((t+1)%3)

private theorem start_safe : All (fun k => k≤2048 ∧ sz k≤2) start := by
  have hs (k : ℕ) : sz k = digit k 0 + digit k 1 + digit k 2 + digit k 3 + digit k 4 + digit k 5 := by
    simp [sz,Finsupp.degree_eq_sum,Fin.sum_univ_succ,Nat.add_assoc]
  simp [All,start,hs,digit,Nat.shiftRight_eq_div_pow]

theorem family_safe (t : ℕ) (ht : t≤20) : All (fun k => k≤keyBound t ∧ sz k≤t+2) (family t) := by
  induction t with
  | zero => exact start_safe
  | succ t ih =>
    exact inserted_safe _ ⟨_,Nat.mod_lt _ (by decide : 0<3)⟩ (keyBound t) (t+2)
      (ih (by omega)) (by omega)

theorem fits (t : ℕ) (ht : t≤20) : Fits (family t) := by
  intro e he
  exact (family_safe t ht e he).2.trans (by omega)

theorem final_keys (v : ℕ × ℕ) (h : v∈family 20) : v.1<2^30 := by
  exact (family_safe 20 (by decide) v h).1.trans_lt (by decide)

end A179967PrefixSafety
end

section
namespace A179967Complete

theorem registered : type_of% @OMA.S_oeis_a179967.main := by
  apply A179967SmallBridge.of_seed
  have sem := A179967PrefixRaw.family_agrees (fun k hk => A179967PrefixSafety.fits k (by omega)) 20 (by decide)
  funext a
  rw [← A179967PrefixGeometry.seed_polynomial,← sem,A179967SeedRead.extract _ a A179967PrefixSafety.final_keys,
    A179967SeedRead.evaluated]

end A179967Complete
end

theorem OMA.solution : type_of% @OMA.S_oeis_a179967.main :=
  A179967Complete.registered
