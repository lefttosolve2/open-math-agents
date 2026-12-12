import OMAReductions.R_oeis_a372032_R2
import Mathlib

/-! The prefix and partner lemmas below are by @er3s56, building on @RoaringRagnar's dyadic argument. They are reproduced from the signed project source at https://github.com/er3s56/open-math-agents/blob/f518243aae54deb0ecbba2bebdae0b87d799c4fa/research/oeis-a372032/A372032XorPartners.lean. The arithmetic progression theorems below are proved separately. -/

/-!
# Delayed XOR partners in the greedy sequence A372032

The pivot at step `k` is the OEIS term with index `k+1`. If a positive
number `m` never occurs, each pivot whose XOR partner with `m` is still
unused forces a new greedy choice strictly between 1 and `m`.
The definitions `terms`, `choose`, and `a` below come from the project's
original statement for https://oeis.org/A372032.
-/

namespace A372032

open OMA.S_oeis_a372032

noncomputable abbrev pivot (k : ℕ) : ℕ := (terms k).getD k 0
noncomputable abbrev pick (k : ℕ) : ℕ := choose (terms k) (k + 1)

def values : Set ℕ := Set.range (fun k : ℕ ↦ a (k + 1))

private def allowed (L : List ℕ) (t m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ 0 < m ^^^ t ∧ (m ^^^ t) ∉ L ∧ m ^^^ t ≠ m

private theorem twice (x t : ℕ) : (x ^^^ t) ^^^ t = x := by simp

private theorem changes (m t : ℕ) (ht : 0 < t) : m ^^^ t ≠ m := by
  intro he
  have : t = 0 := calc
    t = m ^^^ (m ^^^ t) := by simp
    _ = m ^^^ m := by rw [he]
    _ = 0 := Nat.xor_self _
  omega

private theorem exists_allowed (L : List ℕ) (t : ℕ) (ht : 0 < t) :
    ∃ m, allowed L t m := by
  let used := insert 0 L.toFinset
  let forbidden := used ∪ used.image (fun x ↦ x ^^^ t)
  obtain ⟨m, hm⟩ := forbidden.finite_toSet.exists_notMem
  have h1 : m ∉ used := fun h ↦ hm (Finset.mem_union_left _ h)
  have h2 : m ^^^ t ∉ used := fun h ↦
    hm (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m ^^^ t, h, twice m t⟩))
  simp only [used, Finset.mem_insert, List.mem_toFinset, not_or] at h1 h2
  exact ⟨m, Nat.pos_of_ne_zero h1.1, h1.2, Nat.pos_of_ne_zero h2.1, h2.2, changes m t ht⟩

private theorem succ_terms (k : ℕ) :
    terms (k + 1) = terms k ++ [pick k, pick k ^^^ pivot k] := rfl

private theorem length_terms (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [succ_terms]; simp [ih]; omega

private theorem mem_later {k j x : ℕ} (h : k ≤ j) (hx : x ∈ terms k) : x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact List.mem_append_left _ ih

private theorem pivot_mem (k : ℕ) : pivot k ∈ terms k := by
  have h : k < (terms k).length := by rw [length_terms]; omega
  rw [pivot, List.getD_eq_getElem _ 0 h]
  exact List.getElem_mem h

private theorem pick_good_of {k : ℕ} (ht : 0 < pivot k) :
    allowed (terms k) (pivot k) (pick k) := by
  apply Nat.sInf_mem (s := {m | allowed (terms k) (pivot k) m})
  exact exists_allowed _ _ ht

private theorem terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have hg := pick_good_of (ih (pivot k) (pivot_mem k))
    intro x hx
    rw [succ_terms, List.mem_append, List.mem_cons, List.mem_singleton] at hx
    rcases hx with hx | rfl | rfl
    · exact ih _ hx
    · exact hg.1
    · exact hg.2.2.1

private theorem pick_good (k : ℕ) : allowed (terms k) (pivot k) (pick k) :=
  pick_good_of (terms_pos k _ (pivot_mem k))

private theorem pick_mem (k : ℕ) : pick k ∈ terms (k + 1) := by simp [succ_terms]

private theorem pick_injective : Function.Injective pick := by
  have hne {i j : ℕ} (h : i < j) : pick i ≠ pick j := by
    intro heq
    exact (pick_good j).2.1 (heq ▸ mem_later h (pick_mem i))
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact (hne h heq).elim
  · exact h
  · exact (hne h heq.symm).elim

private theorem entry_stable {i k j : ℕ} (h : k ≤ j) (hi : i < (terms k).length) :
    (terms j).getD i 0 = (terms k).getD i 0 := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [succ_terms, List.getD_append, ih]
    rw [length_terms] at hi ⊢
    omega

theorem pivot_eq_a (k : ℕ) : pivot k = a (k + 1) := by
  change (terms k).getD k 0 = (terms (k + 1)).getD ((k + 1) - 1) 0
  rw [Nat.add_sub_cancel, entry_stable (Nat.le_succ k) (by rw [length_terms]; omega)]

theorem prefix_in_values {k x : ℕ} (hx : x ∈ terms k) : x ∈ values := by
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  refine ⟨i, ?_⟩
  change a (i + 1) = x
  rw [← pivot_eq_a]
  have hii : i < (terms i).length := by rw [length_terms]; omega
  calc
    pivot i = (terms (max k i)).getD i 0 := (entry_stable (le_max_right k i) hii).symm
    _ = (terms k).getD i 0 := entry_stable (le_max_left k i) hi
    _ = x := (List.getD_eq_getElem _ 0 hi).trans hxi

/-- Steps where the translate of the pivot by m is absent from the old prefix. -/
def delayed (m : ℕ) : Set ℕ := {k | m ^^^ pivot k ∉ terms k}

private theorem small_pick_at {m k : ℕ} (hm : 0 < m) (hmiss : m ∉ terms (k + 1))
    (hd : k ∈ delayed m) : pick k ∈ Finset.Ico 2 m := by
  have hmp : m ≠ pivot k := fun h ↦ hmiss (h ▸ mem_later (Nat.le_succ k) (pivot_mem k))
  have hx : 0 < m ^^^ pivot k := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hmp
    calc
      m = (m ^^^ pivot k) ^^^ pivot k := (twice m (pivot k)).symm
      _ = pivot k := by rw [h, Nat.zero_xor]
  have hgood : allowed (terms k) (pivot k) m :=
    ⟨hm, fun hv ↦ hmiss (mem_later (Nat.le_succ k) hv), hx, hd,
      changes _ _ (terms_pos k _ (pivot_mem k))⟩
  have hle : pick k ≤ m := Nat.sInf_le (s := {z | allowed (terms k) (pivot k) z}) hgood
  have hm' : pick k ≠ m := fun h ↦ hmiss (h ▸ pick_mem k)
  have h1 : (1 : ℕ) ∈ terms k := mem_later (Nat.zero_le k) (by simp [terms])
  have hp1 : pick k ≠ 1 := fun h ↦ (pick_good k).2.1 (h ▸ h1)
  have hp0 := (pick_good k).1
  exact Finset.mem_Ico.mpr ⟨by omega, lt_of_le_of_ne hle hm'⟩

private theorem small_pick {m k : ℕ} (hm : 0 < m) (hmiss : m ∉ values)
    (hd : k ∈ delayed m) : pick k ∈ Finset.Ico 2 m :=
  small_pick_at hm (fun hv ↦ hmiss (prefix_in_values hv)) hd

/-- Every delayed partner charges a different even-position output in [2,m). -/
theorem delayed_finite {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values) :
    (delayed m).Finite := by
  have h := (Finset.Ico 2 m).finite_toSet.preimage pick_injective.injOn
  exact h.subset (fun _ hx ↦ small_pick hm hmiss hx)

private theorem card_picks {m : ℕ} (s : Finset ℕ)
    (hs : ∀ k ∈ s, pick k ∈ Finset.Ico 2 m) : s.card ≤ m - 2 := by
  have hsub : s.image pick ⊆ Finset.Ico 2 m := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact hs k hk
  calc
    s.card = (s.image pick).card := (Finset.card_image_of_injective _ pick_injective).symm
    _ ≤ (Finset.Ico 2 m).card := Finset.card_le_card hsub
    _ = m - 2 := Nat.card_Ico _ _

theorem delayed_card_le {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k ∈ delayed m) : s.card ≤ m - 2 :=
  card_picks s (fun k hk ↦ small_pick hm hmiss (hs k hk))

/-- At most m-2 values that occur have a permanently absent m-XOR partner. -/
theorem missing_partners {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values) :
    ∃ E : Finset ℕ, E.card ≤ m - 2 ∧
      ∀ x ∈ values, x ∉ E → m ^^^ x ∈ values := by
  classical
  let d := (delayed_finite hm hmiss).toFinset
  have hd (k : ℕ) : k ∈ d ↔ k ∈ delayed m := Set.Finite.mem_toFinset _
  refine ⟨d.image pivot, Finset.card_image_le.trans (delayed_card_le hm hmiss d
    (fun k hk ↦ (hd k).mp hk)), ?_⟩
  rintro x ⟨k, hx⟩ hnot
  have he : pivot k = x := (pivot_eq_a k).trans hx
  by_contra hbad
  have hk : k ∈ delayed m := fun h ↦ hbad (he ▸ prefix_in_values h)
  exact hnot (Finset.mem_image.mpr ⟨k, (hd k).mpr hk, he⟩)

/-- The dyadic occurrence result observed and previously checked by RoaringRagnar
in team note 664929. This argument only needs the fact of occurrence:
if B were absent, all entries would stay below B, contradicting injectivity
of the greedy picks. -/
theorem powers_in_values (e : ℕ) : 2 ^ e ∈ values := by
  cases e with
  | zero => exact prefix_in_values (k := 0) (by simp [terms])
  | succ e =>
    let B := 2 ^ (e + 1)
    have hB : 1 < B := by
      have hp : 0 < 2 ^ e := by positivity
      dsimp [B]
      rw [pow_succ]
      omega
    change B ∈ values
    by_contra hmiss
    have below (k : ℕ) : ∀ x ∈ terms k, x < B := by
      induction k with
      | zero => simpa [terms] using hB
      | succ k ih =>
        have ht : pivot k < B := ih _ (pivot_mem k)
        have hpartner : B ≤ B ^^^ pivot k := by
          by_contra! hh
          have hc : (B ^^^ pivot k) ^^^ pivot k < B := Nat.xor_lt_two_pow hh ht
          simp only [twice, lt_self_iff_false] at hc
        have hallowed : allowed (terms k) (pivot k) B :=
          ⟨by omega, fun hb ↦ hmiss (prefix_in_values hb), by omega,
            fun hb ↦ (ih _ hb).not_ge hpartner, changes _ _ (terms_pos k _ (pivot_mem k))⟩
        have hle : pick k ≤ B := Nat.sInf_le (s := {z | allowed (terms k) (pivot k) z}) hallowed
        have hlt : pick k < B := lt_of_le_of_ne hle
          (fun h ↦ hmiss (h ▸ prefix_in_values (pick_mem k)))
        intro x hx
        rw [succ_terms, List.mem_append, List.mem_cons, List.mem_singleton] at hx
        rcases hx with hx | rfl | rfl
        · exact ih _ hx
        · exact hlt
        · exact Nat.xor_lt_two_pow hlt ht
    have hinf := Set.infinite_range_of_injective pick_injective
    apply hinf
    apply (Finset.range B).finite_toSet.subset
    rintro _ ⟨k, rfl⟩
    exact Finset.mem_range.mpr (below (k + 1) _ (pick_mem k))

end A372032


namespace XorProgressions

theorem xor_concat {x k : ℕ} (h : x<2^k) (b : ℕ) : x ^^^ (b*2^k) = x+b*2^k := by
  have p := Nat.two_pow_pos k
  have q : (x ^^^ (b*2^k))/2^k = b := by rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt h,Nat.mul_div_cancel _ p,Nat.zero_xor]
  have r : (x ^^^ (b*2^k))%2^k = x := by rw [Nat.xor_mod_two_pow,Nat.mod_eq_of_lt h,Nat.mul_mod_left,Nat.xor_zero]
  have c := Nat.mod_add_div (x ^^^ (b*2^k)) (2^k); rw [q,r,Nat.mul_comm] at c; exact c.symm

theorem large_idempotent_power {q : ℕ} (hq : 0<q) (lower : ℕ) :
    ∃ k : ℕ, 0<k ∧ lower<2^k ∧ (2^k)^2 ≡ 2^k [MOD q] := by
  let f (i : Fin (q+1)) : Fin q := ⟨2^i.val%q,Nat.mod_lt _ hq⟩
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have raw : ∃ a b : ℕ, a<b ∧ 2^b ≡ 2^a [MOD q] := by
    have vv : u.val≠v.val := fun h => ne (Fin.ext h)
    have h : 2^u.val ≡ 2^v.val [MOD q] := congrArg Fin.val e
    rcases lt_or_gt_of_ne vv with lt|lt
    · exact ⟨_,_,lt,h.symm⟩
    · exact ⟨_,_,lt,h⟩
  obtain ⟨a,b,ab,start⟩ := raw
  let p := b-a
  have pp : 0<p := by dsimp [p]; omega
  have period (n : ℕ) (hn : a≤n) : 2^(n+p) ≡ 2^n [MOD q] := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := start.mul_right (2^t)
    rw [← pow_add,← pow_add] at h
    simpa only [show a+t+p=b+t by dsimp [p]; omega] using h
  have iter (n t : ℕ) (hn : a≤n) : 2^(n+t*p) ≡ 2^n [MOD q] := by
    induction t with
    | zero => simp [Nat.ModEq]
    | succ t ih => rw [Nat.add_mul,one_mul,← Nat.add_assoc]; exact (period _ (by omega)).trans ih
  let k := (a+lower+1)*p
  have size : a+lower+1≤k := Nat.le_mul_of_pos_right _ pp
  refine ⟨k,by omega,lt_trans (by omega : lower<k) (Nat.lt_two_pow_self),?_⟩
  have h := iter k (a+lower+1) (by omega)
  change 2^(k+k) ≡ 2^k [MOD q] at h
  simpa [pow_two,pow_add] using h

private theorem iter_same {q Q : ℕ} (h : Q^2 ≡ Q [MOD q]) {j : ℕ} (hj : 0<j) : Q^j ≡ Q [MOD q] := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  clear hj
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih => rw [pow_succ]; exact (ih.mul_right Q).trans (by simpa [pow_two] using h)

/-- Any finite succession of translations by missing values preserves all
    sufficiently large powers of two in the range. -/
theorem dyadic_word (S : Set ℕ) (power : ∀k : ℕ, 2^k ∈ S)
    (near : ∀ m : ℕ, 0 < m → m∉S → ∃ K : ℕ, ∀ x≥K, x∈S → x ^^^ m∈S)
    (word : List ℕ) (miss : ∀m∈word, 0 < m ∧ m∉S) :
    ∃ K : ℕ, ∀ k≥K, (2^k ^^^ word.foldr (· ^^^ ·) 0) ∈ S := by
  induction word with
  | nil => exact ⟨0,fun k _ => by simpa using power k⟩
  | cons m l ih =>
    obtain ⟨K,ok⟩ := ih (fun i hi => miss i (List.mem_cons_of_mem _ hi))
    have mh := miss m (List.mem_cons_self ..)
    obtain ⟨T,step⟩ := near m mh.1 mh.2
    let v := l.foldr (· ^^^ ·) 0
    refine ⟨max K (max T v),?_⟩; intro k bound
    have large : max T v<2^k := lt_of_le_of_lt (by omega : max T v≤k) Nat.lt_two_pow_self
    have add : 2^k ^^^ v = v+2^k := by simpa [Nat.xor_comm] using xor_concat (k:=k) (x:=v) (by omega) 1
    have h := step (2^k ^^^ v) (by rw [add]; omega) (ok k (by omega))
    simpa [v,Nat.xor_assoc,Nat.xor_left_comm,Nat.xor_comm] using h

set_option maxHeartbeats 800000 in
/-- No tail of an arithmetic progression can be disjoint from such a set. -/
theorem profinite_density (S : Set ℕ) (power : ∀k : ℕ, 2^k ∈ S)
    (near : ∀ m : ℕ, 0 < m → m∉S → ∃ K : ℕ, ∀ x≥K, x∈S → x ^^^ m∈S)
    {q : ℕ} (hq : 0<q) (r N : ℕ) : ∃ x∈S, N<x ∧ x ≡ r [MOD q] := by
  by_contra! no
  have absent (x : ℕ) (large : N<x) (res : x ≡ r [MOD q]) : x∉S := fun xs => no x xs large res
  let m := r+q*(N+1)
  have mlarge : N< m := by dsimp [m]; have := Nat.le_mul_of_pos_left (N+1) hq; omega
  have mr : m ≡ r [MOD q] := by simp [m,Nat.ModEq]
  obtain ⟨k,hk,hlarge,idem⟩ := large_idempotent_power hq (m+q+1)
  let Q := 2^k
  let b := 2^(k-1)-1
  have T : 2*b+2=Q := by
    have h : Q = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hk]
    have := Nat.two_pow_pos (k-1); dsimp [b]; omega
  change m+q+1<Q at hlarge
  change Q^2 ≡ Q [MOD q] at idem
  let C := m+(q-(b*Q)%q)
  let u := C+b*Q
  let v := C+b*Q^2
  have ch : C<Q := by dsimp [C]; omega
  have rm := Nat.mod_lt (b*Q) hq
  have decomp := Nat.mod_add_div (b*Q) q
  have cu : u=m+q*(1+(b*Q)/q) := by dsimp [u,C]; rw [Nat.mul_add,Nat.mul_one]; omega
  have ur : u ≡ r [MOD q] := by rw [cu]; exact (show m+q*(1+(b*Q)/q) ≡ m [MOD q] by simp [Nat.ModEq]).trans mr
  have vr : v ≡ r [MOD q] := ((idem.mul_left b).add_left C).trans ur
  have ul : N<u := by dsimp [u,C]; omega
  have vl : N<v := by dsimp [v,C]; omega
  have m0 := absent m mlarge mr; have u0 := absent u ul ur; have v0 := absent v vl vr
  have word : ∀w∈[m,u,v],0<w ∧ w∉S := by
    intro w hw; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> first | exact ⟨by omega,m0⟩ | exact ⟨by omega,u0⟩ | exact ⟨by omega,v0⟩
  obtain ⟨K,occ⟩ := dyadic_word S power near [m,u,v] word
  have ux : u=C ^^^ (b*Q) := (xor_concat ch b).symm
  have vx : v=C ^^^ (b*Q^2) := by
    have h := xor_concat ch (b*Q); simpa [v,pow_two,Nat.mul_assoc] using h.symm
  let mask := m+b*Q+b*Q^2
  have low : m+b*Q<Q^2 := by
    have hb : b+1≤Q := by omega
    calc
      _ < Q+b*Q := Nat.add_lt_add_right (by omega) _
      _ = (b+1)*Q := by ring
      _ ≤ Q^2 := by simpa [pow_two] using Nat.mul_le_mul_right Q hb
  have bits : [m,u,v].foldr (· ^^^ ·) 0=mask := by
    change m ^^^ (u ^^^ (v ^^^ 0))=mask
    rw [Nat.xor_zero,ux,vx]
    have swap (i j : ℕ) : (C ^^^ i) ^^^ (C ^^^ j) = i ^^^ j := by simp [Nat.xor_left_comm,Nat.xor_assoc]
    rw [swap,← Nat.xor_assoc,xor_concat (k:=k) (x:=m) (by omega) b]
    have kk : Q^2=2^(k*2) := (pow_mul _ _ _).symm
    unfold mask; rw [kk] at low ⊢; exact xor_concat low b
  let j := K+mask+1
  have bound : j ≤ k*j := Nat.le_mul_of_pos_left j hk
  have g := occ (k*j) (by dsimp [j] at *; omega)
  rw [bits] at g
  have big : mask <2^(k*j) := lt_trans (by dsimp [j] at *; omega : mask<k*j) Nat.lt_two_pow_self
  have cat : 2^(k*j) ^^^ mask = mask + 2^(k*j) := by simpa [Nat.xor_comm] using xor_concat big 1
  rw [cat,pow_mul] at g
  have idemj : Q^j ≡ Q [MOD q] := iter_same idem (by dsimp [j]; omega)
  have last : m+(2*b+1)*Q ≡ m [MOD q] := by
    apply Nat.ModEq.add_right_cancel' Q
    have e : m+(2*b+1)*Q+Q=m+Q^2 := calc
      _ = m+(2*b+2)*Q := by ring
      _ = _ := by rw [T]; ring
    rw [e]; exact idem.add_left m
  have result : mask+Q^j ≡ r [MOD q] := by
    calc
      _ ≡ (m+b*Q)+b*Q+Q [MOD q] := ((idem.mul_left b).add_left _).add idemj
      _ = m+(2*b+1)*Q := by ring
      _ ≡ r [MOD q] := last.trans mr
  exact absent (mask+Q^j) (by dsimp [mask]; omega) result g

end XorProgressions

namespace A372032
open OMA.S_oeis_a372032

private theorem partners_above (m : ℕ) (hm : 0 < m) (miss : m ∉ values) :
    ∃ K : ℕ, ∀ x≥K, x∈values → x ^^^ m∈values := by
  obtain ⟨E,_,ok⟩ := missing_partners hm miss
  refine ⟨E.sup id+1,?_⟩; intro x large mem
  have ne : x∉E := fun h => (by have := Finset.le_sup (f:=id) h; change x≤E.sup id at this; omega)
  simpa only [Nat.xor_comm x m] using ok x mem ne

/-- The greedy sequence attains arbitrarily large members of every arithmetic progression. -/
theorem every_progression {q : ℕ} (hq : 0<q) (r N : ℕ) :
    ∃ i : ℕ, N < a (i+1) ∧ a (i+1) ≡ r [MOD q] := by
  obtain ⟨x,⟨i,rfl⟩,hi,hq'⟩ := XorProgressions.profinite_density values powers_in_values partners_above hq r N
  exact ⟨i,hi,hq'⟩

end A372032


namespace XorProgressions

/-- Nim addition is bounded above by ordinary addition. -/
theorem xor_le_sum (x y : ℕ) : x ^^^ y ≤ x+y := by
  by_cases z : x+y=0
  · have hx : x=0 := by omega
    have hy : y=0 := by omega
    simp [hx,hy]
  have below := xor_le_sum (x/2) (y/2)
  have div : (x ^^^ y)/2 = (x/2) ^^^ (y/2) := Nat.xor_div_two
  have mod : (x ^^^ y)%2 = (x%2) ^^^ (y%2) := by simpa using Nat.xor_mod_two_pow (a:=x) (b:=y) (n:=1)
  have low : (x%2) ^^^ (y%2) ≤ x%2 + y%2 := by
    have first := Nat.mod_two_eq_zero_or_one x; have second := Nat.mod_two_eq_zero_or_one y
    rcases first with a|a <;> rcases second with b|b <;> rw [a,b] <;> decide
  omega
termination_by x+y
decreasing_by omega

def Syndetic (T : Set ℕ) : Prop := ∃ L : ℕ, ∀ n : ℕ, ∃ x∈T, n≤x ∧ x≤n+L

def NearPeriod (S : Set ℕ) (u : ℕ) : Prop := ∃ K : ℕ, ∀ x≥K, (x∈S ↔ x ^^^ u∈S)

end XorProgressions


namespace XorProgressions

/-- At least `k` distinct members occur below `C*(k+1)`, uniformly in `k`. -/
def LinearSupply (S : Set ℕ) : Prop := ∃ C : ℕ, 0<C ∧ ∀ k : ℕ,
  ∃ E : Finset ℕ, k ≤ E.card ∧ ∀ x∈E, x∈S ∧ x≤C*(k+1)

end XorProgressions
namespace A372032
open OMA.S_oeis_a372032 XorProgressions

private theorem small_greedy (k : ℕ) : pick k ≤ 4*(k+1) := by
  let L:=terms k
  let used:=insert 0 L.toFinset
  let banned:=used ∪ used.image (fun i => i ^^^ pivot k)
  have cap : used.card ≤ 2*k+2 := by
    have bound := Finset.card_insert_le 0 L.toFinset
    have len := List.toFinset_card_le L
    rw [show L.length=2*k+1 from length_terms k] at len; dsimp [used]; omega
  have size := Finset.card_union_le used (used.image (fun i => i ^^^ pivot k))
  have im := Finset.card_image_le (s:=used) (f:=fun i => i ^^^ pivot k)
  have more : banned.card < (Finset.range (4*(k+1)+1)).card := by rw [Finset.card_range]; dsimp [banned]; omega
  obtain ⟨m,hm,free⟩ := Finset.exists_mem_notMem_of_card_lt_card more
  have ch : m ∉ used := fun h => free (Finset.mem_union_left _ h)
  have cp : m ^^^ pivot k ∉ used := fun h => free (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,by simp⟩))
  simp only [used,Finset.mem_insert,List.mem_toFinset,not_or] at ch cp
  have feasible : allowed L (pivot k) m := ⟨Nat.pos_of_ne_zero ch.1,ch.2,Nat.pos_of_ne_zero cp.1,cp.2,changes _ _ (terms_pos k _ (pivot_mem k))⟩
  have min : pick k ≤ m := Nat.sInf_le (s:={m : ℕ | allowed L (pivot k) m}) feasible
  exact min.trans (Finset.mem_range_succ_iff.mp hm)

private theorem children (k : ℕ) : pivot (2*k+1) = pick k ∧ pivot (2*k+2)=pick k ^^^ pivot k := by
  have first := entry_stable (i:=2*k+1) (k:=k+1) (j:=2*k+1) (by omega) (by rw [length_terms]; omega)
  have second := entry_stable (i:=2*k+2) (k:=k+1) (j:=2*k+2) (by omega) (by rw [length_terms]; omega)
  rw [succ_terms k,List.getD_append_right _ _ _ _ (by rw [length_terms] <;> omega),length_terms] at first second
  exact ⟨by simpa [pivot] using first,by simpa [pivot] using second⟩

/-- The value at positive index `j` is at most `4*j`. -/
theorem index_bound (k : ℕ) : a (k+1) ≤ 4*(k+1) := by
  rw [← pivot_eq_a]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases zero : k=0
    · subst k; decide
    let j:=(k-1)/2
    have hj : j<k := by dsimp [j]; omega
    obtain first|second : k=2*j+1 ∨ k=2*j+2 := by dsimp [j]; omega
    · rw [first,(children j).1]; have := small_greedy j; omega
    · rw [second,(children j).2]; have := xor_le_sum (pick j) (pivot j); have := small_greedy j; have := ih j hj; omega

end A372032

namespace A372032
open OMA.S_oeis_a372032

end A372032

open OMA.S_oeis_a372032 in
theorem OMA.solution : OMA.R_oeis_a372032_R2.H2 := by
  intro m q hm hq
  obtain ⟨k,_,res⟩ := A372032.every_progression (by omega : 0<q) m 0
  let U := {j : ℕ | 0 < j ∧ a j ≡ m [MOD q]}
  have mem : sInf U ∈ U := Nat.sInf_mem ⟨k+1,Nat.succ_pos _,res⟩
  refine ⟨mem.1,mem.2,?_⟩
  change a (sInf U) ≤ 4*sInf U
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero mem.1.ne'; rw [e]; exact A372032.index_bound i
