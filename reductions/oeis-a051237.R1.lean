import OMAStatements.S_oeis_a051237

namespace PrimePyramidLimit
open OMA.S_oeis_a051237

/-- A prime beyond the current sum gives an unused positive neighbor. -/
theorem fresh (l : List ℕ) : ∃ m : ℕ, 0 < m ∧ m ∉ l ∧ (l.headD 0+m).Prime := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (l.sum+l.headD 0+1)
  refine ⟨p-l.headD 0, by omega, ?_, ?_⟩
  · intro mem
    have bound := List.le_sum_of_mem mem
    omega
  · rwa [show l.headD 0+(p-l.headD 0)=p by omega]

theorem step_spec (k : ℕ) :
    let l := seqList k
    let m := (seqList (k+1)).headD 0
    (0 < m ∧ m ∉ l ∧ (l.headD 0+m).Prime) ∧
      ∀ z : ℕ, 0 < z → z ∉ l → (l.headD 0+z).Prime → m ≤ z := by
  let S := {z : ℕ | 0 < z ∧ z ∉ seqList k ∧ ((seqList k).headD 0+z).Prime}
  have ex : S.Nonempty := fresh (seqList k)
  change sInf S ∈ S ∧ _
  exact ⟨Nat.sInf_mem ex,fun z hz hnew hp => Nat.sInf_le (s:=S) ⟨hz,hnew,hp⟩⟩

theorem seq_cons (k : ℕ) :
    seqList (k+1) = (seqList (k+1)).headD 0 :: seqList k := rfl

theorem nodup (k : ℕ) : (seqList k).Nodup := by
  induction k with
  | zero => simp [seqList]
  | succ k ih => rw [seq_cons, List.nodup_cons]; exact ⟨(step_spec k).1.2.1,ih⟩

theorem positive (k : ℕ) : ∀ z ∈ seqList k, 0 < z := by
  induction k with
  | zero => simp [seqList]
  | succ k ih =>
    rw [seq_cons]
    intro z hz
    rcases List.mem_cons.mp hz with h | h
    · subst z
      exact (step_spec k).1.1
    · exact ih _ h

end PrimePyramidLimit

namespace OMA.R_oeis_a051237_R1
open OMA.S_oeis_a051237

/-- Finite order argument: a candidate extending the first k+1 unrestricted
greedy entries forces the lexicographically earliest row's entry at k. -/
def H1 : Prop := ∀ n k : ℕ, ∀ t : List ℕ,
  IsPyramidRow n ((seqList k).reverse ++ t) →
  ∃ l : List ℕ, IsEarliestRow n l ∧ l[k]? = some (A055265 (k+1))

/-- For bounded balanced deletions in sufficiently large even prime-sum graphs,
any opposite-parity surviving endpoints admit a spanning path. -/
def H2 : Prop := ∀ C : ℕ, ∃ L : ℕ, ∀ M ≥ L, ∀ D : List ℕ,
  D.Nodup → D.length ≤ C → (∀ z ∈ D, 1 ≤ z ∧ z ≤ 2*M) →
  D.countP (fun z => z%2 == 0) = D.countP (fun z => z%2 == 1) →
  ∀ x y : ℕ, 1 ≤ x → x ≤ 2*M → 1 ≤ y → y ≤ 2*M →
  x ∉ D → y ∉ D → x%2 ≠ y%2 →
  ∃ u : List ℕ, (x::u).Nodup ∧ (x::u).getLast? = some y ∧
    (x::u).IsChain (fun a b => (a+b).Prime) ∧
    ∀ z : ℕ, z ∈ x::u ↔ 1 ≤ z ∧ z ≤ 2*M ∧ z ∉ D

end OMA.R_oeis_a051237_R1

namespace PrimePyramidSpanning
open OMA.S_oeis_a051237 PrimePyramidLimit OMA.R_oeis_a051237_R1

private theorem size (i : ℕ) : (seqList i).length=i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [seq_cons, List.length_cons, ih]

private theorem head_mem (i : ℕ) : (seqList i).headD 0 ∈ seqList i := by
  cases i with
  | zero => simp [seqList]
  | succ i => nth_rw 2 [seq_cons i]; exact List.mem_cons_self

private theorem parity (i : ℕ) : (seqList i).headD 0 % 2 = (i+1)%2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h := (step_spec i).1
    have pos := positive i _ (head_mem i)
    have ne : (seqList i).headD 0 ≠ (seqList (i+1)).headD 0 := by
      intro eq
      exact h.2.1 (eq ▸ head_mem i)
    have prime := h.2.2
    have odd := prime.odd_of_ne_two (by omega)
    obtain ⟨w,hw⟩ := odd
    omega

private theorem counts (i : ℕ) :
    (seqList i).countP (fun z => z%2 == 0) = (i+1)/2 ∧
    (seqList i).countP (fun z => z%2 == 1) = (i+2)/2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [seq_cons i]
    simp only [List.countP_cons,ih.1,ih.2]
    have hp := parity (i+1)
    split <;> split <;> simp_all <;> omega

private theorem begins (i : ℕ) : (seqList i).reverse.head? = some 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [seq_cons,List.reverse_cons]
    simp [List.head?_append,ih]

private theorem prime_chain (i : ℕ) :
    (seqList i).reverse.IsChain (fun a b => (a+b).Prime) := by
  induction i with
  | zero => simp [seqList]
  | succ i ih =>
    rw [seq_cons,List.reverse_cons]
    apply ih.append (by simp)
    intro x hx y hy
    have hx' : x=(seqList i).headD 0 := by
      rw [List.getLast?_reverse] at hx
      cases e : seqList i with
      | nil => simp [e] at hx
      | cons v t => simpa [e] using hx.symm
    have hy' : y=(seqList (i+1)).headD 0 := by simpa using hy.symm
    rw [hx',hy']
    exact (step_spec i).1.2.2


private theorem extend_at {n i C L : ℕ}
    (paths : ∀ M ≥ L, ∀ D : List ℕ, D.Nodup → D.length ≤ C →
      (∀ z ∈ D, 1 ≤ z ∧ z ≤ 2*M) →
      D.countP (fun z => z%2 == 0) = D.countP (fun z => z%2 == 1) →
      ∀ x y : ℕ, 1 ≤ x → x ≤ 2*M → 1 ≤ y → y ≤ 2*M →
      x ∉ D → y ∉ D → x%2 ≠ y%2 →
      ∃ u : List ℕ, (x::u).Nodup ∧ (x::u).getLast? = some y ∧
        (x::u).IsChain (fun a b => (a+b).Prime) ∧
        ∀ z : ℕ, z ∈ x::u ↔ 1 ≤ z ∧ z ≤ 2*M ∧ z ∉ D)
    (large : 2*L ≤ n) (hn : 1 ≤ n) (capacity : i+2 ≤ C)
    (bounded : ∀ z ∈ seqList (i+1), z < n) (par : (i+1)%2=n%2) :
    ∃ u : List ℕ, IsPyramidRow n ((seqList (i+1)).reverse ++ u) := by
  let q := seqList i
  let x := (seqList (i+1)).headD 0
  let M := (n+1)/2
  let D := if n%2=1 then (n+1)::q else q
  have ambient : 2*M = n+n%2 := by dsimp [M]; omega
  have qbound {z} (hz : z ∈ q) : z < n := bounded z ((seq_cons i) ▸ List.mem_cons_of_mem _ hz)
  have mx : x < n := bounded x (head_mem (i+1))
  have pos := (step_spec i).1.1
  have freshx : x ∉ q := (step_spec i).1.2.1
  have DM (z : ℕ) : z ∈ D ↔ z ∈ q ∨ (z=n+1 ∧ n%2=1) := by
    by_cases h : n%2=1 <;> simp [D,h,or_comm]
  have nd : D.Nodup := by
    by_cases h : n%2=1
    · simp only [D,if_pos h,List.nodup_cons]
      exact ⟨fun hz => by have := qbound hz; omega, nodup i⟩
    · simpa [D,h,q] using nodup i
  have sz : D.length ≤ C := by
    by_cases h : n%2=1 <;> simp [D,h,q,size] <;> omega
  have inside : ∀ z ∈ D, 1 ≤ z ∧ z ≤ 2*M := by
    intro z hz
    rcases (DM z).1 hz with h | ⟨rfl,h⟩
    · exact ⟨positive i z h,by have := qbound h; omega⟩
    · omega
  have balance : D.countP (fun z => z%2 == 0) = D.countP (fun z => z%2 == 1) := by
    by_cases h : n%2=1
    · have ee : (n+1)%2=0 := by omega
      simp [D,h,ee,q,(counts i).1,(counts i).2]
      omega
    · simp [D,h,q,(counts i).1,(counts i).2]
      omega
  have xD : x ∉ D := by
    rw [DM]; push Not; exact ⟨freshx,by omega⟩
  have nD : n ∉ D := by
    rw [DM]; push Not; exact ⟨fun h => (Nat.lt_irrefl _ (qbound h)),by omega⟩
  have xp : x%2 ≠ n%2 := by have := parity (i+1); dsimp [x]; omega
  obtain ⟨u,nu,last,chain,mem⟩ := paths M (by dsimp [M];omega) D nd sz inside balance
    x n pos (by omega) hn (by omega) xD nD xp
  have rev : (seqList (i+1)).reverse = q.reverse ++ [x] :=
    (congrArg List.reverse (seq_cons i)).trans List.reverse_cons
  refine ⟨u, ?_⟩
  rw [rev,List.append_assoc,List.singleton_append]
  have distinct : (q.reverse ++ x::u).Nodup := by
    apply List.nodup_append'.2
    refine ⟨(List.nodup_reverse.mpr (nodup i)),nu,?_⟩
    intro z hq hu
    exact (mem z).1 hu |>.2.2 ((DM _).2 (Or.inl (List.mem_reverse.mp hq)))
  have covers (z : ℕ) : z ∈ q.reverse ++ x::u ↔ 1 ≤ z ∧ z ≤ n := by
    simp only [List.mem_append,List.mem_reverse,mem]
    by_cases hz : z ∈ q
    · have := positive i _ hz
      have := qbound hz
      simp [hz]; omega
    · rw [DM]
      simp only [hz,false_or]
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (List.perm_ext_iff_of_nodup distinct
      ((List.nodup_range).map (show Function.Injective (fun z : ℕ => z+1) by exact Nat.succ_injective))).mpr
    intro z
    rw [covers,List.mem_map]
    constructor
    · rintro ⟨hz,hzn⟩
      exact ⟨z-1,List.mem_range.mpr (by omega),by omega⟩
    · rintro ⟨b,hb,rfl⟩
      have := List.mem_range.mp hb
      omega
  · rw [List.head?_append,show q.reverse.head? = some 1 from begins i]
    rfl
  · simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using last
  · change (q.reverse ++ x::u).IsChain (fun a b => (a+b).Prime)
    have good := prime_chain (i+1)
    rw [rev] at good
    simpa only [List.append_assoc,List.singleton_append] using
      (good.append_overlap (l₃:=u) chain (by simp))

private theorem prefix_grows {k j : ℕ} (le : k ≤ j) :
    ∃ t : List ℕ, (seqList j).reverse = (seqList k).reverse ++ t := by
  induction le with
  | refl => exact ⟨[], by simp⟩
  | step h ih =>
    obtain ⟨t,e⟩ := ih
    rw [seq_cons,List.reverse_cons,e,List.append_assoc]
    exact ⟨_,rfl⟩

theorem full (h1 : H1) (h2 : H2) : type_of% @OMA.S_oeis_a051237.main := by
  intro k hk
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨L,paths⟩ := h2 (a+3)
  apply Filter.eventually_atTop.2
  refine ⟨(seqList (a+2)).sum+2*L+1, ?_⟩
  intro n hn
  let i := if (a+1)%2=n%2 then a else a+1
  have choice : i=a ∨ i=a+1 := by dsimp [i]; split <;> simp_all
  have par : (i+1)%2=n%2 := by dsimp [i]; split <;> omega
  have bounded : ∀ z ∈ seqList (i+1), z<n := by
    intro z hz
    have mem : z ∈ seqList (a+2) := by
      rcases choice with e|e
      · rw [seq_cons (a+1)]
        exact List.mem_cons_of_mem _ (e ▸ hz)
      · simpa [e] using hz
    have := List.le_sum_of_mem mem
    omega
  obtain ⟨u,hu⟩ := extend_at paths (by omega) (by omega) (by omega) bounded par
  obtain ⟨t,eq⟩ := prefix_grows (k:=a) (j:=i+1) (by omega)
  rw [eq,List.append_assoc] at hu
  simpa using h1 n a (t++u) hu

end PrimePyramidSpanning
    
namespace OMA.R_oeis_a051237_R1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a051237.main :=
  PrimePyramidSpanning.full

end OMA.R_oeis_a051237_R1
