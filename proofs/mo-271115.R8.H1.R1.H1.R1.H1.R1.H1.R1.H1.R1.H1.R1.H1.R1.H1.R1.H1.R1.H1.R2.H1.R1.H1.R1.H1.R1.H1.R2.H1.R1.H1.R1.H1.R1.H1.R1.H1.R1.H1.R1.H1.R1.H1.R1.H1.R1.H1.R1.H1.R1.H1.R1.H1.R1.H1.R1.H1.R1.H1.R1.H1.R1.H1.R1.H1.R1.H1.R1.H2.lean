import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
import Mathlib.Algebra.Order.Field.Rat

/-! Place four columns and then arbitrarily many pairs.
The first three shifts control both the number of excess marks and the
number of triples. Charge three types of hit on the fourth shift to stay
within the bounds for rearranging pairs and for packing the large rows.
All rows of size at least three come from the same four columns.
Their shared labels reduce the number of forbidden relative shifts.
Credit: @Katsurado
-/
namespace ToroidalR8Dense

section
namespace ToroidalTradeShift
open Finset

variable {n : ℕ} [NeZero n]

/-- If a multiple of the difference is a nonzero half-turn, multiplication
by that factor alternates between two distinct values along each orbit.
Use the smaller value as the start of an edge. -/
theorem perfect_of_half (d : Fin n) (k : ℕ) (nz : k • d ≠ 0)
    (half : k • d + k • d = 0) :
    ∃ s : Finset (Finset (Fin n)), 2*s.card=n ∧
      (∀ e∈s, ∃ x : Fin n, e={x,x+d}) ∧
      ∀ e∈s, ∀ f∈s, e≠f → Disjoint e f := by
  classical
  let S := univ.filter (fun x : Fin n => k • x < k • (x+d))
  have flip (x : Fin n) : x+d ∈ S ↔ x ∉ S := by
    have ne : k • (x+d) ≠ k • x := by
      rw [nsmul_add]
      intro h
      exact nz (add_left_cancel (h.trans (add_zero (k • x)).symm))
    have back : k • (x+d+d) = k • x := by
      rw [nsmul_add,nsmul_add,add_assoc,half,add_zero]
    simp only [S,mem_filter,mem_univ,true_and,back,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h ne⟩
  have shifted : S.map (Equiv.addRight d).toEmbedding = Sᶜ := by
    ext y
    rw [mem_map,mem_compl]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact fun h => (flip x).mp h hx
    · intro h
      refine ⟨y-d,?_,sub_add_cancel y d⟩
      by_contra miss
      exact h (by simpa using (flip (y-d)).mpr miss)
  have count := congrArg Finset.card shifted
  rw [card_map,card_compl,Fintype.card_fin] at count
  have twice : 2*S.card=n := by omega
  let E (x : Fin n) : Finset (Fin n) := {x,x+d}
  have apart (x y : Fin n) (hx : x∈S) (hy : y∈S) : x ≠ y+d := by
    intro eq
    exact (flip y).mp (eq ▸ hx) hy
  have same : (S.image E).card = S.card := by
    apply card_image_iff.mpr
    intro x hx y hy eq
    have hit : x∈E y := by rw [←eq]; exact mem_insert_self _ _
    simp only [E,mem_insert,mem_singleton] at hit
    exact hit.resolve_right (apart x y hx hy)
  refine ⟨S.image E,by rw [same,twice],?_,?_⟩
  · intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact ⟨x,rfl⟩
  · intro e he f hf ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    have xy : x≠y := fun eq => ne (congrArg E eq)
    apply disjoint_left.mpr
    intro z a b
    simp only [E,mem_insert,mem_singleton] at a b
    rcases a with a|a <;> rcases b with b|b
    · exact xy (a.symm.trans b)
    · exact apart x y hx hy (a.symm.trans b)
    · exact apart y x hy hx (b.symm.trans a)
    · exact xy (add_right_cancel (a.symm.trans b))

theorem perfect (d : Fin n) (nz : d ≠ 0)
    (ord : (2:ℕ) • d=0 ∨ (4:ℕ) • d=0 ∨ ((6:ℕ) • d=0 ∧ (3:ℕ) • d≠0)) :
    ∃ s : Finset (Finset (Fin n)), 2*s.card=n ∧
      (∀ e∈s, ∃ x : Fin n, e={x,x+d}) ∧
      ∀ e∈s, ∀ f∈s, e≠f → Disjoint e f := by
  by_cases two : (2:ℕ) • d=0
  · exact perfect_of_half d 1 (by simpa using nz) (by rw [←add_nsmul]; exact two)
  rcases ord with h|h|⟨h,three⟩
  · exact (two h).elim
  · exact perfect_of_half d 2 two (by rw [←add_nsmul]; exact h)
  · exact perfect_of_half d 3 three (by rw [←add_nsmul]; exact h)

end ToroidalTradeShift
end

section
namespace ToroidalTradeShift
open Finset

variable {n : ℕ} [NeZero n]

/-- Exact orders used in the initial matching. -/
def smallOrder (k : ℕ) (d : Fin n) : Prop :=
  (k=2 ∧ (2:ℕ) • d=0 ∧ d≠0) ∨
  (k=4 ∧ (4:ℕ) • d=0 ∧ (2:ℕ) • d≠0) ∨
  (k=6 ∧ (6:ℕ) • d=0 ∧ (2:ℕ) • d≠0 ∧ (3:ℕ) • d≠0)

private theorem halfValue (d : Fin n) (two : (2:ℕ) • d=0) (nz : d≠0) :
    2*d.val=n := by
  have eq := congrArg Fin.val two
  rw [two_nsmul,Fin.val_add_eq_ite,Fin.val_zero] at eq
  have ne : d.val ≠ 0 := fun h => nz (Fin.ext h)
  split at eq <;> omega

/-- Either the forward or the backward step is exactly n/k. -/
theorem smallOrder.value {k : ℕ} {d : Fin n} (hd : smallOrder k d) :
    k*d.val=n ∨ k*(n-d.val)=n := by
  rcases hd with ⟨rfl,two,nz⟩ | ⟨rfl,four,notTwo⟩ | ⟨rfl,six,notTwo,notThree⟩
  · exact Or.inl (halfValue d two nz)
  · have h := halfValue ((2:ℕ) • d) (by rw [two_nsmul,←add_nsmul]; exact four) notTwo
    rw [two_nsmul,Fin.val_add_eq_ite] at h
    split at h <;> omega
  · have h := halfValue ((3:ℕ) • d) (by rw [two_nsmul,←add_nsmul]; exact six) notThree
    have avoid : d.val+d.val ≠ n := by
      intro same
      apply notTwo
      apply Fin.ext
      rw [two_nsmul,Fin.val_add_eq_ite,Fin.val_zero]
      split <;> omega
    have expand : (3:ℕ) • d = d+d+d := by
      rw [show (3:ℕ)=2+1 by decide,succ_nsmul,two_nsmul]
    rw [expand,Fin.val_add_eq_ite,Fin.val_add_eq_ite] at h
    split_ifs at h <;> omega

theorem smallOrder.dvd {k : ℕ} {d : Fin n} (hd : smallOrder k d) : k ∣ n := by
  rcases hd.value with h|h
  · exact ⟨d.val,h.symm⟩
  · exact ⟨n-d.val,h.symm⟩

theorem sameOrder (k : ℕ) (d e : Fin n) (hd : smallOrder k d) (he : smallOrder k e) :
    (d=e ∨ d= -e) ∧ k ∣ n := by
  refine ⟨?_,hd.dvd⟩
  have pos : 0<k := by
    rcases hd with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have close : d.val=e.val ∨ d.val+e.val=n := by
    rcases hd.value with a|a <;> rcases he.value with b|b
    all_goals
      have eq := Nat.eq_of_mul_eq_mul_left pos (a.trans b.symm)
      omega
  rcases close with h|h
  · exact Or.inl (Fin.ext h)
  · right
    apply add_eq_zero_iff_eq_neg.mp
    apply Fin.ext
    rw [Fin.val_add_eq_ite,Fin.val_zero]
    split <;> omega

/-- The third step returns to x, so the translated second point cannot be free. -/
theorem noThree (R : Finset (Fin n)) (d : Fin n) (three : (3:ℕ) • d=0)
    (free : ∀ y∈R, y+d∉R) (x : Fin n) (hx : x∈R) : x + (2:ℕ) • d ∉ R := by
  intro hit
  apply free _ hit
  have stop : (2:ℕ) • d + d = 0 := (succ_nsmul d 2).symm.trans three
  rw [add_assoc,stop,add_zero]
  exact hx

end ToroidalTradeShift
end

section
namespace ToroidalTradeSmall
open Finset

variable {K : Type}

/-- A matching is a family of disjoint two-element sets. -/
def Matching (M : Finset (Finset K)) : Prop :=
  (∀ e ∈ M, e.card = 2) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

theorem Matching.subset {M N : Finset (Finset K)} (h : Matching M) (sub : N ⊆ M) :
    Matching N :=
  ⟨fun e he => h.1 e (sub he),
   fun e he f hf => h.2 e (sub he) f (sub hf)⟩

variable [DecidableEq K]

def freeEdges (M : Finset (Finset K)) (F : Finset K) :=
  M.filter (fun e => Disjoint e F)

private def blocked (M : Finset (Finset K)) (F : Finset K) :=
  M.filter (fun e => ¬ Disjoint e F)

/-- Every discarded edge can be assigned a distinct forbidden point. -/
private theorem loss (M : Finset (Finset K)) (h : Matching M) (F : Finset K) :
    (blocked M F).card ≤ F.card := by
  classical
  have witness (e : blocked M F) : ∃ x ∈ e.val, x ∈ F :=
    not_disjoint_iff.mp (mem_filter.mp e.property).2
  choose x inside forbidden using witness
  let pick (e : blocked M F) : F := ⟨x e, forbidden e⟩
  have inj : Function.Injective pick := by
    intro e f same
    by_contra ne
    have distinct : e.val ≠ f.val := fun eq => ne (Subtype.ext eq)
    have apart := h.2 _ (mem_filter.mp e.property).1 _ (mem_filter.mp f.property).1 distinct
    have eq : x e = x f := congrArg Subtype.val same
    exact disjoint_left.mp apart (inside e) (eq ▸ inside f)
  have bound := Fintype.card_le_of_injective pick inj
  simpa only [Fintype.card_coe] using bound

private theorem splitCard (M : Finset (Finset K)) (F : Finset K) :
    (freeEdges M F).card + (blocked M F).card = M.card :=
  card_filter_add_card_filter_not (s := M) (fun e => Disjoint e F)

theorem available (M : Finset (Finset K)) (h : Matching M) (F : Finset K) :
    M.card ≤ (freeEdges M F).card + F.card := by
  have := splitCard M F
  have := loss M h F
  omega

/-- If the red matching is larger, some red edge meets at most one blue edge. -/
private theorem cheap (R B : Finset (Finset K)) (red : Matching R) (blue : Matching B)
    (more : B.card < R.card) : ∃ e ∈ R, (blocked B e).card ≤ 1 := by
  classical
  have count : (∑ e ∈ R, (blocked B e).card) = ∑ f ∈ B, (blocked R f).card := by
    simp only [blocked, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    apply sum_congr rfl
    intro e _
    have eq : Disjoint f e ↔ Disjoint e f := disjoint_comm
    simp only [eq]
  by_contra bad
  have inequality : R.card * 2 ≤ B.card * 2 := by
    calc
      R.card * 2 = ∑ _ ∈ R, (2 : ℕ) := by simp
      _ ≤ ∑ e ∈ R, (blocked B e).card := by
        apply sum_le_sum
        intro e he
        have h : ¬ (blocked B e).card ≤ 1 := fun low => bad ⟨e,he,low⟩
        omega
      _ = ∑ f ∈ B, (blocked R f).card := count
      _ ≤ ∑ _ ∈ B, (2 : ℕ) := by
        apply sum_le_sum
        intro f hf
        exact (loss R red f).trans (blue.1 f hf).le
      _ = B.card * 2 := by simp
  omega

/-- The red matching has one spare edge. When the blue matching has no spare
edge, the red matching is strictly larger and we can use a cheap red edge. -/
theorem mix (R B : Finset (Finset K)) (red : Matching R) (blue : Matching B)
    (a b : ℕ) (hr : a+b < R.card) (hb : a+b ≤ B.card) :
    ∃ X ⊆ R, ∃ Y ⊆ B, X.card = a ∧ Y.card = b ∧
      ∀ e ∈ X, ∀ f ∈ Y, Disjoint e f := by
  classical
  induction a generalizing R B with
  | zero =>
    obtain ⟨Y,sub,eq⟩ := exists_subset_card_eq (show b ≤ B.card by omega)
    exact ⟨∅, empty_subset _, Y, sub, card_empty, eq, by simp⟩
  | succ a ih =>
    have pick : ∃ e ∈ R, a+b ≤ (freeEdges B e).card := by
      by_cases more : B.card < R.card
      · obtain ⟨e,he,low⟩ := cheap R B red blue more
        have split := splitCard B e
        exact ⟨e,he,by omega⟩
      · obtain ⟨e,he⟩ := card_pos.mp (show 0 < R.card by omega)
        have free := available B blue e
        have size := red.1 e he
        exact ⟨e,he,by omega⟩
    obtain ⟨e,he,bound⟩ := pick
    have rest : a+b < (R.erase e).card := by
      rw [card_erase_of_mem he]
      omega
    have sub : freeEdges B e ⊆ B := filter_subset _ _
    obtain ⟨X,hX,Y,hY,cx,cy,apart⟩ := ih (R.erase e) (freeEdges B e)
      (red.subset (erase_subset e R)) (blue.subset sub) rest bound
    have fresh : e ∉ X := fun h => (mem_erase.mp (hX h)).1 rfl
    refine ⟨insert e X,insert_subset he (hX.trans (erase_subset e R)),
      Y,hY.trans sub,?_,cy,?_⟩
    · rw [card_insert_of_notMem fresh,cx]
    · intro u hu v hv
      rcases mem_insert.mp hu with rfl|hx
      · exact (mem_filter.mp (hY hv)).2.symm
      · exact apart u hx v hv

/-- Reserve any requested mix of two types after deleting forbidden points.
For two perfect matchings of size n/2 the hypotheses say a+b < n/2-|F|. -/
theorem two (F : Finset K) (R B : Finset (Finset K)) (red : Matching R)
    (blue : Matching B) (a b : ℕ)
    (hr : a+b+F.card < R.card) (hb : a+b+F.card < B.card) :
    ∃ X ⊆ R, ∃ Y ⊆ B, X.card = a ∧ Y.card = b ∧
      (∀ e ∈ X, Disjoint e F) ∧ (∀ e ∈ Y, Disjoint e F) ∧
      (∀ e ∈ X, ∀ f ∈ Y, Disjoint e f) := by
  classical
  have sr : freeEdges R F ⊆ R := filter_subset _ _
  have sb : freeEdges B F ⊆ B := filter_subset _ _
  have left := available R red F
  have right := available B blue F
  obtain ⟨X,hX,Y,hY,cx,cy,apart⟩ := mix (freeEdges R F) (freeEdges B F)
    (red.subset sr) (blue.subset sb) a b (by omega) (by omega)
  exact ⟨X,hX.trans sr,Y,hY.trans sb,cx,cy,
    fun _ h => (mem_filter.mp (hX h)).2, fun _ h => (mem_filter.mp (hY h)).2, apart⟩

end ToroidalTradeSmall
end

section
namespace ToroidalTradeSmall
open Finset

/-- A single requested type needs no spare edge. -/
theorem one {K : Type} [DecidableEq K] (F : Finset K) (M : Finset (Finset K))
    (h : Matching M) (a : ℕ) (room : a+F.card ≤ M.card) :
    ∃ X ⊆ M, X.card = a ∧ ∀ e ∈ X, Disjoint e F := by
  have bound := available M h F
  obtain ⟨X,sub,size⟩ := exists_subset_card_eq (show a ≤ (freeEdges M F).card by omega)
  have keep : freeEdges M F ⊆ M := filter_subset _ _
  exact ⟨X,sub.trans keep,size,fun _ he => (mem_filter.mp (sub he)).2⟩

/-- There is a spare slot for two types. If all three small orders are
needed, there are at least two spare slots. -/
theorem space (n f t q p : ℕ) (large : 97 ≤ n) (mass : 3*t+4*q ≤ f)
    (limit : 3*f ≤ n+8) (budget : 3*p+2*f ≤ n+1+t+q) (even : 2 ∣ n) :
    p+f < n/2 ∧ (12 ∣ n → 4 ≤ q → p+f+1 < n/2) := by
  obtain ⟨k,hk⟩ := even
  have half : n = 2*(n/2) := by omega
  have bound : 54*(p+f)+n+6*q ≤ 27*n+82 := by omega
  constructor
  · omega
  intro twelve four
  obtain ⟨l,hl⟩ := twelve
  have cases12 : n = 108 ∨ 120 ≤ n := by omega
  rcases cases12 with eq|big
  · by_cases more : 5 ≤ q
    · omega
    · have maxF : f ≤ 38 := by omega
      have maxT : t+q ≤ 11 := by omega
      omega
  · omega

end ToroidalTradeSmall
end

section
namespace ToroidalTradeSmall
open Finset

/-- A separator is needed exactly when both groups are present. -/
private def gap (a b : ℕ) : ℕ :=
  a+b+(if a>0 ∧ b>0 then 1 else 0)

private theorem gapMono {a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ y) :
    gap a b ≤ gap x y := by
  unfold gap
  split_ifs <;> omega

private theorem gapThree (a b c : ℕ) :
    gap (gap a b) c =
      a+b+c+(if a>0 ∧ b>0 then 1 else 0)+(if c>0 ∧ a+b>0 then 1 else 0) := by
  unfold gap
  split_ifs <;> omega

/-- Cut a sequence of two groups after m slots. If the cut passes the end
of the first nonempty group, skip its separator before taking the second. -/
private theorem splitGap (a b m : ℕ) :
    ∃ x ≤ a, ∃ y ≤ b, gap x y ≤ m ∧ gap (a-x) (b-y) ≤ gap a b - m := by
  by_cases first : m ≤ a
  · refine ⟨m,first,0,Nat.zero_le _,by simp [gap],?_⟩
    unfold gap
    split_ifs <;> omega
  by_cases empty : a = 0
  · subst a
    refine ⟨0,le_rfl,min b m,min_le_left _ _,?_,?_⟩
    · simpa [gap] using min_le_right b m
    · unfold gap
      split_ifs <;> omega
  refine ⟨a,le_rfl,min b (m-a-1),min_le_left _ _,?_,?_⟩
  · unfold gap
    split_ifs <;> omega
  · unfold gap
    split_ifs <;> omega

/-- Allocate three kinds of requests among arbitrary finite blocks.
A block uses one separator between successive nonempty groups. -/
theorem allocate {I : Type} (feasible : I → ℕ → ℕ → ℕ → Prop) (capacity : I → ℕ)
    (localFit : ∀ i a b c, a+b+c+(if a>0 ∧ b>0 then 1 else 0)+
      (if c>0 ∧ a+b>0 then 1 else 0) ≤ capacity i → feasible i a b c)
    (s : Finset I) (a b c : ℕ) (room : a+b+c+2 ≤ ∑ i∈s, capacity i) :
    ∃ x y z : I → ℕ, (∑ i∈s, x i) = a ∧ (∑ i∈s, y i) = b ∧ (∑ i∈s, z i) = c ∧
      ∀ i ∈ s, feasible i (x i) (y i) (z i) := by
  classical
  have need : gap (gap a b) c ≤ ∑ i∈s, capacity i := by
    rw [gapThree]
    split_ifs <;> omega
  clear room
  induction s using Finset.induction_on generalizing a b c with
  | empty =>
    rw [sum_empty,gapThree] at need
    have small : a+b+c ≤ 0 := by omega
    refine ⟨fun _ => 0,fun _ => 0,fun _ => 0,?_,?_,?_,by simp⟩
    · rw [sum_empty]; omega
    · rw [sum_empty]; omega
    · rw [sum_empty]; omega
  | @insert i s hi ih =>
    rw [sum_insert hi] at need
    obtain ⟨p,_,w,hw,left,right⟩ := splitGap (gap a b) c (capacity i)
    obtain ⟨u,hu,v,hv,uv,rest⟩ := splitGap a b p
    have fits : gap (gap u v) w ≤ capacity i := (gapMono uv le_rfl).trans left
    have rem : gap (gap (a-u) (b-v)) (c-w) ≤ ∑ j∈s, capacity j := by
      exact ((gapMono rest le_rfl).trans right).trans (by omega)
    obtain ⟨x,y,z,hx,hy,hz,ok⟩ := ih (a-u) (b-v) (c-w) rem
    let put (f : I → ℕ) (t : ℕ) (j : I) := if j=i then t else f j
    have old (f : I → ℕ) (t : ℕ) (j : I) (hj : j ∈ s) : put f t j = f j := by
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      exact if_neg ne
    have total (f : I → ℕ) (t : ℕ) :
        (∑ j∈insert i s, put f t j) = t + ∑ j∈s, f j := by
      rw [sum_insert hi,show put f t i = t by simp [put]]
      exact congrArg (t + ·) (sum_congr rfl (old f t))
    refine ⟨put x u,put y v,put z w,?_,?_,?_,?_⟩
    · rw [total,hx]; omega
    · rw [total,hy]; omega
    · rw [total,hz]; omega
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rw [gapThree] at fits
        simpa [put] using localFit _ u v w fits
      · rw [old x u j h,old y v j h,old z w j h]
        exact ok j h

end ToroidalTradeSmall
end

section
namespace ToroidalTradeShift
open Finset

variable {n k : ℕ} [NeZero n]

private theorem stepPos (h : n=12*k) : 0 < k := by
  have := NeZero.pos n
  omega

private theorem coordLt (h : n=12*k) (i : Fin k) (x : Fin 12) :
    i.val + x.val*k < n := by
  have bound := Nat.mul_le_mul_right k (show x.val+1 ≤ 12 by omega)
  rw [Nat.add_mul,Nat.one_mul] at bound
  omega

/-- The difference in the large cycle corresponding to d in the small cycle. -/
def lift12 (h : n=12*k) (d : Fin 12) : Fin n :=
  ⟨d.val*k,by rw [h]; exact Nat.mul_lt_mul_of_pos_right d.isLt (stepPos h)⟩

theorem lift12_val (h : n=12*k) (d : Fin 12) : (lift12 h d).val = d.val*k := rfl

/-- The coset with residue i consists of i, i+k, ..., i+11k. -/
def embed12 (h : n=12*k) (i : Fin k) : Fin 12 ↪ Fin n where
  toFun x := ⟨i.val+x.val*k,coordLt h i x⟩
  inj' := by
    intro x y eq
    have vals : i.val+x.val*k = i.val+y.val*k := congrArg Fin.val eq
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left (stepPos h)
    rw [Nat.mul_comm k, Nat.mul_comm k]
    exact Nat.add_left_cancel vals

theorem embed12_val (h : n=12*k) (i : Fin k) (x : Fin 12) :
    (embed12 h i x).val = i.val+x.val*k := rfl

def block12 (h : n=12*k) (i : Fin k) : Finset (Fin n) :=
  univ.map (embed12 h i)

theorem card_block12 (h : n=12*k) (i : Fin k) : (block12 h i).card=12 := by
  rw [block12,card_map,card_univ,Fintype.card_fin]

theorem disjoint_block12 (h : n=12*k) {i j : Fin k} (ne : i≠j) :
    Disjoint (block12 h i) (block12 h j) := by
  have between (a b : Fin k) (x y : Fin 12) (lt : x.val < y.val) :
      (embed12 h a x).val < (embed12 h b y).val := by
    have bound := Nat.mul_le_mul_right k (show x.val+1 ≤ y.val by omega)
    rw [Nat.add_mul,Nat.one_mul] at bound
    rw [embed12_val,embed12_val]
    omega
  apply disjoint_left.mpr
  intro z hi hj
  obtain ⟨x,_,ex⟩ := mem_map.mp hi
  obtain ⟨y,_,ey⟩ := mem_map.mp hj
  have same := congrArg Fin.val (ex.trans ey.symm)
  rcases lt_trichotomy x.val y.val with lt|eq|gt
  · exact (ne_of_lt (between i j x y lt)) same
  · rw [embed12_val,embed12_val,eq] at same
    exact ne (Fin.ext (Nat.add_right_cancel same))
  · exact (ne_of_lt (between j i y x gt)) same.symm

theorem cover_block12 (h : n=12*k) : univ.biUnion (block12 h) = univ := by
  apply eq_univ_of_forall
  intro z
  let i : Fin k := ⟨z.val%k,Nat.mod_lt _ (stepPos h)⟩
  let x : Fin 12 := ⟨z.val/k,(Nat.div_lt_iff_lt_mul (stepPos h)).mpr
    (by have := z.isLt; omega)⟩
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨x,mem_univ _,?_⟩⟩
  apply Fin.ext
  change z.val%k + z.val/k*k = z.val
  rw [Nat.mul_comm _ k,Nat.mod_add_div]

theorem embed12_add (h : n=12*k) (i : Fin k) (x d : Fin 12) :
    embed12 h i (x+d) = embed12 h i x + lift12 h d := by
  apply Fin.ext
  rw [Fin.val_add_eq_ite,embed12_val,embed12_val,lift12_val,Fin.val_add_eq_ite]
  by_cases inside : x.val+d.val < 12
  · have bound := Nat.mul_le_mul_right k (show x.val+d.val+1 ≤ 12 by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at bound
    split_ifs <;> simp only [Nat.add_mul,Nat.sub_mul] <;> omega
  · have bound := Nat.mul_le_mul_right k (show 12 ≤ x.val+d.val by omega)
    rw [Nat.add_mul] at bound
    split_ifs <;> simp only [Nat.add_mul,Nat.sub_mul] <;> omega

theorem embed12_sub (h : n=12*k) (i : Fin k) (x y : Fin 12) :
    embed12 h i x - embed12 h i y = lift12 h (x-y) := by
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm,←embed12_add,show y+(x-y)=x by abel]

private theorem lift12_add (h : n=12*k) (x y : Fin 12) :
    lift12 h (x+y) = lift12 h x + lift12 h y := by
  let i : Fin k := ⟨0,stepPos h⟩
  have base (a : Fin 12) : embed12 h i a = lift12 h a := by
    apply Fin.ext
    rw [embed12_val,lift12_val,show i.val=0 by rfl,Nat.zero_add]
  simpa only [base] using embed12_add h i x y

private theorem lift12_zero (h : n=12*k) (x : Fin 12) : lift12 h x = 0 ↔ x = 0 := by
  constructor
  · intro eq
    have val := congrArg Fin.val eq
    rw [lift12_val,Fin.val_zero] at val
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left (stepPos h)
    rw [Fin.val_zero,Nat.mul_zero,Nat.mul_comm]
    exact val
  · rintro rfl
    apply Fin.ext
    rw [lift12_val,Fin.val_zero,Fin.val_zero,Nat.zero_mul]

private theorem lift12_nsmul (h : n=12*k) (r : ℕ) (x : Fin 12) :
    lift12 h (r • x) = r • lift12 h x := by
  induction r with
  | zero =>
    rw [zero_nsmul,zero_nsmul]
    exact (lift12_zero h 0).mpr rfl
  | succ r ih => rw [succ_nsmul,succ_nsmul,lift12_add,ih]

theorem lift12_order (h : n=12*k) (r : ℕ) (x : Fin 12) (ord : smallOrder r x) :
    smallOrder r (lift12 h x) := by
  simpa only [smallOrder,ne_eq,←lift12_nsmul,lift12_zero] using ord

theorem order12_two (h : n=12*k) : smallOrder 2 (lift12 h 6) :=
  lift12_order h 2 6 (by unfold smallOrder; decide)

theorem order12_four (h : n=12*k) : smallOrder 4 (lift12 h 3) :=
  lift12_order h 4 3 (by unfold smallOrder; decide)

theorem order12_six (h : n=12*k) : smallOrder 6 (lift12 h 2) :=
  lift12_order h 6 2 (by unfold smallOrder; decide)

end ToroidalTradeShift
end

section
namespace ToroidalTradeSmall
open Finset

section
variable {K : Type} [DecidableEq K] [AddCommGroup K]

def Picks (d : K) (a : ℕ) (X : Finset (Finset K)) : Prop :=
  Matching X ∧ X.card=a ∧ ∀ u∈X, ∃ x : K, u={x,x+d}

def Mixed (F : Finset K) (d e g : K) (a b c : ℕ) : Prop :=
  ∃ X Y Z, Picks d a X ∧ Picks e b Y ∧ Picks g c Z ∧
    (∀ u∈X, Disjoint u F) ∧ (∀ u∈Y, Disjoint u F) ∧ (∀ u∈Z, Disjoint u F) ∧
    (∀ u∈X, ∀ v∈Y, Disjoint u v) ∧ (∀ u∈X, ∀ v∈Z, Disjoint u v) ∧
    (∀ u∈Y, ∀ v∈Z, Disjoint u v)

theorem emptyPicks (d : K) : Picks d 0 ∅ := by simp [Picks,Matching]

theorem Picks.subset {d : K} {a b : ℕ} {M X : Finset (Finset K)}
    (h : Picks d a M) (sub : X ⊆ M) (size : X.card=b) : Picks d b X :=
  ⟨h.1.subset sub,size,fun u hu => h.2.2 u (sub hu)⟩

end

section
variable {n : ℕ} [NeZero n]

def Perfect (d : Fin n) : Prop := ∃ M, Picks d (n/2) M

theorem makePerfect (d : Fin n) (nz : d ≠ 0)
    (ord : (2:ℕ) • d=0 ∨ (4:ℕ) • d=0 ∨ ((6:ℕ) • d=0 ∧ (3:ℕ) • d≠0)) :
    Perfect d := by
  obtain ⟨M,size,shape,apart⟩ := ToroidalTradeShift.perfect d nz ord
  refine ⟨M,⟨?_,apart⟩,by omega,shape⟩
  intro u hu
  obtain ⟨x,rfl⟩ := shape u hu
  have ne : x ≠ x+d := fun h => nz (add_left_cancel (h.symm.trans (add_zero x).symm))
  rw [card_insert_of_notMem (by simpa using ne : x ∉ ({x+d} : Finset (Fin n))),card_singleton]

theorem onePicks (F : Finset (Fin n)) (d : Fin n) (a : ℕ)
    (hd : 0<a → Perfect d) (room : a ≤ n/2-F.card) :
    ∃ X, Picks d a X ∧ ∀ u∈X, Disjoint u F := by
  by_cases ha : 0<a
  · obtain ⟨M,hM⟩ := hd ha
    obtain ⟨X,sub,size,free⟩ := one F M hM.1 a (by rw [hM.2.1]; omega)
    exact ⟨X,hM.subset sub size,free⟩
  have z : a=0 := by omega
  subst a
  exact ⟨∅,emptyPicks d,by simp⟩

theorem twoPicks (F : Finset (Fin n)) (d e : Fin n) (a b : ℕ)
    (hd : 0<a → Perfect d) (he : 0<b → Perfect e)
    (fit : a+b ≤ n/2-F.card) (extra : 0<a → 0<b → a+b+F.card < n/2) :
    ∃ X Y, Picks d a X ∧ Picks e b Y ∧
      (∀ u∈X, Disjoint u F) ∧ (∀ u∈Y, Disjoint u F) ∧
      ∀ u∈X, ∀ v∈Y, Disjoint u v := by
  by_cases ha : 0<a
  · by_cases hb : 0<b
    · obtain ⟨M,hM⟩ := hd ha
      obtain ⟨N,hN⟩ := he hb
      obtain ⟨X,sx,Y,sy,cx,cy,fx,fy,away⟩ := two F M N hM.1 hN.1 a b
        (by rw [hM.2.1]; exact extra ha hb) (by rw [hN.2.1]; exact extra ha hb)
      exact ⟨X,Y,hM.subset sx cx,hN.subset sy cy,fx,fy,away⟩
    have z : b=0 := by omega
    subst b
    obtain ⟨X,hX,fx⟩ := onePicks F d a hd (by omega)
    exact ⟨X,∅,hX,emptyPicks e,fx,by simp,by simp⟩
  have z : a=0 := by omega
  subst a
  obtain ⟨Y,hY,fy⟩ := onePicks F e b he (by omega)
  exact ⟨∅,Y,emptyPicks d,hY,by simp,fy,by simp⟩

/-- The order of a type with no requests is immaterial. -/
theorem mixedFew (F : Finset (Fin n)) (d e g : Fin n) (a b c : ℕ)
    (hd : 0<a → Perfect d) (he : 0<b → Perfect e) (hg : 0<c → Perfect g)
    (few : a=0 ∨ b=0 ∨ c=0)
    (room : a+b+c+(if a>0 ∧ b>0 then 1 else 0)+(if c>0 ∧ a+b>0 then 1 else 0) ≤ n/2-F.card) :
    Mixed F d e g a b c := by
  have fit : a+b+c ≤ n/2-F.card := by omega
  rcases few with rfl|rfl|rfl
  · have extra (hb : 0<b) (hc : 0<c) : b+c+F.card < n/2 := by
      rw [if_pos (show c>0 ∧ 0+b>0 from ⟨hc,by omega⟩)] at room
      omega
    obtain ⟨Y,Z,hY,hZ,fy,fz,yz⟩ := twoPicks F e g b c he hg (by omega) extra
    exact ⟨∅,Y,Z,emptyPicks d,hY,hZ,by simp,fy,fz,by simp,by simp,yz⟩
  · have extra (ha : 0<a) (hc : 0<c) : a+c+F.card < n/2 := by
      rw [if_pos (show c>0 ∧ a+0>0 from ⟨hc,by omega⟩)] at room
      omega
    obtain ⟨X,Z,hX,hZ,fx,fz,xz⟩ := twoPicks F d g a c hd hg (by omega) extra
    exact ⟨X,∅,Z,hX,emptyPicks e,hZ,fx,by simp,fz,by simp,xz,by simp⟩
  · have extra (ha : 0<a) (hb : 0<b) : a+b+F.card < n/2 := by
      rw [if_pos (show a>0 ∧ b>0 from ⟨ha,hb⟩)] at room
      omega
    obtain ⟨X,Y,hX,hY,fx,fy,xy⟩ := twoPicks F d e a b hd he (by omega) extra
    exact ⟨X,Y,∅,hX,hY,emptyPicks g,fx,fy,by simp,xy,by simp,by simp⟩

theorem mixedTwo (F : Finset (Fin n)) (d e g : Fin n) (a b c : ℕ)
    (hd : 0<a → Perfect d) (he : 0<b → Perfect e) (hg : 0<c → Perfect g)
    (few : a=0 ∨ b=0 ∨ c=0) (room : a+b+c+F.card < n/2) : Mixed F d e g a b c := by
  apply mixedFew F d e g a b c hd he hg few
  by_cases ab : a>0 ∧ b>0
  · have no : ¬ (c>0 ∧ a+b>0) := by omega
    rw [if_pos ab,if_neg no]
    omega
  · rw [if_neg ab]
    split <;> omega

end

private theorem insideTwelve (F T : Finset (Fin 12)) (a b c : ℕ)
    (X Y Z : Finset (Finset (Fin 12))) (free : Disjoint T F)
    (check : Picks 6 a X ∧ Picks 3 b Y ∧ Picks 2 c Z ∧
      (∀ u∈X, u ⊆ T) ∧ (∀ u∈Y, u ⊆ T) ∧ (∀ u∈Z, u ⊆ T) ∧
      (∀ u∈X, ∀ v∈Y, Disjoint u v) ∧ (∀ u∈X, ∀ v∈Z, Disjoint u v) ∧
      (∀ u∈Y, ∀ v∈Z, Disjoint u v)) : Mixed F 6 3 2 a b c := by
  obtain ⟨hx,hy,hz,sx,sy,sz,xy,xz,yz⟩ := check
  have away (u : Finset (Fin 12)) (sub : u ⊆ T) : Disjoint u F :=
    disjoint_left.mpr (fun _ hu hf => disjoint_left.mp free (sub hu) hf)
  exact ⟨X,Y,Z,hx,hy,hz,fun u hu => away u (sx u hu),
    fun u hu => away u (sy u hu),fun u hu => away u (sz u hu),xy,xz,yz⟩

set_option maxHeartbeats 0 in
private theorem oneEach (F : Finset (Fin 12)) (small : F.card ≤ 1) :
    Mixed F 6 3 2 1 1 1 := by
  let T : Finset (Fin 12) := {0,6,1,4,3,5}
  let T' : Finset (Fin 12) := {2,8,7,10,9,11}
  by_cases free : Disjoint T F
  · apply insideTwelve F T 1 1 1 {{0,6}} {{1,4}} {{3,5}} free
    unfold T Picks Matching
    simp only [forall_mem_insert,mem_singleton,forall_eq,subset_iff]
    decide +kernel
  have other : Disjoint T' F := by
    have sep : Disjoint T T' := by unfold T T'; decide +kernel
    obtain ⟨u,hu,fu⟩ := not_disjoint_iff.mp free
    apply disjoint_left.mpr
    intro v hv fv
    have eq : u=v := card_le_one.mp small u fu v fv
    exact disjoint_left.mp sep hu (eq.symm ▸ hv)
  apply insideTwelve F T' 1 1 1 {{2,8}} {{7,10}} {{9,11}} other
  unfold T' Picks Matching
  simp only [forall_mem_insert,mem_singleton,forall_eq,subset_iff]
  decide +kernel

set_option maxHeartbeats 0 in
theorem twelve (F : Finset (Fin 12)) (a b c : ℕ)
    (room : a+b+c+(if a>0 ∧ b>0 then 1 else 0)+(if c>0 ∧ a+b>0 then 1 else 0) ≤ 6-F.card) :
    Mixed F 6 3 2 a b c := by
  by_cases few : a=0 ∨ b=0 ∨ c=0
  · exact mixedFew F 6 3 2 a b c
      (fun _ => makePerfect 6 (by decide) (by decide))
      (fun _ => makePerfect 3 (by decide) (by decide))
      (fun _ => makePerfect 2 (by decide) (by decide)) few room
  have ab : a>0 ∧ b>0 := by omega
  have ca : c>0 ∧ a+b>0 := by omega
  rw [if_pos ab,if_pos ca] at room
  by_cases three : a+b+c=3
  · have ea : a=1 := by omega
    have eb : b=1 := by omega
    have ec : c=1 := by omega
    subst a b c
    exact oneEach F (by omega)
  have empty : F=∅ := card_eq_zero.mp (by omega)
  subst F
  have triples : (a=2 ∧ b=1 ∧ c=1) ∨ (a=1 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=1 ∧ c=2) := by omega
  rcases triples with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · apply insideTwelve ∅ univ 2 1 1 {{0,6},{2,8}} {{1,4}} {{3,5}} (by simp)
    unfold Picks Matching
    simp only [forall_mem_insert,mem_singleton,forall_eq,subset_iff]
    decide +kernel
  · apply insideTwelve ∅ univ 1 2 1 {{0,6}} {{1,4},{7,10}} {{3,5}} (by simp)
    unfold Picks Matching
    simp only [forall_mem_insert,mem_singleton,forall_eq,subset_iff]
    decide +kernel
  · apply insideTwelve ∅ univ 1 1 2 {{0,6}} {{1,4}} {{3,5},{7,9}} (by simp)
    unfold Picks Matching
    simp only [forall_mem_insert,mem_singleton,forall_eq,subset_iff]
    decide +kernel

end ToroidalTradeSmall
end

section
namespace ToroidalTradeSmall
open Finset ToroidalTradeShift

variable {n k : ℕ} [NeZero n]

private def forbidden12 (h : n=12*k) (F : Finset (Fin n)) (i : Fin k) : Finset (Fin 12) :=
  univ.filter (fun x => embed12 h i x ∈ F)

private theorem separate12 (h : n=12*k) {i j : Fin k} (ne : i ≠ j)
    (u v : Finset (Fin 12)) :
    Disjoint (u.map (embed12 h i)) (v.map (embed12 h j)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,ha⟩ := mem_map.mp hx
  obtain ⟨b,_,hb⟩ := mem_map.mp hy
  exact disjoint_left.mp (disjoint_block12 h ne)
    (mem_map.mpr ⟨a,mem_univ _,ha⟩) (mem_map.mpr ⟨b,mem_univ _,hb⟩)

/-- Each occupied position removes capacity in at most one block. -/
private theorem lost12 (h : n=12*k) (F : Finset (Fin n)) :
    (∑ i : Fin k, (forbidden12 h F i).card) ≤ F.card := by
  let part := fun i : Fin k => (forbidden12 h F i).map (embed12 h i)
  have apart : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint part := by
    intro i _ j _ ne
    exact separate12 h ne _ _
  have sub : univ.biUnion part ⊆ F := by
    intro y hy
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
    exact (mem_filter.mp hx).2
  have size := card_le_card sub
  rw [card_biUnion apart] at size
  simpa only [part,card_map] using size

private def gather12 (h : n=12*k) (X : Fin k → Finset (Finset (Fin 12))) :=
  univ.biUnion (fun i => (X i).image (Finset.map (embed12 h i)))

private theorem member12 {h : n=12*k} {X : Fin k → Finset (Finset (Fin 12))}
    {U : Finset (Fin n)} (mem : U ∈ gather12 h X) :
    ∃ i, ∃ u ∈ X i, U = u.map (embed12 h i) := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp mem
  obtain ⟨u,hu,eq⟩ := mem_image.mp hi
  exact ⟨i,u,hu,eq.symm⟩

private theorem gatherPicks (h : n=12*k) (d : Fin 12) (a : Fin k → ℕ)
    (X : Fin k → Finset (Finset (Fin 12))) (pick : ∀ i, Picks d (a i) (X i)) :
    Picks (lift12 h d) (∑ i, a i) (gather12 h X) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro U hU
    obtain ⟨i,u,hu,rfl⟩ := member12 hU
    rw [card_map]
    exact (pick i).1.1 u hu
  · intro U hU V hV ne
    obtain ⟨i,u,hu,rfl⟩ := member12 hU
    obtain ⟨j,v,hv,rfl⟩ := member12 hV
    by_cases same : i=j
    · subst j
      have diff : u ≠ v := fun e => ne (congrArg (Finset.map (embed12 h i)) e)
      exact (disjoint_map _).mpr ((pick i).1.2 u hu v hv diff)
    exact separate12 h same u v
  · have apart : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun i => (X i).image (Finset.map (embed12 h i))) := by
      intro i _ j _ ne
      apply disjoint_left.mpr
      intro U hU hV
      obtain ⟨u,hu,eu⟩ := mem_image.mp hU
      obtain ⟨v,_,ev⟩ := mem_image.mp hV
      have pos : 0 < (u.map (embed12 h i)).card := by
        rw [card_map,(pick i).1.1 u hu]
        decide
      obtain ⟨z,hz⟩ := card_pos.mp pos
      have eq : u.map (embed12 h i) = v.map (embed12 h j) := eu.trans ev.symm
      exact disjoint_left.mp (separate12 h ne u v) hz (eq ▸ hz)
    rw [gather12,card_biUnion apart]
    apply sum_congr rfl
    intro i _
    rw [← (pick i).2.1]
    exact card_image_iff.mpr (Finset.map_injective (embed12 h i)).injOn
  · intro U hU
    obtain ⟨i,u,hu,rfl⟩ := member12 hU
    obtain ⟨x,rfl⟩ := (pick i).2.2 u hu
    exact ⟨embed12 h i x,by rw [map_insert,map_singleton,embed12_add]⟩

private theorem gatherFree (h : n=12*k) (F : Finset (Fin n))
    (X : Fin k → Finset (Finset (Fin 12)))
    (free : ∀ i, ∀ u ∈ X i, Disjoint u (forbidden12 h F i)) :
    ∀ U ∈ gather12 h X, Disjoint U F := by
  intro U hU
  obtain ⟨i,u,hu,rfl⟩ := member12 hU
  apply disjoint_left.mpr
  intro y hy hf
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact disjoint_left.mp (free i u hu) hx (mem_filter.mpr ⟨mem_univ _,hf⟩)

private theorem gatherApart (h : n=12*k) (X Y : Fin k → Finset (Finset (Fin 12)))
    (apart : ∀ i, ∀ u ∈ X i, ∀ v ∈ Y i, Disjoint u v) :
    ∀ U ∈ gather12 h X, ∀ V ∈ gather12 h Y, Disjoint U V := by
  intro U hU V hV
  obtain ⟨i,u,hu,rfl⟩ := member12 hU
  obtain ⟨j,v,hv,rfl⟩ := member12 hV
  by_cases same : i=j
  · subst j
    exact (disjoint_map _).mpr (apart i u hu v hv)
  exact separate12 h same u v

/-- Place all three types by distributing their requests among cosets of
the subgroup of order twelve. -/
theorem three (h : n=12*k) (F : Finset (Fin n)) (a b c : ℕ)
    (room : a+b+c+F.card+2 ≤ n/2) :
    Mixed F (lift12 h 6) (lift12 h 3) (lift12 h 2) a b c := by
  classical
  let cap := fun i : Fin k => 6 - (forbidden12 h F i).card
  have enough : a+b+c+2 ≤ ∑ i, cap i := by
    have loss := lost12 h F
    have full : k*6 ≤ (∑ i, cap i) + ∑ i, (forbidden12 h F i).card := by
      rw [← sum_add_distrib]
      calc
        k*6 = ∑ _i : Fin k, (6 : ℕ) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i _
          dsimp only [cap]
          omega
    omega
  let feasible := fun (i : Fin k) => Mixed (forbidden12 h F i) 6 3 2
  obtain ⟨x,y,z,hx,hy,hz,fit⟩ :=
    allocate feasible cap (fun i => twelve (forbidden12 h F i)) univ a b c enough
  have each (i : Fin k) : Mixed (forbidden12 h F i) 6 3 2 (x i) (y i) (z i) :=
    fit i (mem_univ i)
  unfold Mixed at each
  choose X Y Z px py pz fx fy fz xy xz yz using each
  have ax := gatherPicks h 6 x X px
  have by' := gatherPicks h 3 y Y py
  have cz := gatherPicks h 2 z Z pz
  rw [hx] at ax
  rw [hy] at by'
  rw [hz] at cz
  exact ⟨gather12 h X,gather12 h Y,gather12 h Z,ax,by',cz,
    gatherFree h F X fx,gatherFree h F Y fy,gatherFree h F Z fz,
    gatherApart h X Y xy,gatherApart h X Z xz,gatherApart h Y Z yz⟩

end ToroidalTradeSmall
end

section
namespace ToroidalTradeSmall
open Finset

variable {I : Type} [DecidableEq I] {K : Type} [AddCommGroup K] [DecidableEq K]

private def Assigned (R : I → Finset K) (s : Finset I) (X : Finset (Finset K)) : Prop :=
  ∃ h : I → K, (∀ i∈s, ∀ x∈R i, ∃ v∈X, x+h i∈v) ∧
    ∀ i∈s, ∀ j∈s, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j

/-- Match each row to a distinct edge of the same difference. -/
private theorem assignOne (R : I → Finset K) (s : Finset I) (d : K)
    (rows : ∀ i∈s, ∃ x, R i = {x,x+d}) (X : Finset (Finset K))
    (p : Picks d s.card X) : Assigned R s X := by
  classical
  let e : s ≃ X := Finset.equivOfCardEq p.2.1.symm
  have can (i : s) : ∃ z : K, ∀ x∈R i.val, x+z ∈ (e i).val := by
    obtain ⟨a,ha⟩ := rows i.val i.property
    obtain ⟨b,hb⟩ := p.2.2 _ (e i).property
    refine ⟨b-a,?_⟩
    rw [ha,hb]
    intro x hx
    simp only [mem_insert,mem_singleton] at hx ⊢
    rcases hx with rfl|rfl
    · exact Or.inl (by abel)
    · exact Or.inr (by abel)
  choose move ok using can
  let h (i : I) := if hi : i∈s then move ⟨i,hi⟩ else 0
  have hit (i) (hi : i∈s) (x) (hx : x∈R i) : x+h i∈(e ⟨i,hi⟩).val := by
    simpa only [h,dif_pos hi] using ok ⟨i,hi⟩ x hx
  refine ⟨h,fun i hi x hx => ⟨_,(e ⟨i,hi⟩).property,hit i hi x hx⟩,?_⟩
  intro i hi j hj ne x hx y hy same
  have diff : (e ⟨i,hi⟩).val ≠ (e ⟨j,hj⟩).val :=
    fun he => ne (congrArg Subtype.val (e.injective (Subtype.ext he)))
  have apart := p.1.2 _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property diff
  exact disjoint_left.mp apart (hit i hi x hx) (same.symm ▸ hit j hj y hy)

private theorem combineAssigned {R : I → Finset K} {s t : Finset I}
    {X Y : Finset (Finset K)} (st : Disjoint s t)
    (a : Assigned R s X) (b : Assigned R t Y)
    (apart : ∀ v∈X, ∀ w∈Y, Disjoint v w) : Assigned R (s∪t) (X∪Y) := by
  obtain ⟨h,hit,sep⟩ := a
  obtain ⟨g,get,diff⟩ := b
  let z (i : I) := if i∈s then h i else g i
  have left (i) (hi : i∈s) : z i=h i := if_pos hi
  have right (j) (hj : j∈t) : z j=g j :=
    if_neg (fun hs => disjoint_left.mp st hs hj)
  have cross (i) (hi : i∈s) (j) (hj : j∈t) (x) (hx : x∈R i) (y) (hy : y∈R j) :
      x+h i ≠ y+g j := by
    obtain ⟨v,hv,iv⟩ := hit i hi x hx
    obtain ⟨w,hw,jw⟩ := get j hj y hy
    exact fun eq => disjoint_left.mp (apart v hv w hw) iv (eq.symm ▸ jw)
  refine ⟨z,?_,?_⟩
  · intro i hi x hx
    rcases mem_union.mp hi with hs|ht
    · obtain ⟨v,hv,iv⟩ := hit i hs x hx
      exact ⟨v,mem_union_left _ hv,by rwa [left i hs]⟩
    · obtain ⟨w,hw,iw⟩ := get i ht x hx
      exact ⟨w,mem_union_right _ hw,by rwa [right i ht]⟩
  · intro i hi j hj ne x hx y hy
    rcases mem_union.mp hi with is'|it <;> rcases mem_union.mp hj with js|jt
    · rw [left i is',left j js]
      exact sep i is' j js ne x hx y hy
    · rw [left i is',right j jt]
      exact cross i is' j jt x hx y hy
    · rw [right i it,left j js]
      exact (cross j js i it y hy x hx).symm
    · rw [right i it,right j jt]
      exact diff i it j jt ne x hx y hy

theorem assign (F : Finset K) (d e g : K) (R : I → Finset K) (s t u : Finset I)
    (st : Disjoint s t) (su : Disjoint s u) (tu : Disjoint t u)
    (a : ∀ i∈s, ∃ x, R i = {x,x+d}) (b : ∀ i∈t, ∃ x, R i = {x,x+e})
    (c : ∀ i∈u, ∃ x, R i = {x,x+g}) (m : Mixed F d e g s.card t.card u.card) :
    ∃ h : I → K, (∀ i∈s∪t∪u, ∀ x∈R i, x+h i ∉ F) ∧
      ∀ i∈s∪t∪u, ∀ j∈s∪t∪u, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j := by
  obtain ⟨X,Y,Z,px,py,pz,fx,fy,fz,xy,xz,yz⟩ := m
  have first := combineAssigned st (assignOne R s d a X px) (assignOne R t e b Y py) xy
  have last : ∀ v∈X∪Y, ∀ w∈Z, Disjoint v w := by
    intro v hv
    exact (mem_union.mp hv).elim (xz v) (yz v)
  obtain ⟨h,hit,sep⟩ := combineAssigned (disjoint_union_left.mpr ⟨su,tu⟩) first
    (assignOne R u g c Z pz) last
  refine ⟨h,?_,sep⟩
  intro i hi x hx
  obtain ⟨v,hv,iv⟩ := hit i hi x hx
  have clear : Disjoint v F := by
    rcases mem_union.mp hv with hxy|hz
    · exact (mem_union.mp hxy).elim (fx v) (fy v)
    · exact fz v hz
  exact disjoint_left.mp clear iv

end ToroidalTradeSmall
end

section
namespace ToroidalTradeSmall
open Finset ToroidalTradeShift

variable {n : ℕ} [NeZero n]

private theorem representative (R : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (k : ℕ)
    (rows : ∀ i∈s, ∃ x d, R i={x,x+d} ∧ smallOrder k d) :
    ∃ d : Fin n, 0<s.card → smallOrder k d := by
  by_cases live : 0<s.card
  · obtain ⟨i,hi⟩ := card_pos.mp live
    obtain ⟨_,d,_,hd⟩ := rows i hi
    exact ⟨d,fun _ => hd⟩
  exact ⟨0,fun pos => (live pos).elim⟩

/-- Reversing the endpoints absorbs a change of sign in the difference. -/
private theorem align (R : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (k : ℕ)
    (rows : ∀ i∈s, ∃ x d, R i={x,x+d} ∧ smallOrder k d)
    (d : Fin n) (hd : 0<s.card → smallOrder k d) :
    ∀ i∈s, ∃ x, R i={x,x+d} := by
  intro i hi
  obtain ⟨x,e,hx,he⟩ := rows i hi
  rcases (sameOrder k e d he (hd (card_pos.mpr ⟨i,hi⟩))).1 with eq|eq
  · exact ⟨x,by rw [hx,eq]⟩
  · refine ⟨x+e,?_⟩
    rw [hx,eq,show x + -d + d = x by abel]
    exact pair_comm _ _

private theorem perfectOrder {k : ℕ} {d : Fin n} (ord : smallOrder k d) : Perfect d := by
  have nz : d≠0 := by
    intro h
    rw [h] at ord
    simp [smallOrder] at ord
  apply makePerfect d nz
  rcases ord with ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_,ne⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h,ne⟩)

theorem initial (F : Finset (Fin n)) (R : Fin n → Finset (Fin n))
    (s t u : Finset (Fin n)) (st : Disjoint s t) (su : Disjoint s u) (tu : Disjoint t u)
    (a : ∀ i∈s, ∃ x d, R i={x,x+d} ∧ smallOrder 2 d)
    (b : ∀ i∈t, ∃ x d, R i={x,x+d} ∧ smallOrder 4 d)
    (c : ∀ i∈u, ∃ x d, R i={x,x+d} ∧ smallOrder 6 d)
    (room : 2 ∣ n → s.card+t.card+u.card+F.card<n/2)
    (room' : 12 ∣ n → 0<u.card → s.card+t.card+u.card+F.card+1<n/2) :
    ∃ h : Fin n → Fin n, (∀ i∈s∪t∪u, ∀ x∈R i, x+h i ∉ F) ∧
      ∀ i∈s∪t∪u, ∀ j∈s∪t∪u, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j := by
  by_cases empty : s.card=0 ∧ t.card=0 ∧ u.card=0
  · obtain ⟨hs,ht,hu⟩ := empty
    exact ⟨fun _ => 0,by simp [card_eq_zero.mp hs,card_eq_zero.mp ht,card_eq_zero.mp hu]⟩
  obtain ⟨d,hd⟩ := representative R s 2 a
  obtain ⟨e,he⟩ := representative R t 4 b
  obtain ⟨g,hg⟩ := representative R u 6 c
  by_cases few : s.card=0 ∨ t.card=0 ∨ u.card=0
  · have even : 2 ∣ n := by
      by_cases hs : 0<s.card
      · exact (hd hs).dvd
      by_cases ht : 0<t.card
      · exact dvd_trans (by decide : 2 ∣ 4) (he ht).dvd
      exact dvd_trans (by decide : 2 ∣ 6) (hg (by omega)).dvd
    have mix := mixedTwo F d e g s.card t.card u.card
      (fun h => perfectOrder (hd h)) (fun h => perfectOrder (he h))
      (fun h => perfectOrder (hg h)) few (room even)
    exact assign F d e g R s t u st su tu
      (align R s 2 a d hd) (align R t 4 b e he) (align R u 6 c g hg) mix
  · obtain ⟨v,hv⟩ := (he (by omega)).dvd
    obtain ⟨w,hw⟩ := (hg (by omega)).dvd
    have twelve : 12 ∣ n := ⟨v-w,by omega⟩
    have space := room' twelve (by omega)
    obtain ⟨k,hk⟩ := twelve
    have mix := three hk F s.card t.card u.card (by omega)
    exact assign F (lift12 hk 6) (lift12 hk 3) (lift12 hk 2) R s t u st su tu
      (align R s 2 a _ (fun _ => order12_two hk))
      (align R t 4 b _ (fun _ => order12_four hk))
      (align R u 6 c _ (fun _ => order12_six hk)) mix

end ToroidalTradeSmall
end

section
namespace ToroidalTrade
open Finset
variable {K : Type} [AddCommGroup K] [DecidableEq K]

/-- The starts of two successive terms, at a given spacing. -/
def links (A : Finset K) (t : K) := A.filter (fun x => x+t ∈ A)

theorem link_loss (A : Finset K) (t : K) :
    2*(links A t).card ≤ A.card + (links (links A t) t).card := by
  let B := links A t
  have sub : B ⊆ A := filter_subset _ _
  have sub' : links B t ⊆ B := filter_subset _ _
  have bound : (B \ links B t).card ≤ (A \ B).card := by
    apply card_le_card_of_injOn (fun x => x+t) _ (add_left_injective t).injOn
    intro x hx
    obtain ⟨xb,no⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp xb).2,fun h => no (mem_filter.mpr ⟨xb,h⟩)⟩
  rw [card_sdiff_of_subset sub',card_sdiff_of_subset sub] at bound
  change 2*B.card ≤ A.card + (links B t).card
  have := card_le_card sub
  omega

def run (t x : K) (k : ℕ) := (range k).image (fun i : ℕ => x+i • t)

theorem segment (A : Finset K) (t : K) (few : A.card ≤ (links A t).card + 1)
    (k : ℕ) (sz : k ≤ A.card) (small : k ≤ 4) : ∃ x, run t x k ⊆ A := by
  let B := links A t
  let C := links B t
  let D := links C t
  have bc : 2*B.card ≤ A.card+C.card := link_loss A t
  have cd : 2*C.card ≤ B.card+D.card := link_loss B t
  change A.card ≤ B.card+1 at few
  have lengths : ∃ x : K, (1≤k → x∈A) ∧ (2≤k → x∈B) ∧ (3≤k → x∈C) ∧ (4≤k → x∈D) := by
    by_cases d : 4 ≤ k
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
      have c : x∈C := (mem_filter.mp hx).1
      have b : x∈B := (mem_filter.mp c).1
      exact ⟨x,fun _ => (mem_filter.mp b).1,fun _ => b,fun _ => c,fun _ => hx⟩
    by_cases c : 3 ≤ k
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
      have b : x∈B := (mem_filter.mp hx).1
      exact ⟨x,fun _ => (mem_filter.mp b).1,fun _ => b,fun _ => hx,fun h => (d h).elim⟩
    by_cases b : 2 ≤ k
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
      exact ⟨x,fun _ => (mem_filter.mp hx).1,fun _ => hx,fun h => (c h).elim,fun h => (d h).elim⟩
    by_cases a : 1 ≤ k
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
      exact ⟨x,fun _ => hx,fun h => (b h).elim,fun h => (c h).elim,fun h => (d h).elim⟩
    exact ⟨0,fun h => (a h).elim,fun h => (b h).elim,fun h => (c h).elim,fun h => (d h).elim⟩
  obtain ⟨x,one,two,three,four⟩ := lengths
  refine ⟨x,fun y hy => ?_⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have hi' := mem_range.mp hi
  have im : i≤3 := by omega
  interval_cases i
  · simpa using one (by omega)
  · simpa using (show x+t∈A from (mem_filter.mp (two (by omega))).2)
  · have h : x+t∈B := (mem_filter.mp (three (by omega))).2
    simpa only [two_nsmul,add_assoc] using (show x+t+t∈A from (mem_filter.mp h).2)
  · have h : x+t∈C := (mem_filter.mp (four (by omega))).2
    have j : x+t+t∈B := (mem_filter.mp h).2
    rw [show x+3 • t=x+t+t+t by abel]
    exact (mem_filter.mp j).2

theorem run_card (x t : K) (k : ℕ) (small : k ≤ 4)
    (a : t≠0) (b : 2 • t≠0) (c : k=4 → 3 • t≠0) : (run t x k).card=k := by
  have diff (i j : ℕ) (ij : i<j) (jk : j<k) : x+i • t≠x+j • t := by
    intro equal
    have z : (j-i) • t = 0 := by
      rw [sub_nsmul t ij.le,←add_left_cancel equal,add_neg_cancel]
    rcases show j-i=1 ∨ j-i=2 ∨ j-i=3 by omega with one | two | three
    · exact a (by simpa [one] using z)
    · exact b (two ▸ z)
    · exact c (by omega) (three ▸ z)
  unfold run
  rw [card_image_iff.mpr,card_range]
  intro i hi j hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact (diff i j h (mem_range.mp hj) eq).elim
  · exact h
  · exact (diff j i h (mem_range.mp hi) eq.symm).elim

theorem four_cycle (A : Finset K) (t : K) (size : A.card=4)
    (a : t≠0) (b : 2 • t≠0) (c : 3 • t=0)
    (full : A.card ≤ (links A t).card) : False := by
  have eq : links A t = A := eq_of_subset_of_card_le (filter_subset _ _) full
  have step (y : K) (hy : y∈A) : y+t∈A := (mem_filter.mp (show y∈links A t by rwa [eq])).2
  obtain ⟨x,hx⟩ := segment A t (by omega) 3 (by omega) (by decide)
  have count := run_card x t 3 (by decide) a b (by intro h; omega)
  obtain ⟨y,hy,no⟩ := exists_mem_notMem_of_card_lt_card (show (run t x 3).card < A.card by omega)
  have all : insert y (run t x 3)=A := by
    apply eq_of_subset_of_card_le (insert_subset hy hx)
    rw [card_insert_of_notMem no]; omega
  have h := step y hy
  rw [← all,mem_insert] at h
  rcases h with same|inside
  · exact a (add_left_cancel (same.trans (add_zero y).symm))
  obtain ⟨j,hj,eqj⟩ := mem_image.mp inside
  have j2 : j≤2 := Nat.le_of_lt_succ (mem_range.mp hj)
  apply no
  apply mem_image.mpr
  interval_cases j
  · refine ⟨2, mem_range.mpr (by decide), ?_⟩
    simp only [zero_smul,add_zero] at eqj
    rw [eqj, show y+t+2 • t=y+3 • t by abel,c,add_zero]
  · exact ⟨0,mem_range.mpr (by decide),by simpa using eqj⟩
  · exact ⟨1,mem_range.mpr (by decide),by apply add_right_cancel (b:=t); rw [←eqj]; abel⟩

end ToroidalTrade
end

section
namespace ToroidalTrade
open Finset
variable {K : Type} [AddCommGroup K] [DecidableEq K]

def seen (A U : Finset K) (d : K) := A.filter (fun x => x+d∈U)
def score (A U : Finset K) (d : K) := (seen A U d).card+(seen A U (-d)).card

theorem score_le (A U : Finset K) (d : K) : score A U d ≤ 2*A.card := by
  have h (e : K) : (seen A U e).card ≤ A.card := card_filter_le _ _
  unfold score
  exact (Nat.add_le_add (h d) (h (-d))).trans (by omega)

/-- A row can move into the free positions, leaving a new edge between
one of its former positions and a free point it does not use. -/
def Move (A U : Finset K) (d : K) :=
  ∃ x∈A, ∃ a : K, (a=d ∨ a= -d) ∧ x-a∈U ∧
    ∃ v : K, ∀ z∈A, z+v∈U ∧ z+v≠x-a

def High (A U : Finset K) (d : K) :=
  2 ≤ A.card ∧ A.card ≤ 4 ∧ 2*A.card ≤ score A U d + 1

theorem orient (A U : Finset K) (d : K) (h : High A U d) :
    ∃ a : K, (a=d ∨ a= -d) ∧ (∀ x∈A,x+a∈U) ∧
      score A U d = A.card + (seen A U (-a)).card := by
  have cap (e : K) : (seen A U e).card ≤ A.card := card_filter_le _ _
  have hh := h.2.2
  unfold score at *
  have h₁ := cap d
  have h₂ := cap (-d)
  have full (e : K) (eq : (seen A U e).card = A.card) (x : K) (hx : x∈A) : x+e∈U := by
    have all : seen A U e = A := eq_of_subset_of_card_le (filter_subset _ _) eq.ge
    exact (mem_filter.mp (show x∈seen A U e by rwa [all])).2
  by_cases eq : (seen A U d).card = A.card
  · exact ⟨d,.inl rfl,full d eq,by omega⟩
  exact ⟨-d,.inr rfl,full (-d) (by omega),by rw [neg_neg]; omega⟩

theorem blocked (A U : Finset K) (d : K) (h : High A U d) (no : ¬ Move A U d) :
    score A U d ≤ A.card + (links A (2 • d)).card ∧
    ∃ x∈A, ∃ a : K, (a=d ∨ a= -d) ∧ x-a∈U ∧ x-(a+a)∈A := by
  obtain ⟨a,sg,free,sc⟩ := orient A U d h
  have prev (x : K) (hx : x∈seen A U (-a)) : x-(a+a)∈A := by
    obtain ⟨mem,neg⟩ := mem_filter.mp hx
    by_contra bad
    apply no
    refine ⟨x,mem,a,sg,by rwa [sub_eq_add_neg],a,fun y hy => ⟨free y hy,?_⟩⟩
    intro eq
    exact bad (by rw [show x-(a+a)=y by rw [←sub_sub,←eq,add_sub_cancel_right]]; exact hy)
  have cnt : (seen A U (-a)).card ≤ (links A (2 • d)).card := by
    rcases sg with rfl|rfl
    · apply card_le_card_of_injOn (fun x => x-(a+a)) _ (by intro x _ y _ e; exact sub_left_inj.mp e)
      intro x hx
      refine mem_filter.mpr ⟨prev x hx,?_⟩
      rw [two_nsmul,sub_add_cancel]
      exact (mem_filter.mp hx).1
    · apply card_le_card
      intro x hx
      refine mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩
      simpa [two_nsmul,sub_eq_add_neg] using prev x hx
  have h₁ := h.1
  have h₂ := h.2.2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (seen A U (-a)).card by omega)
  exact ⟨by omega,x,(mem_filter.mp hx).1,a,sg,by rw [sub_eq_add_neg]; exact (mem_filter.mp hx).2,prev x hx⟩

theorem exchange (A D U : Finset K) (d : K) (apart : Disjoint A D)
    (hA : High A U d) (hD : High D U d) (size : A.card ≤ D.card)
    (one : 2 • d ≠ 0) (two : 2 • (2 • d) ≠ 0) (three : A.card=4 → 3 • (2 • d)≠0)
    (no : ¬Move D U d) : Move A U d := by
  by_contra stop
  obtain ⟨count,x,hx,a,sg,free,prev⟩ := blocked A U d hA stop
  have next := (blocked D U d hD no).1
  have a₁ := hA.2.2
  have a₂ := hD.2.2
  obtain ⟨u,hu⟩ := segment A (2 • d) (by omega) A.card le_rfl hA.2.1
  obtain ⟨v,hv⟩ := segment D (2 • d) (by omega) A.card size hA.2.1
  have eq := eq_of_subset_of_card_le hu (run_card u _ _ hA.2.1 one two three).ge
  obtain ⟨b,sb,go,_⟩ := orient D U d hD
  apply stop
  refine ⟨x,hx,a,sg,free,v-u+b,fun z hz => ?_⟩
  have member : z+(v-u)∈D := by
    rw [←eq] at hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    apply hv
    exact mem_image.mpr ⟨i,hi,by abel⟩
  rw [←add_assoc]
  refine ⟨go _ member, fun e => ?_⟩
  have either : b=a ∨ b= -a := by
    rcases sg with rfl|rfl <;> simpa [or_comm] using sb
  have e' : z+(v-u) = x-a-b := (eq_sub_iff_add_eq.mpr e)
  rw [e'] at member
  rcases either with rfl|rfl
  · rw [←sub_sub] at prev
    exact disjoint_left.mp apart prev member
  · rw [sub_neg_eq_add,sub_add_cancel] at member
    exact disjoint_left.mp apart hx member

end ToroidalTrade
end

section
namespace ToroidalTrade
open Finset
open scoped Classical
variable {K : Type} [AddCommGroup K] [DecidableEq K] [Fintype K]
variable {I : Type} [DecidableEq I]

def cost (a : ℕ) : ℕ := if a ≤ 4 then 2*a-1 else 2*a

theorem see_enough (A : I → Finset K) (s : Finset I) (U : Finset K) (d : K)
    (cover : ∀ x∈U,x-d ∈ s.biUnion A) :
    U.card ≤ ∑ i∈s, (seen (A i) U d).card := by
  apply le_trans _ (card_biUnion_le (s:=s) (t:=fun i => seen (A i) U d))
  apply card_le_card_of_injOn (fun x => x-d) _ (by intro x _ y _ e; exact sub_left_inj.mp e)
  intro x hx
  obtain ⟨i,hi,mem⟩ := mem_biUnion.mp (cover x hx)
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem,by rwa [sub_add_cancel]⟩⟩

theorem surplus (A : I → Finset K) (s : Finset I) (d : K)
    (space : (∑ i∈s, cost (A i).card)+2 ≤ Fintype.card K)
    (jam : ∀ x∈(s.biUnion A)ᶜ,x+d∉(s.biUnion A)ᶜ) :
    2*(∑ i∈s,cost (A i).card)+4 ≤
      ∑ i∈s, (score (A i) (s.biUnion A)ᶜ d + 2*(A i).card) := by
  let U := (s.biUnion A)ᶜ
  have a := see_enough A s U d (by
    intro x hx
    by_contra no
    exact jam (x-d) (mem_compl.mpr no) (by rwa [sub_add_cancel]))
  have b := see_enough A s U (-d) (by
    intro x hx
    rw [sub_neg_eq_add]
    by_contra no
    exact jam x hx (mem_compl.mpr no))
  have u : U.card = Fintype.card K - (s.biUnion A).card := card_compl _
  have occ : (s.biUnion A).card ≤ ∑ i∈s, (A i).card := card_biUnion_le
  change _ ≤ ∑ i∈s, (score (A i) U d + 2*(A i).card)
  simp only [score,sum_add_distrib,←mul_sum]
  omega

theorem high_rows (A : I → Finset K) (s : Finset I) (d : K)
    (big : ∀ i∈s, 2 ≤ (A i).card)
    (space : (∑ i∈s, cost (A i).card)+2 ≤ Fintype.card K)
    (jam : ∀ x∈(s.biUnion A)ᶜ,x+d∉(s.biUnion A)ᶜ)
    (one : 2 • d ≠ 0) (two : 2 • (2 • d) ≠ 0)
    (ord : 3 • (2 • d) = 0 → 3 • d ≠ 0 → (s.filter (fun i => (A i).card=4)).card ≤ 3)
    (stop : ∀ i∈s, ¬Move (A i) (s.biUnion A)ᶜ d) :
    ∃ i∈s, High (A i) (s.biUnion A)ᶜ d ∧ ((A i).card=4 → 3 • (2 • d) ≠ 0) ∧
      ∃ j∈s, i≠j ∧ High (A j) (s.biUnion A)ᶜ d ∧ (A i).card≤(A j).card := by
  classical
  let U := (s.biUnion A)ᶜ
  let r := s.filter fun i => High (A i) U d
  have mass := surplus A s d space jam
  have extra (f : I → ℕ) (rule : ∀ i∈s, High (A i) U d →
      score (A i) U d + 2*(A i).card ≤ 2*cost (A i).card + f i) :
      4 ≤ ∑ i∈s,f i := by
    have bound : (∑ i∈s, (score (A i) U d + 2*(A i).card)) ≤
        ∑ i∈s,(2*cost (A i).card + f i) := by
      apply sum_le_sum
      intro i hi
      by_cases h : High (A i) U d
      · exact rule i hi h
      have low := big i hi
      have cap := score_le (A i) U d
      unfold High at h
      unfold cost
      split <;> omega
    have agg := mass.trans bound
    rw [sum_add_distrib,←mul_sum] at agg
    omega
  have many : 2 ≤ r.card := by
    have h := extra (fun i => 2 * (if High (A i) U d then 1 else 0)) (by
      intro i _ h
      rw [if_pos h]
      have cap := score_le (A i) U d
      unfold cost
      split <;> omega)
    simp only [←mul_sum,sum_boole,Nat.cast_id] at h
    unfold r
    omega
  obtain ⟨i,hi,mn⟩ := exists_min_image r (fun i => (A i).card) (card_pos.mp (by omega))
  obtain ⟨si,high⟩ := mem_filter.mp hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (r.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  obtain ⟨sj,good⟩ := mem_filter.mp mem
  refine ⟨i,si,high,?_,j,sj,ne.symm,good,mn j mem⟩
  intro size short
  have nz : 3 • d ≠ 0 := by
    intro z
    obtain ⟨a,sg,free,_⟩ := orient (A i) U d high
    have cap := (blocked (A i) U d high (stop i si)).1
    have sc := high.2.2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (links (A i) (2 • d)).card by omega)
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    have free' (y : K) (hy : y∈A i) : y+a∉A i :=
      fun h => mem_compl.mp (free y hy) (mem_biUnion.mpr ⟨i,si,h⟩)
    rcases sg with rfl|rfl
    · apply free' _ hb
      rwa [add_assoc,←succ_nsmul,z,add_zero]
    · apply free' _ ha
      rw [show x+ -d=x+2 • d by rw [show -d=2 • d from (neg_eq_iff_add_eq_zero.mpr
        (by rw [add_comm,←succ_nsmul];exact z))]]
      exact hb
  have low := ord short nz
  have h := extra (fun i => if (A i).card=4 then 1 else 0) (by
    intro j hj h
    have h4 : (A j).card=4 := by
      have l := mn j (mem_filter.mpr ⟨hj,h⟩)
      have m := h.2.1
      omega
    have count := (blocked (A j) U d h (stop j hj)).1
    have strict : ¬(A j).card ≤ (links (A j) (2 • d)).card :=
      four_cycle (A j) _ h4 one two short
    rw [h4]
    change score (A j) U d + 2*4 ≤ 2*7+1
    omega)
  simp only [sum_boole,Nat.cast_id] at h
  omega

theorem unlock (A : I → Finset K) (s : Finset I) (d : K)
    (big : ∀ i∈s, 2 ≤ (A i).card)
    (space : (∑ i∈s, cost (A i).card)+2 ≤ Fintype.card K)
    (apart : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (A i) (A j))
    (jam : ∀ x∈(s.biUnion A)ᶜ,x+d∉(s.biUnion A)ᶜ)
    (one : 2 • d ≠ 0) (two : 2 • (2 • d) ≠ 0)
    (ord : 3 • (2 • d) = 0 → 3 • d ≠ 0 → (s.filter (fun i => (A i).card=4)).card ≤ 3) :
    ∃ i∈s, Move (A i) (s.biUnion A)ᶜ d := by
  by_contra h
  have stop : ∀ i∈s, ¬Move (A i) (s.biUnion A)ᶜ d := fun i hi u => h ⟨i,hi,u⟩
  obtain ⟨i,si,high,valid,j,sj,ne,good,le⟩ := high_rows A s d big space jam one two ord stop
  exact stop i si (exchange _ _ _ d (apart i si j sj ne) high good le one two valid (stop j sj))

end ToroidalTrade
end

section
namespace ToroidalTrade
open Finset
variable {n : ℕ} [NeZero n]
variable (A : (Fin n) → Finset (Fin n))

def onRow (h : (Fin n) → (Fin n)) (i : (Fin n)) := (A i).image (fun x => x + h i)
def sep (s : Finset (Fin n)) (h : (Fin n) → (Fin n)) :=
  ∀ i∈s,∀ j∈s,i≠j → ∀ x∈A i,∀ y∈A j,x+h i≠y+h j
def fits (s : Finset (Fin n)) := ∃ h, sep A s h

theorem count_on (h : (Fin n) → (Fin n)) (i : (Fin n)) : (onRow A h i).card=(A i).card :=
  card_image_iff.mpr (add_left_injective _).injOn

theorem append (s t : Finset (Fin n)) (h k : (Fin n) → (Fin n))
    (before : sep A s h) (after : sep A t k) (off : Disjoint t s)
    (away : ∀ i∈t,∀ x∈A i,x+k i ∉ s.biUnion (onRow A h)) : fits A (s∪t) := by
  let g (i : (Fin n)) := if i∈s then h i else k i
  have old (i : (Fin n)) (hi : i∈s) : g i=h i := if_pos hi
  have rest (i : (Fin n)) (hi : i∈t) : g i=k i := if_neg (disjoint_left.mp off hi)
  have cross (i : (Fin n)) (hi : i∈t) (j : (Fin n)) (hj : j∈s) (x : (Fin n)) (hx : x∈A i)
      (y : (Fin n)) (hy : y∈A j) : x+k i≠y+h j := by
    intro e
    exact away i hi x hx (mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨y,hy,e.symm⟩⟩)
  refine ⟨g,?_⟩
  intro i hi j hj ne x hx y hy
  rcases mem_union.mp hi with si|ti <;> rcases mem_union.mp hj with sj|tj
  · rw [old i si,old j sj]; exact before i si j sj ne x hx y hy
  · rw [old i si,rest j tj]; exact (cross j tj i si y hy x hx).symm
  · rw [rest i ti,old j sj]; exact cross i ti j sj x hx y hy
  · rw [rest i ti,rest j tj]; exact after i ti j tj ne x hx y hy

theorem make_gap (s : Finset (Fin n)) (d : (Fin n)) (packed : fits A s)
    (big : ∀ i∈s, 2 ≤ (A i).card)
    (space : (∑ i∈s, cost (A i).card)+2 ≤ n)
    (one : 2 • d ≠ 0) (two : 2 • (2 • d) ≠ 0)
    (ord : 3 • (2 • d) = 0 → 3 • d ≠ 0 → (s.filter (fun i => (A i).card=4)).card ≤ 3) :
    ∃ h, sep A s h ∧ ∃ x : (Fin n), x∉s.biUnion (onRow A h) ∧ x+d∉s.biUnion (onRow A h) := by
  obtain ⟨h,good⟩ := packed
  let B := onRow A h
  let U := (s.biUnion B)ᶜ
  have count (i : (Fin n)) : (B i).card = (A i).card := count_on A h i
  have apart : ∀ i∈s,∀ j∈s, i≠j → Disjoint (B i) (B j) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro z hi' hj'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    obtain ⟨y,hy,eq⟩ := mem_image.mp hj'
    exact good i hi j hj ne x hx y hy eq.symm
  by_cases direct : ∃ x∈U, x+d∈U
  · obtain ⟨x,hx,hy⟩ := direct
    exact ⟨h,good,x,mem_compl.mp hx,mem_compl.mp hy⟩
  obtain ⟨i,hi,x,hx,a,sg,free,v,can⟩ :=
    unlock B s d (by simpa only [count] using big)
      (by simpa only [count,Fintype.card_fin] using space) apart
      (fun y hy z => direct ⟨y,hy,z⟩) one two (by simpa only [count] using ord)
  let g := Function.update h i (h i+v)
  have move (z : (Fin n)) (hz : z∈A i) : z+g i∈U ∧ z+g i≠x-a := by
    change z+Function.update h i (h i+v) i∈U ∧ _
    simp only [g,Function.update_self,←add_assoc]
    exact can (z+h i) (mem_image.mpr ⟨z,hz,rfl⟩)
  have same (j : (Fin n)) (ne : j≠i) (z : (Fin n)) (hz : z∈A j) : z+g j∈B j := by
    rw [show g j=h j by exact Function.update_of_ne ne _ _]
    exact mem_image.mpr ⟨z,hz,rfl⟩
  have cross (z : (Fin n)) (hz : z∈A i) (j : (Fin n)) (hj : j∈s) (ne : j≠i) (w : (Fin n)) (hw : w∈A j) :
      z+g i ≠ w+g j := by
    intro eq
    exact mem_compl.mp (move z hz).1 (mem_biUnion.mpr ⟨j,hj,eq.symm ▸ same j ne w hw⟩)
  have packed' : sep A s g := by
    intro j hj k hk ne z hz w hw
    by_cases ji : j=i
    · subst j; exact cross z hz k hk ne.symm w hw
    by_cases ki : k=i
    · subst k; exact (cross w hw j hj ji z hz).symm
    exact fun e => disjoint_left.mp (apart j hj k hk ne) (same j ji z hz)
      (e.symm ▸ same k ki w hw)
  have gap1 : x∉s.biUnion (onRow A g) := by
    intro h
    obtain ⟨j,hj,z₀⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,e⟩ := mem_image.mp z₀
    by_cases ji : j=i
    · subst j
      exact mem_compl.mp (move z hz).1 (mem_biUnion.mpr ⟨i,hi,e.symm ▸ hx⟩)
    exact disjoint_left.mp (apart i hi j hj (Ne.symm ji)) hx (e ▸ same j ji z hz)
  have gap2 : x-a∉s.biUnion (onRow A g) := by
    intro h
    obtain ⟨j,hj,z₀⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,e⟩ := mem_image.mp z₀
    by_cases ji : j=i
    · subst j; exact (move z hz).2 e
    exact mem_compl.mp free (mem_biUnion.mpr ⟨j,hj,e ▸ same j ji z hz⟩)
  refine ⟨g,packed',?_⟩
  rcases sg with rfl|rfl
  · exact ⟨x-a,gap2,by rwa [sub_add_cancel]⟩
  · exact ⟨x,gap1,by rwa [sub_neg_eq_add] at gap2⟩

theorem add_pair (s : Finset (Fin n)) (i : (Fin n)) (fresh : i∉s) (packed : fits A s)
    (big : ∀ j∈s, 2 ≤ (A j).card)
    (space : (∑ j∈s, cost (A j).card)+2 ≤ n)
    (b d : (Fin n)) (row : A i={b,b+d}) (one : 2 • d ≠ 0) (two : 2 • (2 • d) ≠ 0)
    (ord : 3 • (2 • d) = 0 → 3 • d ≠ 0 → (s.filter (fun j => (A j).card=4)).card ≤ 3) :
    fits A (insert i s) := by
  obtain ⟨h,pack,x,hx,hy⟩ := make_gap A s d packed big space one two ord
  rw [show insert i s = s ∪ {i} by ext; simp]
  apply append A _ _ h (fun _ => x-b) pack
  · intro j hj l hl ne
    exact (ne ((mem_singleton.mp hj).trans (mem_singleton.mp hl).symm)).elim
  · exact disjoint_singleton_left.mpr fresh
  intro j hj z hz
  rw [mem_singleton.mp hj,row,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · rwa [show z+(x-z)=x by abel]
  · rwa [show b+d+(x-b)=x+d by abel]

end ToroidalTrade
end

section
namespace ToroidalTrade
open Finset ToroidalTradeSmall ToroidalTradeShift
variable {n : ℕ} [NeZero n] (A : Fin n → Finset (Fin n))

/-- Add the remaining pairs in any order after reserving the small orders. -/
theorem complete (s u : Finset (Fin n)) (base : fits A u) (sub : u ⊆ s)
    (big : ∀ i∈s, 2 ≤ (A i).card) (budget : (∑ i∈s, cost (A i).card) ≤ n+1)
    (rest : ∀ i∈s,i∉u → (A i).card=2 ∧ ∃ b d, A i={b,b+d} ∧
      2 • d≠0 ∧ 2 • (2 • d)≠0 ∧
      (3 • (2 • d)=0 → 3 • d≠0 → (s.filter (fun j => (A j).card=4)).card ≤ 3)) :
    fits A s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases back : s ⊆ u
    · rwa [Subset.antisymm back sub]
    obtain ⟨i,hi,off⟩ := not_subset.mp back
    obtain ⟨count,b,d,row,one,two,ord⟩ := rest i hi off
    have sub' : u ⊆ s.erase i := fun j hj => mem_erase.mpr ⟨fun eq => off (eq ▸ hj),sub hj⟩
    have big' : ∀ j∈s.erase i, 2 ≤ (A j).card := fun j h => big j (mem_of_mem_erase h)
    have q : ((s.erase i).filter (fun j => (A j).card=4)).card ≤
        (s.filter (fun j => (A j).card=4)).card :=
      card_le_card (filter_subset_filter _ (erase_subset i s))
    have left := sum_erase_add (s:=s) (fun j => cost (A j).card) hi
    rw [count,show cost 2=3 by rfl] at left
    have prev : fits A (s.erase i) := by
      apply ih _ (erase_ssubset hi) sub' big' (by omega)
      intro j hj hu
      obtain ⟨m,y,z,e,a₁,a₂,a₃⟩ := rest j (mem_of_mem_erase hj) hu
      exact ⟨m,y,z,e,a₁,a₂,fun l k => q.trans (a₃ l k)⟩
    have add := add_pair A _ i (notMem_erase _ _) prev big' (by omega) b d row one two
      (fun l k => q.trans (ord l k))
    rwa [insert_erase hi] at add

theorem bounds (s : Finset (Fin n)) (big : ∀ i∈s,2 ≤ (A i).card) :
    let P := s.filter (fun i => (A i).card=2)
    let T := s.filter (fun i => (A i).card=3)
    let Q := s.filter (fun i => (A i).card=4)
    let L := s.filter (fun i => 3≤(A i).card)
    let f := ∑ i∈L,(A i).card
    3*T.card+4*Q.card ≤ f ∧ 3*P.card+2*f=(∑ i∈s,cost (A i).card)+T.card+Q.card := by
  dsimp only
  simp only [sum_filter,card_filter,Finset.mul_sum,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro i _
    split_ifs <;> omega
  · apply sum_congr rfl
    intro i hi
    have low := big i hi
    unfold cost
    split_ifs <;> omega

theorem horizontal (s : Finset (Fin n)) (large : 97≤n)
    (big : ∀ i∈s,2 ≤ (A i).card)
    (budget : (∑ i∈s, cost (A i).card) ≤ n+1)
    (limit : 3*(∑ i∈s.filter (fun i => 3≤(A i).card),(A i).card) ≤ n+8)
    (packed : fits A (s.filter (fun i => 3≤(A i).card))) :
    fits A s := by
  classical
  let P := s.filter (fun i => (A i).card=2)
  let T := s.filter (fun i => (A i).card=3)
  let Q := s.filter (fun i => (A i).card=4)
  let L := s.filter (fun i => 3≤(A i).card)
  let f := ∑ i∈L,(A i).card
  obtain ⟨mass,tot⟩ := bounds A s big
  have gaps := space n f T.card Q.card P.card large mass limit
    (show 3*P.card+2*f ≤ n+1+T.card+Q.card from tot.le.trans (Nat.add_le_add (Nat.add_le_add budget le_rfl) le_rfl))
  obtain ⟨h,pack⟩ := packed
  let F := L.biUnion (onRow A h)
  have fbound : F.card ≤ f := by
    apply le_trans card_biUnion_le
    exact le_of_eq (sum_congr rfl (fun i _ => count_on A h i))
  have exists_pair (i : Fin n) : ∃ b d, i∈P → A i={b,b+d} ∧ d≠0 := by
    by_cases hi : i∈P
    · obtain ⟨a,c,ne,row⟩ := card_eq_two.mp (mem_filter.mp hi).2
      exact ⟨a,c-a,fun _ => ⟨by rwa [add_sub_cancel],fun e => ne (sub_eq_zero.mp e).symm⟩⟩
    exact ⟨0,0,fun u => (hi u).elim⟩
  choose b d pair using exists_pair
  let X := P.filter (fun i => 2 • d i=0)
  let Y := P.filter (fun i => 4 • d i=0 ∧ 2 • d i≠0)
  let Z := P.filter (fun i => 6 • d i=0 ∧ 2 • d i≠0 ∧ 3 • d i≠0 ∧ 4≤Q.card)
  let W := X ∪ Y ∪ Z
  have xy : Disjoint X Y := by
    apply disjoint_left.mpr
    intro i x y
    exact (mem_filter.mp y).2.2 (mem_filter.mp x).2
  have xz : Disjoint X Z := by
    apply disjoint_left.mpr
    intro i x z
    exact (mem_filter.mp z).2.2.1 (mem_filter.mp x).2
  have yz : Disjoint Y Z := by
    apply disjoint_left.mpr
    intro i y z
    obtain ⟨zero,nz,_⟩ := (mem_filter.mp z).2
    apply nz
    have sum : 4 • d i+2 • d i=0 := (add_nsmul (d i) 4 2).symm.trans zero
    rwa [(mem_filter.mp y).2.1,zero_add] at sum
  have sub : W ⊆ P := union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..)
  have small : X.card+Y.card+Z.card ≤ P.card := by
    have bound := card_le_card sub
    unfold W at bound
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨xz,yz⟩),card_union_of_disjoint xy] at bound
    exact bound
  have len : ∀ i∈Z, 4≤Q.card := fun _ hz => (mem_filter.mp hz).2.2.2.2
  obtain ⟨k,away,init⟩ := initial F A X Y Z xy xz yz
    (fun i hi => ⟨b i,d i,(pair i (mem_filter.mp hi).1).1,
      .inl ⟨rfl,(mem_filter.mp hi).2,(pair i (mem_filter.mp hi).1).2⟩⟩)
    (fun i hi => ⟨b i,d i,(pair i (mem_filter.mp hi).1).1,
      .inr (.inl ⟨rfl,(mem_filter.mp hi).2⟩)⟩)
    (fun i hi => ⟨b i,d i,(pair i (mem_filter.mp hi).1).1,
      .inr (.inr ⟨rfl,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2.1,(mem_filter.mp hi).2.2.2.1⟩)⟩)
    (fun even => by have := (gaps even).1; omega)
    (by
      intro twelve nonempty
      obtain ⟨i,hi⟩ := card_pos.mp nonempty
      have := (gaps (dvd_trans (by decide : 2 ∣ 12) twelve)).2 twelve (len i hi)
      omega)
  have dis : Disjoint W L := by
    apply disjoint_left.mpr
    intro i hi hj
    have a := (mem_filter.mp (sub hi)).2
    have b := (mem_filter.mp hj).2
    omega
  have start := append A L W h k pack init dis away
  apply complete A s (L∪W) start
    (union_subset (filter_subset ..) (sub.trans (filter_subset ..))) big budget
  intro i hi off
  have no : i∉L := fun u => off (mem_union_left W u)
  have sz : (A i).card=2 := by
    have h := big i hi
    by_contra h'
    exact no (mem_filter.mpr ⟨hi,by omega⟩)
  have hi' : i∈P := mem_filter.mpr ⟨hi,sz⟩
  have outside : i∉W := fun u => off (mem_union_right L u)
  have two : 2 • d i≠0 := fun e =>
    outside (mem_union_left Z (mem_union_left Y (mem_filter.mpr ⟨hi',e⟩)))
  have four : 4 • d i≠0 := fun e =>
    outside (mem_union_left Z (mem_union_right X (mem_filter.mpr ⟨hi',e,two⟩)))
  refine ⟨sz,b i,d i,(pair i hi').1,two,by rw [←mul_smul];exact four,?_⟩
  intro six three
  rw [←mul_smul] at six
  change Q.card≤3
  by_contra largeQ
  exact outside (mem_union_right (X∪Y) (mem_filter.mpr ⟨hi',six,two,three,by omega⟩))

end ToroidalTrade
end

section
namespace ToroidalVFive
open Finset
variable {n : ℕ} [NeZero n]

def w (s : ℕ) := if s ≤ 1 then 0 else if s ≤ 4 then 2*s-1 else 2*s
def E (l : Fin n → ℕ) := ∑ y, (l y-1)
def W (l : Fin n → ℕ) := ∑ y, w (l y)
def Cap (l : Fin n → ℕ) (a : ℕ) := ∀ y, l y ≤ a
def load (A : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Fin n → Fin n)
    (y : Fin n) := (s.filter fun i => y-v i ∈ A i).card
theorem load_sum (A : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Fin n → Fin n) :
    (∑ y, load A s v y) = ∑ i ∈ s, (A i).card := by
  classical
  simp only [load,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ y : Fin n, (fun z => if z∈A i then 1 else 0) ((Equiv.subRight (v i)) y)) = _
  rw [(Equiv.subRight (v i)).sum_comp (fun z => if z∈A i then (1:ℕ) else 0)]
  simp
end ToroidalVFive
end

section
namespace ToroidalFourDense
open Finset ToroidalVFive
variable {n : ℕ} [NeZero n]

def number (l : Fin n → ℕ) (j : ℕ) := (univ.filter fun y => l y = j).card

def rows (A : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Fin n → Fin n) (y : Fin n) :=
  s.filter fun i => y-v i ∈ A i

theorem rows_sum (A : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Fin n → Fin n) :
    (∑ y, (rows A s v y).card) = ∑ j∈s, (A j).card := load_sum A s v

omit [NeZero n] in
theorem weight {l : Fin n → ℕ} (c : Cap l 4) :
    W l = 3*number l 2 + 5*number l 3 + 7*number l 4 := by
  simp only [W,number,card_filter,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have hy := c y
  generalize l y = r at hy ⊢
  interval_cases r <;> decide

omit [NeZero n] in
theorem first_counts {l : Fin n → ℕ} (c : Cap l 3) :
    E l = number l 2 + 2*number l 3 ∧
    (∑ y, l y) = number l 1 + 2*number l 2 + 3*number l 3 := by
  constructor
  all_goals
    simp only [E,number,card_filter,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    have hy := c y
    generalize l y = r at hy ⊢
    interval_cases r <;> decide

def meets (l d : Fin n → ℕ) (j : ℕ) := ∑ y, if l y = j then d y else 0

omit [NeZero n] in
theorem fourth_counts {l l' d : Fin n → ℕ} (c : Cap l 3)
    (hit : ∀ y, d y = 0 ∨ d y = 1) (eq : ∀ y, l' y = l y + d y) :
    number l' 2 + meets l d 2 = number l 2 + meets l d 1 ∧
    number l' 3 + meets l d 3 = number l 3 + meets l d 2 ∧
    number l' 4 = meets l d 3 ∧ meets l d 3 ≤ number l 3 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [meets,number,card_filter,← sum_add_distrib]
    first | apply sum_congr rfl | apply sum_le_sum
    intro y _
    have hy := c y
    try rw [eq y]
    rcases hit y with h|h <;> rw [h] <;> split_ifs <;> omega

def rate (b c e : ℚ) (j : ℕ) : ℚ :=
  (if j = 1 then b else 0) + (if j = 2 then c else 0) + (if j = 3 then e else 0)

omit [NeZero n] in
private theorem sumHits (b c e : ℚ) (l d : Fin n → ℕ) :
    (∑ y, rate b c e (l y) * (d y : ℚ)) =
      b * meets l d 1 + c * meets l d 2 + e * meets l d 3 := by
  simp only [rate,meets,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split_ifs <;> ring

/-- Select a translate of one column using rational prices. -/
theorem averaged (A : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Fin n → Fin n)
    (i : Fin n) (fresh : i ∉ s) (b c e : ℚ) :
    ∃ w d, (∀ y, d y = 0 ∨ d y = 1) ∧
      (∀ y, load A (insert i s) w y = load A s v y + d y) ∧
      let l := load A s v
      (n : ℚ) * (b * meets l d 1 + c * meets l d 2 + e * meets l d 3) ≤
        (b * number l 1 + c * number l 2 + e * number l 3) * (A i).card := by
  classical
  let l := load A s v
  let F (y : Fin n) := rate b c e (l y)
  let d (z y : Fin n) : ℕ := if y-z∈A i then 1 else 0
  let charge (z : Fin n) := ∑ y, F y * (d z y : ℚ)
  have visit (y : Fin n) : (∑ z, (d z y : ℚ)) = ((A i).card : ℚ) := by
    rw [← Nat.cast_sum]
    congr 1
    exact ((Equiv.subLeft y).sum_comp (fun u => if u∈A i then (1:ℕ) else 0)).trans (by simp)
  have total : (∑ z, charge z) = (∑ y, F y) * (A i).card := by
    dsimp only [charge]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,visit]
    exact (Finset.sum_mul ..).symm
  obtain ⟨z,_,best⟩ := univ.exists_min_image charge (univ_nonempty (α:=Fin n))
  let w := Function.update v i z
  refine ⟨w,d z,?_,?_,?_⟩
  · intro y
    by_cases h : y-z∈A i <;> simp [d,h]
  · intro y
    have old : s.filter (fun j => y-w j∈A j) = s.filter (fun j => y-v j∈A j) := by
      apply filter_congr
      intro j hj
      have ne : j≠i := fun h => fresh (h ▸ hj)
      simp [w,Function.update_of_ne ne]
    have off : i ∉ s.filter (fun j => y-v j∈A j) := fun h => fresh (mem_filter.mp h).1
    unfold load
    rw [filter_insert,old]
    by_cases h : y-z∈A i <;> simp [d,w,h,off,Nat.add_comm]
  · have sumF : (∑ y, F y) = b * number l 1 + c * number l 2 + e * number l 3 := by
      simpa only [F,meets,number,card_filter,Nat.cast_one,mul_one] using sumHits b c e l (fun _ => 1)
    change (n : ℚ) * (b * meets l (d z) 1 + c * meets l (d z) 2 + e * meets l (d z) 3) ≤ _
    rw [← sumHits]
    calc
      _ = ∑ _ : Fin n, charge z := by simp [charge,F]
      _ ≤ ∑ x, charge x := sum_le_sum fun x hx => best x hx
      _ = _ := by rw [total, sumF]

end ToroidalFourDense
end

section
namespace ToroidalFourDense

private def budget (r d E t : ℚ) := (3*(r+d)-1)/2 - 3*E + t
private def chargeB (r E t a c : ℚ) := 3*(r-2*E+t) + a*(E-2*t) + c*t
private def chargeC (E t b g : ℚ) := b*(E-2*t) + g*t
private def bill (r d E t a b c g k : ℚ) :=
  d * (chargeB r E t a c / budget r d E t + (chargeC E t b g / (3/25-t) + k*t))

/-- Clearing the two positive denominators in 1 minus the total price. -/
private def gap (r d E t a b c g k : ℚ) :=
  budget r d E t * (3/25-t) -
    d * (chargeB r E t a c * (3/25-t) + chargeC E t b g * budget r d E t +
      k*t * budget r d E t * (3/25-t))

private def lowerLine (r : ℚ) := 17/216 + (161/432)*(r-1/2)
private def upperLine (r : ℚ) := 19/64 - (1-r)/2

/-- The first pair and second triple of coefficients select the terms
realizing the two maxima in the price rule. -/
private def Mode (t a b c g k : ℚ) : Prop :=
  ((a=0 ∧ b=1) ∨ (a=2 ∧ b=0)) ∧
  ((c=2 ∧ g=0 ∧ k=0) ∨ (c=0 ∧ g=1/4 ∧ k=0) ∨ (c=0 ∧ g=0 ∧ k=13 ∧ 1/13<t))

-- BEGIN BERNSTEIN
set_option maxHeartbeats 2000000 in
private theorem lower00 (r t z s : ℚ)
    (rz : r = 1/2+z/4) (ts : t = s/16)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 < gap r (r/3) (lowerLine r) t 0 1 2 (0) 0 := by
  have zc := sub_nonneg.mpr z1
  have sc := sub_nonneg.mpr s1
  rw [ts,rz]
  calc
    (0 : ℚ) < (1 +
      (4568319*(1-s)^2 + 9220734*s*(1-s) + 5041215*s^2)*(1-z)^3 +
      (15878973*(1-s)^2 + 29859594*s*(1-s) + 16507821*s^2)*z*(1-z)^2 +
      (12780609*(1-s)^2 + 23188026*s*(1-s) + 14295417*s^2)*z^2*(1-z) +
      (447605*(1-s)^2 + 504466*s*(1-s) + 1806461*s^2)*z^3) / 597196800 := by positivity
    _ = _ := by unfold gap budget chargeB chargeC lowerLine; ring

set_option maxHeartbeats 2000000 in
private theorem lower01 (r t z s : ℚ)
    (rz : r = 1/2+z/4) (ts : t = s/16)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 < gap r (r/3) (lowerLine r) t 0 1 0 (1/4) 0 := by
  have zc := sub_nonneg.mpr z1
  have sc := sub_nonneg.mpr s1
  rw [ts,rz]
  calc
    (0 : ℚ) < (1 +
      (9136639*(1-s)^2 + 20606654*s*(1-s) + 10498015*s^2)*(1-z)^3 +
      (31757949*(1-s)^2 + 66611538*s*(1-s) + 33784389*s^2)*z*(1-z)^2 +
      (25561221*(1-s)^2 + 53322294*s*(1-s) + 28538673*s^2)*z^2*(1-z) +
      (895211*(1-s)^2 + 3228010*s*(1-s) + 3207599*s^2)*z^3) / 1194393600 := by positivity
    _ = _ := by unfold gap budget chargeB chargeC lowerLine; ring

set_option maxHeartbeats 2000000 in
private theorem lower10 (r t z s : ℚ)
    (rz : r = 1/2+z/4) (ts : t = s/16)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 < gap r (r/3) (lowerLine r) t 2 0 2 (0) 0 := by
  have zc := sub_nonneg.mpr z1
  have sc := sub_nonneg.mpr s1
  rw [ts,rz]
  calc
    (0 : ℚ) < (1 +
      (132095*(1-s)^2 + 299070*s*(1-s) + 112975*s^2)*(1-z)^2 +
      (381310*(1-s)^2 + 761012*s*(1-s) + 277102*s^2)*z*(1-z) +
      (186623*(1-s)^2 + 369358*s*(1-s) + 134135*s^2)*z^2) / 16588800 := by positivity
    _ = _ := by unfold gap budget chargeB chargeC lowerLine; ring

set_option maxHeartbeats 2000000 in
private theorem lower11 (r t z s : ℚ)
    (rz : r = 1/2+z/4) (ts : t = s/16)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 < gap r (r/3) (lowerLine r) t 2 0 0 (1/4) 0 := by
  have zc := sub_nonneg.mpr z1
  have sc := sub_nonneg.mpr s1
  rw [ts,rz]
  calc
    (0 : ℚ) < (1 +
      (1056767*(1-s)^2 + 2633150*s*(1-s) + 949983*s^2)*(1-z)^2 +
      (3050494*(1-s)^2 + 6613364*s*(1-s) + 2256070*s^2)*z*(1-z) +
      (1492991*(1-s)^2 + 3201442*s*(1-s) + 1028051*s^2)*z^2) / 132710400 := by positivity
    _ = _ := by unfold gap budget chargeB chargeC lowerLine; ring

set_option maxHeartbeats 2000000 in
private theorem upper00 (r t z s : ℚ)
    (rz : r = 1-z/4) (ts : t = s*((4-7*(1-r))/36))
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 < gap r (1-r) (upperLine r) t 0 1 2 (0) 0 := by
  have zc := sub_nonneg.mpr z1
  have sc := sub_nonneg.mpr s1
  rw [ts,rz]
  calc
    (0 : ℚ) < (1 +
      (870911*(1-s)^2 + 1820158*s*(1-s) + 130047*s^2)*(1-z)^3 +
      (2633955*(1-s)^2 + 3700326*s*(1-s) + 759171*s^2)*z*(1-z)^2 +
      (1035177*(1-s)^2 + 1086618*s*(1-s) + 483441*s^2)*z^2*(1-z) +
      (49733*(1-s)^2 + 56050*s*(1-s) + 200717*s^2)*z^3) / 66355200 := by positivity
    _ = _ := by unfold gap budget chargeB chargeC upperLine; ring

set_option maxHeartbeats 2000000 in
private theorem upper01 (r t z s : ℚ)
    (rz : r = 1-z/4) (ts : t = s*((4-7*(1-r))/36))
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 < gap r (1-r) (upperLine r) t 0 1 0 (1/4) 0 := by
  have zc := sub_nonneg.mpr z1
  have sc := sub_nonneg.mpr s1
  rw [ts,rz]
  calc
    (0 : ℚ) < (1 +
      (1741823*(1-s)^2 + 3640318*s*(1-s) + 260095*s^2)*(1-z)^3 +
      (5267913*(1-s)^2 + 8184594*s*(1-s) + 1380681*s^2)*z*(1-z)^2 +
      (2070357*(1-s)^2 + 3052542*s*(1-s) + 809385*s^2)*z^2*(1-z) +
      (99467*(1-s)^2 + 358666*s*(1-s) + 356399*s^2)*z^3) / 132710400 := by positivity
    _ = _ := by unfold gap budget chargeB chargeC upperLine; ring

set_option maxHeartbeats 2000000 in
private theorem upper02 (r t z s : ℚ)
    (rz : r = 1-9*z/50) (ts : t = s*((4-7*(1-r))/36))
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 < gap r (1-r) (upperLine r) t 0 1 0 (0) 13 := by
  have zc := sub_nonneg.mpr z1
  have sc := sub_nonneg.mpr s1
  rw [ts,rz]
  calc
    (0 : ℚ) < (1 +
      (81647999999*(1-s)^3 + 252287999997*s*(1-s)^2 + 182831999997*s^2*(1-s) + 12191999999*s^3)*(1-z)^4 +
      (328024484996*(1-s)^3 + 900405854988*s*(1-s)^2 + 625132814988*s^2*(1-s) + 72719444996*s^3)*z*(1-z)^3 +
      (415453454994*(1-s)^3 + 1012151651382*s*(1-s)^2 + 662485724982*s^2*(1-s) + 106821768594*s^3)*z^2*(1-z)^2 +
      (200635234196*(1-s)^3 + 405683986236*s*(1-s)^2 + 222264120900*s^2*(1-s) + 45323823260*s^3)*z^3*(1-z) +
      (31558264199*(1-s)^3 + 41650189845*s*(1-s)^2 + 6893830173*s^2*(1-s) + 3220001615*s^3)*z^4) / 6220800000000 := by positivity
    _ = _ := by unfold gap budget chargeB chargeC upperLine; ring

set_option maxHeartbeats 2000000 in
private theorem upper10 (r t z s : ℚ)
    (rz : r = 1-z/4) (ts : t = s*((4-7*(1-r))/36))
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 < gap r (1-r) (upperLine r) t 2 0 2 (0) 0 := by
  have zc := sub_nonneg.mpr z1
  have sc := sub_nonneg.mpr s1
  rw [ts,rz]
  calc
    (0 : ℚ) < (1 +
      (108863*(1-s)^2 + 227518*s*(1-s) + 16255*s^2)*(1-z)^3 +
      (248829*(1-s)^2 + 567102*s*(1-s) + 126273*s^2)*z*(1-z)^2 +
      (233277*(1-s)^2 + 499062*s*(1-s) + 146985*s^2)*z^2*(1-z) +
      (93311*(1-s)^2 + 184678*s*(1-s) + 67067*s^2)*z^3) / 8294400 := by positivity
    _ = _ := by unfold gap budget chargeB chargeC upperLine; ring

set_option maxHeartbeats 2000000 in
private theorem upper11 (r t z s : ℚ)
    (rz : r = 1-z/4) (ts : t = s*((4-7*(1-r))/36))
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 < gap r (1-r) (upperLine r) t 2 0 0 (1/4) 0 := by
  have zc := sub_nonneg.mpr z1
  have sc := sub_nonneg.mpr s1
  rw [ts,rz]
  calc
    (0 : ℚ) < (1 +
      (1741823*(1-s)^2 + 3640318*s*(1-s) + 260095*s^2)*(1-z)^3 +
      (3981309*(1-s)^2 + 9857658*s*(1-s) + 1882749*s^2)*z*(1-z)^2 +
      (3732477*(1-s)^2 + 8864382*s*(1-s) + 2194305*s^2)*z^2*(1-z) +
      (1492991*(1-s)^2 + 3201442*s*(1-s) + 1028051*s^2)*z^3) / 132710400 := by positivity
    _ = _ := by unfold gap budget chargeB chargeC upperLine; ring

set_option maxHeartbeats 2000000 in
private theorem upper12 (r t z s : ℚ)
    (rz : r = 1-9*z/50) (ts : t = s*((4-7*(1-r))/36))
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 < gap r (1-r) (upperLine r) t 2 0 0 (0) 13 := by
  have zc := sub_nonneg.mpr z1
  have sc := sub_nonneg.mpr s1
  rw [ts,rz]
  calc
    (0 : ℚ) < (1 +
      (81647999999*(1-s)^3 + 252287999997*s*(1-s)^2 + 182831999997*s^2*(1-s) + 12191999999*s^3)*(1-z)^4 +
      (284601599996*(1-s)^3 + 913448879988*s*(1-s)^2 + 698543519988*s^2*(1-s) + 89664239996*s^3)*z*(1-z)^3 +
      (388103270394*(1-s)^3 + 1214115998382*s*(1-s)^2 + 951887692782*s^2*(1-s) + 166909204794*s^3)*z^2*(1-z)^2 +
      (248993740796*(1-s)^3 + 720599010036*s*(1-s)^2 + 554465970300*s^2*(1-s) + 110969155460*s^3)*z^3*(1-z) +
      (63844070399*(1-s)^3 + 167643891645*s*(1-s)^2 + 123104416773*s^2*(1-s) + 25722692615*s^3)*z^4) / 6220800000000 := by positivity
    _ = _ := by unfold gap budget chargeB chargeC upperLine; ring
-- END BERNSTEIN

private theorem lowGap (r t a b c g k : ℚ) (hr : 1/2 ≤ r) (up : r ≤ 3/4)
    (ht : 0 ≤ t) (cap : t ≤ 1/16) (m : Mode t a b c g k) :
    0 < gap r (r/3) (lowerLine r) t a b c g k := by
  let z := 4*r-2
  let s := 16*t
  have rz : r = 1/2+z/4 := by dsimp [z]; ring
  have ts : t = s/16 := by dsimp [s]; ring
  have z0 : 0 ≤ z := by dsimp [z]; linarith
  have z1 : z ≤ 1 := by dsimp [z]; linarith
  have s0 : 0 ≤ s := by dsimp [s]; linarith
  have s1 : s ≤ 1 := by dsimp [s]; linarith
  obtain ⟨p,q⟩ := m
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨_,_,_,bad⟩
    · exact lower00 r t z s rz ts z0 z1 s0 s1
    · exact lower01 r t z s rz ts z0 z1 s0 s1
    · linarith
  · rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨_,_,_,bad⟩
    · exact lower10 r t z s rz ts z0 z1 s0 s1
    · exact lower11 r t z s rz ts z0 z1 s0 s1
    · linarith

private theorem highGap (r t a b c g k : ℚ) (hr : 3/4 ≤ r) (up : r ≤ 1)
    (ht : 0 ≤ t) (cap : t ≤ (4-7*(1-r))/36) (m : Mode t a b c g k) :
    0 < gap r (1-r) (upperLine r) t a b c g k := by
  let L := (4-7*(1-r))/36
  have pos : 0 < L := by dsimp [L]; linarith
  let s := t/L
  have ts : t = s*L := (div_mul_cancel₀ t pos.ne').symm
  have s0 : 0 ≤ s := div_nonneg ht pos.le
  have s1 : s ≤ 1 := (div_le_one₀ pos).mpr cap
  let z := 4*(1-r)
  have rz : r = 1-z/4 := by dsimp [z]; ring
  have z0 : 0 ≤ z := by dsimp [z]; linarith
  have z1 : z ≤ 1 := by dsimp [z]; linarith
  let w := 50*(1-r)/9
  have rw' : r = 1-9*w/50 := by dsimp [w]; ring
  have w0 : 0 ≤ w := by dsimp [w]; linarith
  have w1 : 1/13 < t → w ≤ 1 := by intro h; dsimp [w]; linarith
  obtain ⟨p,q⟩ := m
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,big⟩
    · exact upper00 r t z s rz ts z0 z1 s0 s1
    · exact upper01 r t z s rz ts z0 z1 s0 s1
    · exact upper02 r t w s rw' ts w0 (w1 big) s0 s1
  · rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,big⟩
    · exact upper10 r t z s rz ts z0 z1 s0 s1
    · exact upper11 r t z s rz ts z0 z1 s0 s1
    · exact upper12 r t w s rw' ts w0 (w1 big) s0 s1

private theorem paid (r d E t a b c g k : ℚ) (hb : 0 < budget r d E t)
    (hc : 0 < 3/25-t) (test : 0 < gap r d E t a b c g k) :
    bill r d E t a b c g k < 1 := by
  let B := budget r d E t
  let C := 3/25-t
  let X := chargeB r E t a c
  let Y := chargeC E t b g
  apply (mul_lt_mul_iff_left₀ (mul_pos hb hc)).mp
  calc
    _ = d * ((X/B*B)*C + (Y/C*C)*B + k*t*B*C) := by
      change d*(X/B+(Y/C+k*t))*(B*C) = _
      ring
    _ = d * (X*C + Y*B + k*t*B*C) := by
      rw [div_mul_cancel₀ X hb.ne', div_mul_cancel₀ Y hc.ne']
    _ < 1*(B*C) := by rw [one_mul]; exact sub_pos.mp test

set_option maxHeartbeats 1000000 in
/-- For fixed r,t first increase d to D, then E to the chord A. -/
private theorem reduceBill (r d E t D A a b c g k : ℚ)
    (hr : 1/2 ≤ r) (hd : 0 ≤ d) (le : d ≤ D) (Dhi : D ≤ 1/4)
    (floor : 2*t ≤ E) (top : E ≤ A)
    (ht : 0 ≤ t) (tmax : t ≤ 1/9) (mode : Mode t a b c g k)
    (base : 0 < budget r 0 A t) (test : 0 < gap r D A t a b c g k) :
    0 < budget r d E t ∧ bill r d E t a b c g k < 1 := by
  obtain ⟨pair,triple⟩ := mode
  have pm : 0 ≤ a ∧ a ≤ 2 ∧ 0 ≤ b := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have tm : 0 ≤ c ∧ 0 ≤ g ∧ 0 ≤ k := by
    rcases triple with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,_⟩ <;> norm_num
  obtain ⟨ha,a2,hb⟩ := pm
  obtain ⟨hc,hg,hk⟩ := tm
  have D0 := hd.trans le
  have b0 : 0 < budget r 0 E t := by unfold budget at base ⊢; linarith
  have bd : 0 < budget r d E t := by unfold budget at b0 ⊢; linarith
  have bD : 0 < budget r D E t := by unfold budget at b0 ⊢; linarith
  have bA : 0 < budget r D A t := by unfold budget at base ⊢; linarith
  have pc : 0 < 3/25-t := by linarith
  have y : 0 ≤ r-2*E+t := by unfold budget at b0; linarith
  have p : 0 ≤ E-2*t := sub_nonneg.mpr floor
  have X : 0 ≤ chargeB r E t a c := by unfold chargeB; positivity
  have Y : 0 ≤ chargeC E t b g := by unfold chargeC; positivity
  have raised : bill r d E t a b c g k ≤ bill r D E t a b c g k := by
    unfold bill
    rw [mul_add d, mul_add D]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right le (by positivity))
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ bd bD]
    apply sub_nonneg.mp
    calc
      (0:ℚ) ≤ (D-d)*chargeB r E t a c*budget r 0 E t :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr le) X) b0.le
      _ = _ := by unfold budget; ring
  have grad : 0 ≤ 3-9*D + a*((3*(r+D)-1)/2-5*t) + (3+3*c)*t := by
    have f := mul_le_mul_of_nonneg_left (show -(11:ℚ)/36 ≤ (3*(r+D)-1)/2-5*t by linarith) ha
    have q := mul_nonneg (show 0 ≤ 3+3*c by linarith) ht
    linarith
  have raisedE : bill r D E t a b c g k ≤ bill r D A t a b c g k := by
    unfold bill
    apply mul_le_mul_of_nonneg_left _ D0
    refine add_le_add ?_ (add_le_add ?_ le_rfl)
    · rw [div_le_div_iff₀ bD bA]
      apply sub_nonneg.mp
      calc
        (0:ℚ) ≤ (A-E)*(3-9*D + a*((3*(r+D)-1)/2-5*t) + (3+3*c)*t) :=
          mul_nonneg (sub_nonneg.mpr top) grad
        _ = _ := by unfold chargeB budget; ring
    · apply div_le_div_of_nonneg_right _ pc.le
      unfold chargeC
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hb) le_rfl
  exact ⟨bd,lt_of_le_of_lt (raised.trans raisedE) (paid _ _ _ _ _ _ _ _ _ bA pc test)⟩

private theorem choosePrices (B C t : ℚ) (pos : 0 < C) :
    ∃ a b c g k : ℚ, Mode t a b c g k ∧
      max (2/B) (1/C) = a/B+b/C ∧
      max (max (2/B) (1/(4*C))) (if 1/13 < t then 13 else 0) = c/B+g/C+k := by
  have pairs : ∃ a b : ℚ, ((a=0 ∧ b=1) ∨ (a=2 ∧ b=0)) ∧ max (2/B) (1/C) = a/B+b/C := by
    rcases le_total (2/B) (1/C) with le|le
    · exact ⟨0,1,Or.inl ⟨rfl,rfl⟩,by rw [max_eq_right le]; simp⟩
    · exact ⟨2,0,Or.inr ⟨rfl,rfl⟩,by rw [max_eq_left le]; simp⟩
  obtain ⟨a,b,ab,p⟩ := pairs
  let M := max (2/B) (1/(4*C))
  by_cases expensive : 1/13 < t ∧ M ≤ 13
  · exact ⟨a,b,0,0,13,⟨ab,Or.inr (Or.inr ⟨rfl,rfl,rfl,expensive.1⟩)⟩,p,by
      rw [if_pos expensive.1, max_eq_right expensive.2]; simp⟩
  have small : (if 1/13 < t then (13:ℚ) else 0) ≤ M := by
    split
    · exact le_of_not_ge (fun le => expensive ⟨by assumption,le⟩)
    · exact le_trans (by positivity : (0:ℚ) ≤ 1/(4*C)) (le_max_right _ _)
  rcases le_total (2/B) (1/(4*C)) with le|le
  · refine ⟨a,b,0,1/4,0,⟨ab,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩,p,?_⟩
    rw [max_eq_left small]
    dsimp [M]
    rw [max_eq_right le,div_mul_eq_div_div]
    simp
  · refine ⟨a,b,2,0,0,⟨ab,Or.inl ⟨rfl,rfl,rfl⟩⟩,p,?_⟩
    rw [max_eq_left small]
    dsimp [M]
    rw [max_eq_left le]
    simp

set_option maxHeartbeats 1000000 in
theorem canPay (r d E t : ℚ) (hr : 1/2 ≤ r) (hd : 0 ≤ d) (total : r+d ≤ 1)
    (small : 3*d ≤ r) (ex : 0 ≤ E) (bound : E ≤ r^2/3-r^3/27)
    (ht : 0 ≤ t) (htop : t ≤ (r/3)^2) (hp : 2*t ≤ E) :
    let B := (3*(r+d)-1)/2-3*E+t
    let C := 3/25-t
    0 < B ∧ 0 < C ∧ d * ((3/B)*(r-2*E+t) + max (2/B) (1/C)*(E-2*t) +
      max (max (2/B) (1/(4*C))) (if 1/13 < t then 13 else 0)*t) < 1 := by
  have r1 : r ≤ 1 := by linarith
  have tmax : t ≤ 1/9 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr r1) (show 0 ≤ 1+r by linarith)]
  have pos : 0 < 3/25-t := by linarith
  obtain ⟨a,b,c,g,k,mode,p,q⟩ := choosePrices (budget r d E t) (3/25-t) t pos
  have paidHere : 0 < budget r d E t ∧ bill r d E t a b c g k < 1 := by
    rcases le_total r (3/4) with lo|hi
    · have cap : t ≤ 1/16 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 3/4+r by linarith)]
      have top : E ≤ lowerLine r := by
        refine le_trans bound (sub_nonneg.mp ?_)
        calc
          (0:ℚ) ≤ (r-1/2)*(3/4-r)*(31/4-r)/27 := by
            have p1 := sub_nonneg.mpr hr
            have p2 := sub_nonneg.mpr lo
            have p3 : 0 ≤ 31/4-r := by linarith
            positivity
          _ = _ := by unfold lowerLine; ring
      have base : 0 < budget r 0 (lowerLine r) t := by unfold budget lowerLine; linarith
      exact reduceBill r d E t (r/3) (lowerLine r) a b c g k
        hr hd (by linarith) (by linarith) hp top ht tmax mode base
        (lowGap r t a b c g k hr lo ht cap mode)
    · have cap : t ≤ (4-7*(1-r))/36 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr r1)]
      have top : E ≤ upperLine r := by
        refine le_trans bound (sub_nonneg.mp ?_)
        calc
          (0:ℚ) ≤ (r-3/4)*(1-r)*(29/4-r)/27 + (r-3/4)/432 := by
            have p1 := sub_nonneg.mpr hi
            have p2 := sub_nonneg.mpr r1
            have p3 : 0 ≤ 29/4-r := by linarith
            positivity
          _ = _ := by unfold upperLine; ring
      have base : 0 < budget r 0 (upperLine r) t := by unfold budget upperLine; linarith
      exact reduceBill r d E t (1-r) (upperLine r) a b c g k
        hr hd (by linarith) (by linarith) hp top ht tmax mode base
        (highGap r t a b c g k hi r1 ht cap mode)
  refine ⟨paidHere.1,pos,?_⟩
  change d * ((3/budget r d E t)*(r-2*E+t) +
      max (2/budget r d E t) (1/(3/25-t))*(E-2*t) +
      max (max (2/budget r d E t) (1/(4*(3/25-t)))) (if 1/13 < t then 13 else 0)*t) < 1
  rw [p,q]
  apply lt_of_eq_of_lt _ paidHere.2
  unfold bill chargeB chargeC
  ring

end ToroidalFourDense
end

section
namespace ToroidalFourDense
open Finset ToroidalVFive

private theorem rates (N R D Y P T : ℚ) (pos : 0 < N) (dd : 0 ≤ D) (pp : 0 ≤ P)
    (tt : 0 ≤ T) (mass : R = Y+2*P+3*T)
    (h : let r := R/N
         1/2 ≤ r ∧ 3*(D/N) ≤ r ∧ r+D/N ≤ 1 ∧ (P+2*T)/N ≤ r^2/3-r^3/27 ∧
         T/N ≤ (r/3)^2) :
    ∃ b c f : ℚ, ∀ i j k : ℚ, 0 ≤ i → 0 ≤ j → 0 ≤ k → k ≤ T →
      N*(b*i+c*j+f*k) ≤ (b*Y+c*P+f*T)*D →
      2*(3*P+5*T + 3*i+2*j+2*k)+N < 3*(R+D) ∧ 25*(8*T+8*j+2*k)<24*N ∧
        13*k ≤ N := by
  let r := R/N
  let d := D/N
  let t := T/N
  let e := (P+2*T)/N
  let B := (3*(r+d)-1)/2-3*e+t
  let C := 3/25-t
  let b := 3/B
  let c := max (2/B) (1/C)
  let f := max (max (2/B) (1/(4*C))) (if 1/13 < t then 13 else 0)
  obtain ⟨hr,small,total,bound,top⟩ := h
  have hp : 2*t ≤ e := by
    unfold t e
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  obtain ⟨(pb : 0 < B),(pc : 0 < C),paid⟩ :=
    canPay r d e t hr (by unfold d; positivity) total small
      (by unfold e; positivity) bound (by unfold t; positivity) top hp
  change d*(b*(r-2*e+t)+c*(e-2*t)+f*t) < 1 at paid
  have heq : r-2*e+t = Y/N := by unfold r e t; rw [mass]; ring
  have peq : e-2*t = P/N := by unfold e t; ring
  rw [heq,peq] at paid
  have estimate : (b*Y+c*P+f*T)*D < N*N := by
    calc
      _ = d*(b*(Y/N)+c*(P/N)+f*t)*(N*N) := by unfold d t; field_simp
      _ < 1*(N*N) := mul_lt_mul_of_pos_right paid (by positivity)
      _ = _ := one_mul _
  refine ⟨b,c,f,?_⟩
  intro i j k hi hj hk kt best
  have lt := lt_of_mul_lt_mul_left (best.trans_lt estimate) pos.le
  have non : 0 ≤ b*i := mul_nonneg (div_nonneg (by norm_num) pb.le) hi
  have low : 0 ≤ c*j := mul_nonneg (le_trans (div_nonneg (by norm_num) pb.le)
    (le_max_left _ _)) hj
  have cj : 2/B*j ≤ c*j := mul_le_mul_of_nonneg_right (le_max_left _ _) hj
  have fk : 2/B*k ≤ f*k :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hk
  have cj' : 1/C*j ≤ c*j := mul_le_mul_of_nonneg_right (le_max_right _ _) hj
  have fk' : 1/(4*C)*k ≤ f*k :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hk
  have first : (3*i+2*j+2*k)/B < N := by
    rw [show (3*i+2*j+2*k)/B = b*i+2/B*j+2/B*k by unfold b; ring]
    exact lt_of_le_of_lt (add_le_add (add_le_add le_rfl cj) fk) lt
  have second : (j+k/4)/C < N := by
    rw [show (j+k/4)/C = 1/C*j+1/(4*C)*k by ring]
    linarith only [non,cj',fk',lt]
  refine ⟨?_,?_,?_⟩
  · have eq : N*B = (3*(R+D)-N)/2-3*P-5*T := by
      unfold B r d e t
      field_simp
      <;> ring
    have more := (div_lt_iff₀ pb).mp first
    linarith only [eq,more]
  · have eq : N*C = 3*N/25-T := by unfold C t; field_simp <;> ring
    have more := (div_lt_iff₀ pc).mp second
    linarith only [more,eq]
  · by_cases high : 1/13 < t
    · have ff : 13 ≤ f := by unfold f; rw [if_pos high]; exact le_max_right _ _
      linarith only [lt,non,low,mul_le_mul_of_nonneg_right ff hk]
    · have few := (div_le_iff₀ pos).mp (le_of_not_gt high)
      linarith only [few,kt]

variable {n : ℕ} [NeZero n]

theorem fourth (A : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Fin n → Fin n)
    (i : Fin n) (fresh : i ∉ s) (cap : Cap (load A s v) 3)
    (h : let r := ((∑ j∈s, (A j).card : ℕ) : ℚ) / n
         let d := ((A i).card : ℚ) / n
         1/2 ≤ r ∧ 3*d ≤ r ∧ r+d ≤ 1 ∧ (E (load A s v) : ℚ) / n ≤ r^2/3-r^3/27 ∧
           (number (load A s v) 3 : ℚ) / n ≤ (r/3)^2) :
    ∃ w, let l := load A (insert i s) w
         Cap l 4 ∧ 2*W l + n < 3*(∑ j∈insert i s, (A j).card) ∧
           25*(8*number l 3+10*number l 4)<24*n ∧ 13*number l 4≤n := by
  let l := load A s v
  obtain ⟨ex,sz⟩ := first_counts cap
  rw [load_sum] at sz
  have pos : 0 < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [ex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  obtain ⟨b,c,f,prices⟩ := rates n (↑(∑ j∈s,(A j).card : ℕ)) (A i).card
    (number l 1) (number l 2) (number l 3) pos (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast sz) h
  obtain ⟨w,a,hit,eq,best⟩ := averaged A s v i fresh b c f
  have cap' : Cap (load A (insert i s) w) 4 := by
    intro y
    have := cap y
    rw [eq]
    rcases hit y with h|h <;> omega
  obtain ⟨pairs,triples,fours,few⟩ := fourth_counts cap hit eq
  have money := prices (meets l a 1) (meets l a 2) (meets l a 3)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast few) best
  have bounds : 2*(3*number l 2+5*number l 3 + 3*meets l a 1+2*meets l a 2+2*meets l a 3)+n <
        3*((∑ j∈s,(A j).card)+(A i).card) ∧
        25*(8*number l 3+8*meets l a 2+2*meets l a 3)<24*n ∧ 13*meets l a 3 ≤ n := by
    exact_mod_cast money
  refine ⟨w,cap',?_⟩
  rw [weight cap',sum_insert fresh]
  unfold l at bounds
  omega

end ToroidalFourDense
end

section
namespace ToroidalFourDense
open Finset ToroidalVFive
variable {n : ℕ} [NeZero n]

private theorem overlap {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]
    (A B : Finset K) :
    ∃ x : K, Fintype.card K * (A ∩ B.image (fun b => b+x)).card ≤ A.card*B.card := by
  classical
  let pairs := fun x => (A ×ˢ B).filter (fun p => p.1-p.2=x)
  have sum : (∑ x : K, (pairs x).card) = A.card*B.card := by
    simpa [pairs] using sum_card_fiberwise_eq_card_filter (A ×ˢ B) (univ : Finset K)
      (fun p => p.1-p.2)
  obtain ⟨x,hx⟩ : ∃ x, Fintype.card K * (pairs x).card ≤ A.card*B.card := by
    by_contra! no
    have gt := sum_lt_sum_of_nonempty (univ_nonempty (α:=K)) (fun x _ => no x)
    rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,sum] at gt
    simp at gt
  refine ⟨x, (Nat.mul_le_mul_left _ ?_).trans hx⟩
  apply card_le_card_of_injOn (fun y => (y,y-x))
  · intro y hy
    obtain ⟨ha, hb⟩ := mem_inter.mp hy
    obtain ⟨b,hb,eq⟩ := mem_image.mp hb
    subst y
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,by simpa using hb⟩,by simp⟩
  · exact fun _ _ _ _ eq => congrArg Prod.fst eq

/-- With a and b the two smaller sizes, x is their overlap and y is the number
of hits on their union by the last column. -/
private theorem firstCounts (n a b c x y t : ℚ) (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ac : a ≤ c) (bc : b ≤ c) (total : a+b+c ≤ n)
    (hx : n*x ≤ a*b) (hy : n*y+x*c ≤ (a+b)*c) (ht : t ≤ x) :
    (x+y)/n ≤ ((a+b+c)/n)^2/3 - ((a+b+c)/n)^3/27 ∧
    t/n ≤ ((a+b+c)/n/3)^2 := by
  have nc : 0 ≤ n-c := by linarith
  have gap : 0 ≤ 9*n-4*a-4*b-c := by linarith
  have bound : 27*n^2*(x+y) ≤ 9*n*(a+b+c)^2-(a+b+c)^3 := by
    -- AM-GM on n-a, n-b and n-c, with the difference written as two squares.
    nlinarith only [mul_le_mul_of_nonneg_left hx nc, mul_le_mul_of_nonneg_left hy hn.le,
      mul_nonneg (sq_nonneg (a-b)) nc, mul_nonneg (sq_nonneg (2*c-a-b)) gap]
  have few : 9*n*t ≤ (a+b+c)^2 := by
    have p : 0 ≤ 2*c-a-b := by linarith
    have q : 0 ≤ 5*a+5*b+2*c := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left ht hn.le, hx, mul_nonneg p q, sq_nonneg (a-b)]
  constructor
  · calc
      (x+y)/n = 27*n^2*(x+y)/(27*n^3) := by field_simp <;> ring
      _ ≤ (9*n*(a+b+c)^2-(a+b+c)^3)/(27*n^3) :=
        div_le_div_of_nonneg_right bound (by positivity)
      _ = ((a+b+c)/n)^2/3 - ((a+b+c)/n)^3/27 := by field_simp <;> ring
  · calc
      t/n = 9*n*t/(9*n^2) := by field_simp <;> ring
      _ ≤ (a+b+c)^2/(9*n^2) := div_le_div_of_nonneg_right few (by positivity)
      _ = ((a+b+c)/n/3)^2 := by field_simp <;> ring

/-- Shift the two smaller columns first, then minimize hits on their union. -/
theorem firstThree (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (three : s.card=3) (total : (∑ i∈s,(A i).card) ≤ n) :
    ∃ v : Fin n → Fin n,
      let l := load A s v
      let r : ℚ := ((∑ i∈s,(A i).card : ℕ) : ℚ)/n
      let e : ℚ := (E l : ℚ)/n
      let t : ℚ := ((univ.filter fun y => l y=3).card : ℚ)/n
      e ≤ r^2/3-r^3/27 ∧ t ≤ (r/3)^2 := by
  classical
  obtain ⟨k,hk,largest⟩ := s.exists_max_image (fun i => (A i).card)
    (Finset.card_pos.mp (by omega : 0 < s.card))
  have two : (s.erase k).card = 2 := by rw [card_erase_of_mem hk, three]
  obtain ⟨i,j,ij,labels⟩ := card_eq_two.mp two
  have hi : i ∈ s.erase k := by rw [labels]; simp
  have hj : j ∈ s.erase k := by rw [labels]; simp
  obtain ⟨ik,mi⟩ := mem_erase.mp hi
  obtain ⟨jk,mj⟩ := mem_erase.mp hj
  have shape : s = {i,j,k} := by
    calc
      s = insert k (s.erase k) := (insert_erase hk).symm
      _ = _ := by
        rw [labels]
        ext z
        simp only [mem_insert, mem_singleton]
        exact or_comm.trans or_assoc
  have sumEq : (∑ u∈s, (A u).card) = (A i).card+(A j).card+(A k).card := by
    rw [shape]
    simp [ij,ik,jk,Nat.add_assoc]
  rw [sumEq] at total
  obtain ⟨b,hb⟩ := overlap (A i) (A j)
  let B := (A j).image (fun x => x+b)
  rw [Fintype.card_fin] at hb
  change n * (A i ∩ B).card ≤ (A i).card * (A j).card at hb
  obtain ⟨c,hc⟩ := overlap (A i ∪ B) (A k)
  let C := (A k).image (fun x => x+c)
  rw [Fintype.card_fin] at hc
  have bound : n * ((A i ∪ B) ∩ C).card + (A i ∩ B).card * (A k).card ≤
      ((A i).card+(A j).card)*(A k).card := by
    have bs : B.card ≤ (A j).card := Finset.card_image_le
    calc
      _ ≤ (A i ∪ B).card * (A k).card + (A i ∩ B).card * (A k).card :=
        Nat.add_le_add hc (le_refl _)
      _ = ((A i).card + B.card) * (A k).card := by rw [← Nat.add_mul, card_union_add_card_inter]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add (le_refl _) bs)
  let v : Fin n → Fin n := fun u => if u=j then b else if u=k then c else 0
  have moved (X : Finset (Fin n)) (d y : Fin n) :
      y-d ∈ X ↔ y ∈ X.image (fun z => z+d) := by
    constructor
    · intro h
      exact mem_image.mpr ⟨y-d,h,sub_add_cancel y d⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      simpa using hz
  have count (y : Fin n) : load A s v y =
      (if y∈A i then 1 else 0) + (if y∈B then 1 else 0) + (if y∈C then 1 else 0) := by
    rw [load, shape, card_filter, sum_insert (by simp [ij,ik]),
      sum_insert (by simp [jk]), sum_singleton]
    have mb : y-b ∈ A j ↔ y ∈ B := moved _ _ _
    have mc : y-c ∈ A k ↔ y ∈ C := moved _ _ _
    simp [v,ij,ik,jk,Ne.symm jk,mb,mc,Nat.add_assoc]
  have sub : univ.filter (fun y => load A s v y=3) ⊆ A i ∩ B := by
    intro y hy
    have h := (mem_filter.mp hy).2
    rw [count] at h
    by_cases ha : y∈A i <;> by_cases hB : y∈B <;> by_cases hC : y∈C <;>
      simp [ha,hB,hC] at h ⊢
  have card (U : Finset (Fin n)) : U.card = ∑ y, if y∈U then 1 else 0 := by simp
  have extra : (∑ y, (load A s v y-1)) = (A i ∩ B).card + ((A i ∪ B) ∩ C).card := by
    rw [card (A i ∩ B), card ((A i ∪ B) ∩ C), ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [count]
    by_cases ha : y∈A i <;> by_cases hB : y∈B <;> by_cases hC : y∈C <;>
      simp [ha,hB,hC]
  refine ⟨v, ?_⟩
  simp only [E,extra,sumEq,Nat.cast_add]
  apply firstCounts
  · exact_mod_cast NeZero.pos n
  · positivity
  · positivity
  · exact_mod_cast largest i mi
  · exact_mod_cast largest j mj
  · exact_mod_cast total
  · exact_mod_cast hb
  · exact_mod_cast bound
  · exact_mod_cast card_le_card sub

end ToroidalFourDense
end

section
namespace ToroidalFourDense
open Finset ToroidalTrade ToroidalTradeSmall ToroidalTradeShift
variable {n : ℕ} [NeZero n]

/-- All shared labels contribute the same forbidden offset. -/
private theorem diagonal (A B D : Finset (Fin n)) (four : D.card=4)
    (a : A ⊆ D) (b : B ⊆ D) (z : Fin n) :
    ((A ×ˢ B).image (fun p => p.1+z-p.2)).card + A.card + B.card ≤ A.card*B.card + 5 := by
  let G := (A ∩ B).image (fun x => (x,x))
  let f := fun p : Fin n × Fin n => p.1+z-p.2
  have size : G.card = (A ∩ B).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have sub : G ⊆ A ×ˢ B := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (mem_inter.mp hx)
  have incl : (A ×ˢ B).image f ⊆ insert z (((A ×ˢ B) \ G).image f) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    by_cases hg : p∈G
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hg
      exact mem_insert.mpr (Or.inl (show x+z-x=z by abel))
    · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,hg⟩,rfl⟩))
  have count : ((A ×ˢ B).image f).card ≤ ((A ×ˢ B) \ G).card + 1 := by
    calc
      _ ≤ _ := card_le_card incl
      _ ≤ (((A ×ˢ B) \ G).image f).card + 1 := card_insert_le z _
      _ ≤ _ := Nat.add_le_add card_image_le le_rfl
  have le := card_le_card sub
  rw [card_sdiff_of_subset sub,card_product,size] at count
  rw [card_product,size] at le
  have cover := card_le_card (union_subset a b)
  have total := card_union_add_card_inter A B
  change ((A ×ˢ B).image f).card + A.card + B.card ≤ A.card*B.card + 5
  omega

/-- Place four-point rows before three-point rows. A triple loses at most
eight offsets per earlier triple and ten per earlier quadruple. -/
private theorem packLarge (R : Fin n → Finset (Fin n)) (D : Finset (Fin n))
    (four : D.card=4) (sub : ∀ y, 3 ≤ (R y).card → R y ⊆ D)
    (L : Finset (Fin n)) (big : ∀ i∈L, 3 ≤ (R i).card)
    (mixLimit : 25*(8*(univ.filter fun i => (R i).card=3).card +
      10*(univ.filter fun i => (R i).card=4).card) < 24*n)
    (quadLimit : 13*(univ.filter fun i => (R i).card=4).card ≤ n) :
    fits R L := by
  classical
  have inside (i : Fin n) (hi : i∈L) : R i ⊆ D := sub i (big i hi)
  have sizes (i : Fin n) (hi : i∈L) : (R i).card=3 ∨ (R i).card=4 := by
    have lo := big i hi
    have up := card_le_card (inside i hi)
    omega
  let charge (a b : ℕ) := if a=3 then
      8*(if b=3 then 1 else 0) + 10*(if b=4 then 1 else 0)
    else 13*(if b=4 then 1 else 0)
  have total (a : ℕ) : (∑ j, charge a (R j).card) ≤ n := by
    by_cases ha : a=3
    · have le : 8*(univ.filter fun i => (R i).card=3).card +
          10*(univ.filter fun i => (R i).card=4).card ≤ n := by omega
      simp only [card_filter,Finset.mul_sum,← sum_add_distrib] at le
      simpa only [charge,if_pos ha] using le
    · simp only [card_filter,Finset.mul_sum] at quadLimit
      simpa only [charge,if_neg ha] using quadLimit
  have price (a b m : ℕ) (ha : a=3 ∨ a=4) (hb : b=3 ∨ b=4)
      (low : a ≤ b) (bound : m+b+a ≤ b*a+5) : m ≤ charge a b := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [charge] <;> omega
  suffices hs : ∀ s ⊆ L, ∃ h : Fin n → Fin n, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j by
    exact hs L (by rfl)
  intro s incl
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases nonempty : s.Nonempty
    · obtain ⟨i,hi,small⟩ := s.exists_min_image (fun j => (R j).card) nonempty
      let t := s.erase i
      obtain ⟨h, placed⟩ := ih t (Finset.erase_ssubset hi) ((erase_subset i s).trans incl)
      let differences (j : Fin n) := ((R j) ×ˢ (R i)).image (fun p => p.1+h j-p.2)
      let bad := t.biUnion differences
      let w (j : Fin n) := charge (R i).card (R j).card
      have count : bad.card ≤ ∑ j∈t, w j := by
        refine le_trans card_biUnion_le ?_
        apply sum_le_sum
        intro j hj
        have mem : j∈s := mem_of_mem_erase hj
        exact price _ _ _ (sizes i (incl hi)) (sizes j (incl mem)) (small j mem)
          (diagonal (R j) (R i) D four (inside j (incl mem)) (inside i (incl hi)) (h j))
      have spent : (∑ j∈t, w j) + w i ≤ n := by
        dsimp only [t]
        rw [s.sum_erase_add w hi]
        exact (sum_le_sum_of_subset (subset_univ s)).trans (total (R i).card)
      have own : 0 < w i := by
        rcases sizes i (incl hi) with e|e <;> simp [w,charge,e]
      have enough : bad.card < Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨x,hx⟩ : ∃ x : Fin n, x ∉ bad := by
        by_contra! all
        have inc : (Finset.univ : Finset (Fin n)) ⊆ bad := fun x _ => all x
        have := Finset.card_le_card inc
        simp only [card_univ] at this
        omega
      have apart (j : Fin n) (hj : j ∈ t) (a : Fin n) (ha : a ∈ R i) (b : Fin n) (hb : b ∈ R j) :
          a+x ≠ b+h j := by
        intro eq
        have mem : b+h j-a ∈ differences j :=
          mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a) ∈ (R j) ×ˢ (R i))
        have e : x = b+h j-a := (eq_sub_iff_add_eq).2 ((add_comm x a).trans eq)
        exact hx (e ▸ mem_biUnion.mpr ⟨j,hj,mem⟩)
      refine ⟨Function.update h i x, ?_⟩
      intro j hj k hk ne a ha b hb
      by_cases ji : j=i
      · subst j
        simpa [Function.update_of_ne ne.symm] using apart k (mem_erase.mpr ⟨ne.symm,hk⟩) a ha b hb
      · by_cases ki : k=i
        · subst k
          simpa [Function.update_of_ne ji] using (apart j (mem_erase.mpr ⟨ji,hj⟩) b hb a ha).symm
        · simpa [Function.update_of_ne ji,Function.update_of_ne ki] using
            placed j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) ne a ha b hb
    · refine ⟨fun _ => 0, fun i hi => ?_⟩
      exact (nonempty ⟨i,hi⟩).elim

/-- At every even size two spare slots suffice for the three short orders. -/
private theorem pairSlack (n p t q f : ℕ) (large : 101 ≤ n) (mass : f=3*t+4*q)
    (bill : 3*p+5*t+7*q < n) (limit : 25*(8*t+10*q) < 24*n)
    (even : 2 ∣ n) : p+f+1 < n/2 := by
  obtain ⟨k,hk⟩ := even
  have slack : 8*t+10*q+5 ≤ n := by omega
  have twice : 6*(p+f)+7 ≤ 3*n := by omega
  omega

private theorem addPairs (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (large : 101 ≤ n) (big : ∀ i∈s, 2 ≤ (A i).card)
    (top : ∀ i∈s, (A i).card ≤ 4)
    (bill : 3*(s.filter fun i => (A i).card=2).card +
      5*(s.filter fun i => (A i).card=3).card +
      7*(s.filter fun i => (A i).card=4).card < n)
    (limit : 25*(8*(s.filter fun i => (A i).card=3).card +
      10*(s.filter fun i => (A i).card=4).card) < 24*n)
    (packed : fits A (s.filter (fun i => 3≤(A i).card))) :
    fits A s := by
  classical
  let P := s.filter (fun i => (A i).card=2)
  let T := s.filter (fun i => (A i).card=3)
  let Q := s.filter (fun i => (A i).card=4)
  let L := s.filter (fun i => 3≤(A i).card)
  let f := ∑ i∈L,(A i).card
  have mass : f=3*T.card+4*Q.card := by
    simp only [f,L,T,Q,sum_filter,card_filter,Finset.mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have up := top i hi
    split_ifs <;> omega
  obtain ⟨_,tot⟩ := ToroidalTrade.bounds A s big
  change 3*P.card+2*f=(∑ i∈s,cost (A i).card)+T.card+Q.card at tot
  change 3*P.card+5*T.card+7*Q.card < n at bill
  have budget : (∑ i∈s,cost (A i).card) ≤ n+1 := by omega
  have gaps := pairSlack n P.card T.card Q.card f large mass bill limit
  obtain ⟨h,pack⟩ := packed
  let F := L.biUnion (onRow A h)
  have fbound : F.card ≤ f := by
    apply le_trans card_biUnion_le
    exact le_of_eq (sum_congr rfl (fun i _ => count_on A h i))
  have exists_pair (i : Fin n) : ∃ b d, i∈P → A i={b,b+d} ∧ d≠0 := by
    by_cases hi : i∈P
    · obtain ⟨a,c,ne,row⟩ := card_eq_two.mp (mem_filter.mp hi).2
      exact ⟨a,c-a,fun _ => ⟨by rwa [add_sub_cancel],fun e => ne (sub_eq_zero.mp e).symm⟩⟩
    exact ⟨0,0,fun u => (hi u).elim⟩
  choose b d pair using exists_pair
  let X := P.filter (fun i => 2 • d i=0)
  let Y := P.filter (fun i => 4 • d i=0 ∧ 2 • d i≠0)
  let Z := P.filter (fun i => 6 • d i=0 ∧ 2 • d i≠0 ∧ 3 • d i≠0 ∧ 4≤Q.card)
  let W := X ∪ Y ∪ Z
  have xy : Disjoint X Y := by
    apply disjoint_left.mpr
    intro i x y
    exact (mem_filter.mp y).2.2 (mem_filter.mp x).2
  have xz : Disjoint X Z := by
    apply disjoint_left.mpr
    intro i x z
    exact (mem_filter.mp z).2.2.1 (mem_filter.mp x).2
  have yz : Disjoint Y Z := by
    apply disjoint_left.mpr
    intro i y z
    obtain ⟨zero,nz,_⟩ := (mem_filter.mp z).2
    apply nz
    have sum : 4 • d i+2 • d i=0 := (add_nsmul (d i) 4 2).symm.trans zero
    rwa [(mem_filter.mp y).2.1,zero_add] at sum
  have sub : W ⊆ P := union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..)
  have small : X.card+Y.card+Z.card ≤ P.card := by
    have bound := card_le_card sub
    unfold W at bound
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨xz,yz⟩),card_union_of_disjoint xy] at bound
    exact bound
  obtain ⟨k,away,init⟩ := initial F A X Y Z xy xz yz
    (fun i hi => ⟨b i,d i,(pair i (mem_filter.mp hi).1).1,
      .inl ⟨rfl,(mem_filter.mp hi).2,(pair i (mem_filter.mp hi).1).2⟩⟩)
    (fun i hi => ⟨b i,d i,(pair i (mem_filter.mp hi).1).1,
      .inr (.inl ⟨rfl,(mem_filter.mp hi).2⟩)⟩)
    (fun i hi => ⟨b i,d i,(pair i (mem_filter.mp hi).1).1,
      .inr (.inr ⟨rfl,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2.1,(mem_filter.mp hi).2.2.2.1⟩)⟩)
    (fun even => by have := gaps even; omega)
    (by
      intro twelve _
      have := gaps (dvd_trans (by decide : 2 ∣ 12) twelve)
      omega)
  have dis : Disjoint W L := by
    apply disjoint_left.mpr
    intro i hi hj
    have a := (mem_filter.mp (sub hi)).2
    have b := (mem_filter.mp hj).2
    omega
  have start := ToroidalTrade.append A L W h k pack init dis away
  apply ToroidalTrade.complete A s (L∪W) start
    (union_subset (filter_subset ..) (sub.trans (filter_subset ..))) big budget
  intro i hi off
  have no : i∉L := fun u => off (mem_union_left W u)
  have sz : (A i).card=2 := by
    have h := big i hi
    by_contra h'
    exact no (mem_filter.mpr ⟨hi,by omega⟩)
  have hi' : i∈P := mem_filter.mpr ⟨hi,sz⟩
  have outside : i∉W := fun u => off (mem_union_right L u)
  have two : 2 • d i≠0 := fun e =>
    outside (mem_union_left Z (mem_union_left Y (mem_filter.mpr ⟨hi',e⟩)))
  have four : 4 • d i≠0 := fun e =>
    outside (mem_union_left Z (mem_union_right X (mem_filter.mpr ⟨hi',e,two⟩)))
  refine ⟨sz,b i,d i,(pair i hi').1,two,by rw [←mul_smul];exact four,?_⟩
  intro six three
  rw [←mul_smul] at six
  change Q.card≤3
  by_contra largeQ
  exact outside (mem_union_right (X∪Y) (mem_filter.mpr ⟨hi',six,two,three,by omega⟩))

theorem horizontal (large : 101 ≤ n) (R : Fin n → Finset (Fin n)) (D : Finset (Fin n))
    (four : D.card=4) (sub : ∀ y, 3 ≤ (R y).card → R y ⊆ D)
    (fit : let p := (univ.filter fun y => (R y).card=2).card
           let t := (univ.filter fun y => (R y).card=3).card
           let q := (univ.filter fun y => (R y).card=4).card
           3*p+5*t+7*q < n ∧ 25*(8*t+10*q) < 24*n ∧ 13*q ≤ n) :
    let I := univ.filter fun y => 2 ≤ (R y).card
    ∃ h : Fin n → Fin n, ∀ i∈I, ∀ j∈I, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j := by
  intro I
  change fits R I
  dsimp only at fit
  have big (i : Fin n) (hi : i∈I) : 2 ≤ (R i).card := (mem_filter.mp hi).2
  have top (i : Fin n) (_ : i∈I) : (R i).card ≤ 4 := by
    by_cases h : 3 ≤ (R i).card
    · exact (card_le_card (sub i h)).trans four.le
    · omega
  have level (k : ℕ) (lo : 2 ≤ k) :
      I.filter (fun y => (R y).card=k) = univ.filter (fun y => (R y).card=k) := by
    ext y
    simp only [I,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨by omega,h⟩⟩
  apply addPairs R I large big top
  · rw [level 2 (by decide),level 3 (by decide),level 4 (by decide)]
    exact fit.1
  · rw [level 3 (by decide),level 4 (by decide)]
    exact fit.2.1
  · exact packLarge R D four sub _ (fun i hi => (mem_filter.mp hi).2) fit.2.1 fit.2.2

end ToroidalFourDense
end

section
namespace ToroidalFourDense

open Finset ToroidalVFive

variable {n : ℕ} [NeZero n]


private theorem source (E B : Finset (Fin n)) (lt : B.card < E.card) (d : Fin n) :
    ∃ x ∈ E, x+d∉B := by
  obtain ⟨y,mem,free⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (E.map (Equiv.addRight d).toEmbedding).card by simpa using lt)
  obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
  exact ⟨x,hx,free⟩

/-- Put one endpoint in an empty row and miss every row of size at least two. -/
private theorem choose_pair (l : Fin n → ℕ) (A : Finset (Fin n)) (two : A.card = 2)
    (room : (∑ y, l y) + 2 ≤ n) :
    ∃ z : Fin n, ∃ q : Finset (Fin n), q.card ≤ 1 ∧
      ∀ y, y-z∈A → l y=0 ∨ (l y=1 ∧ y∈q) := by
  classical
  let E := univ.filter (fun y => l y=0)
  let B := univ.filter (fun y => 2≤l y)
  have count : (∑ y, l y) + E.card = Fintype.card (Fin n) + (∑ y, (l y-1)) := by
    simp only [E, Finset.card_filter]
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    split <;> omega
  rw [Fintype.card_fin] at count
  have bad : B.card ≤ ∑ y, (l y-1) := by
    simp only [B, Finset.card_filter]
    apply Finset.sum_le_sum
    intro y _
    split <;> omega
  have more : B.card < E.card := by omega
  obtain ⟨a,b,_,shape⟩ := card_eq_two.mp two
  let d := b-a
  obtain ⟨x,he,h⟩ := source _ _ more d
  have hx : l x = 0 := (mem_filter.mp he).2
  have hz : l (x+d) ≤ 1 := by
    by_contra! big
    exact h (mem_filter.mpr ⟨mem_univ _,big⟩)
  refine ⟨x-a,{x+d},by simp,?_⟩
  · intro y hy
    simp only [shape,mem_insert,mem_singleton] at hy
    rcases hy with hy|hy
    · have eq : y=x := by calc
        y = a+(x-a) := sub_eq_iff_eq_add.mp hy
        _ = x := by abel
      exact Or.inl (eq ▸ hx)
    · have eq : y=x+d := by calc
        y = b+(x-a) := sub_eq_iff_eq_add.mp hy
        _ = x+d := by dsimp [d]; abel
      rw [eq]
      by_cases empty : l (x+d)=0
      · exact Or.inl empty
      · exact Or.inr ⟨by omega,by simp⟩

/-- Add two-mark columns without changing any row of final size at least three.
Every inserted pair increases the total price by at most three. -/
theorem insertPairs {R : Fin n → Finset (Fin n)} (s t : Finset (Fin n)) (dis : Disjoint s t)
    (two : ∀ i∈t, (R i).card=2) (mass : (∑ i∈s∪t, (R i).card) ≤ n)
    (v₀ : Fin n → Fin n)
    (init : 2 * W (load R s v₀) + n < 3 * (∑ i∈s, (R i).card)) :
    ∃ v : Fin n → Fin n, W (load R (s∪t) v) < n ∧
      (∀ y, 3 ≤ (rows R (s∪t) v y).card → rows R (s∪t) v y = rows R s v₀ y) := by
  classical
  let load (u : Finset (Fin n)) := ∑ i∈s∪u, (R i).card
  let extra (u : Finset (Fin n)) (v : Fin n → Fin n) :=
    ∑ y, ToroidalVFive.w (rows R (s∪u) v y).card
  have run : ∀ u ⊆ t, ∃ v : Fin n → Fin n,
      (2 * extra u v + n < 3 * load u) ∧
      (∀ y, 3 ≤ (rows R (s∪u) v y).card → rows R (s∪u) v y = rows R s v₀ y) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨v₀,by simpa only [extra, load, union_empty, W, ToroidalVFive.load, rows] using init,by simp⟩
    | @insert i u fresh ih =>
      intro incl
      have inc := insert_subset_iff.mp incl
      have hout : i∉s∪u := by
        simp only [mem_union,not_or]
        exact ⟨fun h => disjoint_left.mp dis h inc.1,fresh⟩
      obtain ⟨v,inv,keep⟩ := ih inc.2
      let l := fun y => (rows R (s∪u) v y).card
      have balance : (∑ y, l y) = load u := rows_sum R _ v
      have key : s∪insert i u = insert i (s∪u) := by ext; simp
      have grow : load (insert i u) = load u+2 := by
        dsimp only [load]
        rw [key, sum_insert hout, two i inc.1, Nat.add_comm]
      have cap : load (insert i u) ≤ n :=
        (sum_le_sum_of_subset_of_nonneg (union_subset_union_right incl) (by intros; omega)).trans mass
      obtain ⟨z,q,qsize,ok⟩ := choose_pair l (R i) (two i inc.1) (by omega)
      let w := Function.update v i z
      have next (y : Fin n) : rows R (s∪insert i u) w y =
          if y-z∈R i then insert i (rows R (s∪u) v y) else rows R (s∪u) v y := by
        have rest : (s∪u).filter (fun j => y-w j∈R j) = rows R (s∪u) v y := by
          apply filter_congr
          intro j hj
          have ne : j≠i := fun e => hout (e ▸ hj)
          simp [w,Function.update_of_ne ne]
        change (s∪insert i u).filter (fun j => y-w j∈R j) = _
        rw [key,filter_insert,rest]
        simp [w]
      have ni (y : Fin n) : i∉rows R (s∪u) v y := fun h => hout (mem_filter.mp h).1
      have delta : extra (insert i u) w ≤ extra u v + 3*q.card := by
        have cq : q.card = ∑ y : Fin n, if y∈q then (1:ℕ) else 0 := by
          rw [← Finset.sum_filter]
          simp
        dsimp only [extra]
        rw [cq, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro y _
        rw [next]
        by_cases hit : y-z∈R i
        · rw [if_pos hit, card_insert_of_notMem (ni y)]
          change ToroidalVFive.w (l y + 1) ≤ ToroidalVFive.w (l y) + 3*(if y∈q then 1 else 0)
          rcases ok y hit with zero|⟨one,inside⟩
          · simp [zero,ToroidalVFive.w]
          · simp [one,inside,ToroidalVFive.w]
        · rw [if_neg hit]
          exact Nat.le_add_right _ _
      refine ⟨w,by omega,?_⟩
      intro y
      rw [next]
      by_cases hit : y-z∈R i
      · rw [if_pos hit, card_insert_of_notMem (ni y)]
        have light : (rows R (s∪u) v y).card ≤ 1 := by
          change l y ≤ 1
          rcases ok y hit with h|⟨h,_⟩ <;> omega
        intro high
        omega
      · rw [if_neg hit]
        exact keep y
  obtain ⟨v,inv,keep⟩ := run t (by rfl)
  refine ⟨v,?_,keep⟩
  change extra t v < n
  change load t ≤ n at mass
  omega

/-- Rows of size at least three do not increase in number when pairs are inserted. -/
theorem finishPairs (A : Fin n → Finset (Fin n)) (D : Finset (Fin n))
    (total : (∑ i,(A i).card)=n)
    (rest : ∀ i∉D, (A i).card=0 ∨ (A i).card=2)
    (v : Fin n → Fin n)
    (init : 2 * W (load A D v) + n < 3 * (∑ i∈D,(A i).card)) :
    ∃ v' : Fin n → Fin n, W (load A univ v') < n ∧
      (∀ y, 3 ≤ load A univ v' y → rows A univ v' y ⊆ D) ∧
      number (load A univ v') 3 ≤ number (load A D v) 3 ∧
      number (load A univ v') 4 ≤ number (load A D v) 4 := by
  classical
  let t := Dᶜ.filter fun i => (A i).card=2
  have dis : Disjoint D t := disjoint_left.mpr fun _ h g =>
    (mem_compl.mp (mem_filter.mp g).1) h
  have mass : (∑ i∈D∪t,(A i).card) ≤ n :=
    (sum_le_sum_of_subset (subset_univ _)).trans total.le
  obtain ⟨v',cost,keep⟩ := insertPairs D t dis (fun _ h => (mem_filter.mp h).2) mass v init
  have eq (y : Fin n) : rows A univ v' y = rows A (D∪t) v' y := by
    apply Subset.antisymm
    · intro i hi
      have on := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨?_,on⟩
      by_cases h : i∈D
      · exact mem_union_left _ h
      · have pos := card_pos.mpr (show (A i).Nonempty from ⟨_,on⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h,
          (rest i h).resolve_left (Nat.ne_of_gt pos)⟩)
    · exact filter_subset_filter _ (subset_univ _)
  have same : load A univ v' = load A (D∪t) v' := funext fun y => congrArg card (eq y)
  have high (y) (hy : 3 ≤ load A univ v' y) : rows A univ v' y = rows A D v y := by
    rw [same] at hy
    exact (eq y).trans (keep y hy)
  have count (j : ℕ) (hj : 3 ≤ j) : number (load A univ v') j ≤ number (load A D v) j := by
    apply card_le_card
    intro y hy
    have e := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,(congrArg card (high y (by omega))).symm.trans e⟩
  exact ⟨v',by rw [same];exact cost,fun y hy => by rw [high y hy]; exact filter_subset _ _,
    count 3 le_rfl,count 4 (by decide)⟩

end ToroidalFourDense
end

section
namespace ToroidalFourDense
open Finset ToroidalVFive
variable {n : ℕ} [NeZero n]

private theorem denseRatios (n m a : ℕ) (hn : 0 < n) (dense : 2*n < 3*(m+a))
    (small : 3*a ≤ m) (room : m+a ≤ n) :
    1/2 ≤ (m : ℚ)/n ∧ 3*((a : ℚ)/n) ≤ (m : ℚ)/n ∧ (m : ℚ)/n+(a : ℚ)/n ≤ 1 := by
  have pos : (0 : ℚ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · have half : n ≤ 2*m := by omega
    have h : (n : ℚ) ≤ 2*m := by exact_mod_cast half
    rw [le_div_iff₀ pos]
    linarith
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right pos]
    exact_mod_cast small
  · rw [← add_div, div_le_iff₀ pos, one_mul]
    exact_mod_cast room

/-- Reserve the smallest of the four columns for the fourth shift. The other
three contain at least half the marks. -/
theorem fourDense (large : 101 ≤ n) (A : Fin n → Finset (Fin n)) (D : Finset (Fin n))
    (four : D.card = 4) (total : (∑ i, (A i).card) = n)
    (rest : ∀ i∉D, (A i).card=0 ∨ (A i).card=2)
    (dense : 2*n < 3*(∑ i∈D, (A i).card)) :
    ∃ v : Fin n → Fin n,
      let R := fun y => rows A univ v y
      let I := univ.filter fun y => 2 ≤ (R y).card
      ∃ h : Fin n → Fin n, ∀ i∈I, ∀ j∈I, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j := by
  obtain ⟨i,hi,least⟩ := D.exists_min_image (fun j => (A j).card)
    (card_pos.mp (by omega : 0 < D.card))
  let s := D.erase i
  have three : s.card = 3 := by
    change (D.erase i).card = 3
    rw [card_erase_of_mem hi, four]
  have fresh : i ∉ s := by simp [s]
  have restore : insert i s = D := insert_erase hi
  have mass : (∑ j∈s, (A j).card) + (A i).card = ∑ j∈D, (A j).card :=
    D.sum_erase_add (fun j => (A j).card) hi
  have room : (∑ j∈D, (A j).card) ≤ n :=
    (sum_le_sum_of_subset (subset_univ _)).trans total.le
  rw [← mass] at room dense
  have small : 3*(A i).card ≤ ∑ j∈s, (A j).card := by
    calc
      _ = ∑ _j∈s, (A i).card := by simp only [sum_const, three, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := sum_le_sum fun j hj => least j (erase_subset i D hj)
  obtain ⟨half,third,whole⟩ := denseRatios n _ _ (NeZero.pos n) dense small room
  obtain ⟨v,first⟩ := firstThree A s three (by omega)
  have cap : Cap (load A s v) 3 := fun y =>
    (card_le_card (filter_subset (fun j => y-v j∈A j) s)).trans three.le
  obtain ⟨u,last⟩ := fourth A s v i fresh cap ⟨half,third,whole,first⟩
  rw [restore] at last
  obtain ⟨_,initial,high,quads⟩ := last
  obtain ⟨w,cost,sub,trips,fours⟩ := finishPairs A D total rest u initial
  have top : Cap (load A univ w) 4 := by
    intro y
    by_cases hy : 3 ≤ load A univ w y
    · exact (card_le_card (sub y hy)).trans four.le
    · omega
  rw [weight top] at cost
  refine ⟨w, horizontal large (fun y => rows A univ w y) D four sub ?_⟩
  refine ⟨cost, ?_, ?_⟩
  · change 25*(8*number (load A univ w) 3+10*number (load A univ w) 4) < 24*n
    omega
  · change 13*number (load A univ w) 4 ≤ n
    omega

end ToroidalFourDense
end

end ToroidalR8Dense

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n inst large
  exact ToroidalR8Dense.ToroidalFourDense.fourDense large
