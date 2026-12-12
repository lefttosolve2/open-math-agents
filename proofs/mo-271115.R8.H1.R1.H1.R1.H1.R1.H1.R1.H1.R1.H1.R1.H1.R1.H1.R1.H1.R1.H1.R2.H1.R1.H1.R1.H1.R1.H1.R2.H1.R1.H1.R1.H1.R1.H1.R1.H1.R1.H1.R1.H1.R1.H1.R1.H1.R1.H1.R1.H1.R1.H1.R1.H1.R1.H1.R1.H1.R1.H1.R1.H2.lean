import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Translate rows of a cyclic board into disjoint positions.
A row of two, three or four marks costs three, five or seven units.
Use alternating matchings to place orders two, four and six first.
For all remaining requests, two rows with at most one blocked neighbor
give an exchange. Links of step twice the difference supply the run
needed to translate one row into a free neighbor set of another row.
Credit: @Katsurado
-/

namespace ToroidalR8Trades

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

end ToroidalR8Trades

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n inst large R s big budget L limit packed
  exact ToroidalR8Trades.ToroidalTrade.horizontal R s large big budget limit packed
